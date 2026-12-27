module

public import CoreLean.WilsonLoop.Core.PlaquetteActionOn
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Core.TwoMinimisersNear
public import CoreLean.WilsonLoop.Core.WilsonPart

/-!
# The five action differences of the Wilson tail — `lem:wilson-tail`

## Main definitions and statements

* `Label.wilsonInnerWeight`, `Label.wilsonOuterWeight` and `Label.wilsonCollarWeight` are the
  three indicators of the proof.
* `Label.AreSmallOld.wilsonPart_sub_local_eq` splits the difference from `Label.localWilsonPart`
  into `Label.wilsonBrackets` and `Label.wilsonCouplingError` at the three given forms.
* `Label.IsSmallOld.norm_wilsonCouplingError_le` bounds the two coupling terms together.

## Implementation notes

The identity holds over ℂ for arbitrary configurations. Only the estimate of the coupling
terms uses gauge fields. It also needs the coupling outside the component, where the label
has layer `n` by separation from the other components.

## References

Core, `lem:wilson-tail`, `def:wilson-part`, `lem:treated-coupling`, `lem:action`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ}

/-- **Six positive plaquettes per site, each costing half the squared deviation** (Core,
`lem:action`(i), proof of `lem:wilson-tail`). The weight need only be bounded on its support. -/
theorem norm_plaquetteAction_le_of_plaqDev_le [NeZero N] {G : GaugeGroup N} {m : ℕ} [NeZero m]
    (w : Site m × Fin 4 × Fin 4 → ℝ) (U : GField G m) (Y : Finset (Site m)) (f : Site m → ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p, p.2.1 < p.2.2 → w p ≠ 0 →
      p.1 ∈ Y ∧ |w p| ≤ A ∧ (plaqDev U p : ℝ) ≤ f p.1) :
    ‖plaquetteAction w U.toConfig‖ ≤ 3 * A * ∑ x ∈ Y, f x ^ 2 := by
  classical
  let Q := univ.filter fun p ↦ p.2.1 < p.2.2 ∧ w p ≠ 0
  have hQ : ∀ p ∈ Q, p.2.1 < p.2.2 := fun _ hp ↦ (mem_filter.1 hp).2.1
  have hw : plaquetteAction w U.toConfig =
      plaquetteAction (fun p ↦ if p ∈ Q then w p else 0) U.toConfig := by
    unfold plaquetteAction
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    by_cases hp : μ < ν <;> simp [Q, hp]
  have hY : Q.image Prod.fst ⊆ Y := by
    rintro _ hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact (h p (hQ p hp) (mem_filter.1 hp).2.2).1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [im_plaquetteAction_eq_zero _ U.isGaugeField_toConfig, abs_zero, add_zero, hw,
    re_plaquetteAction_ite_eq_sum w hQ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ Q, A * (f p.1 ^ 2 / 2) := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨-, hw', hu⟩ := h p (hQ p hp) (mem_filter.1 hp).2.2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (plaqDev U p : ℝ) ^ 2 / 2)]
      have := (plaqDev U p).coe_nonneg
      gcongr
    _ = A * ((∑ p ∈ Q, f p.1 ^ 2) / 2) := by rw [← mul_sum, sum_div]
    _ ≤ A * ((6 * ∑ x ∈ Y, f x ^ 2) / 2) := by
      have hsum := sum_le_six_mul_sum_image_fst hQ (f := fun x ↦ f x ^ 2) (fun x ↦ sq_nonneg _)
      gcongr
      exact hsum.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hY fun _ _ _ ↦ sq_nonneg _) (by norm_num))
    _ = _ := by ring

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **`χ_in`** (Core, `lem:wilson-tail`). Each corner is at least `½ M R_n a_n` from the
complement of `X`. Distances are in units of `a₀` and doubled to keep the exact half width. -/
def wilsonInnerWeight (p : Site C.size × Fin 4 × Fin 4) : ℝ :=
  if ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ ((C.pi n ℓ.ord_le).unionSites X)ᶜ,
    C.M * C.R n * C.L ^ n ≤ 2 * dinf z y then 1 else 0

/-- **`χ_out = χ_𝖻 - χ_in`** (Core, `lem:wilson-tail`), with `χ_𝖻` based in `X^∼`. -/
def wilsonOuterWeight : Site C.size × Fin 4 × Fin 4 → ℝ :=
  (fun p ↦ (ℓ.componentNbhd X 1 : Set (Site C.size)).indicator 1 p.1) - ℓ.wilsonInnerWeight X

/-- **`χ_coll = χ_X - χ_in`** (Core, `lem:wilson-tail`, `def:support`). Both configurations
live on the support `X`, so `χ_X` requires all four corners in `X`. The body indicator in
`wilsonOuterWeight` still tests the base point. -/
def wilsonCollarWeight : Site C.size × Fin 4 × Fin 4 → ℝ :=
  (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X
    then 1 else 0) - ℓ.wilsonInnerWeight X

variable (g : ℕ → ℝ) (φ : ℕ → Site C.size → ℝ)

/-- **The local Wilson part** (Core, `lem:wilson-tail`, `def:support`(iii)). Since `c_X^{(0)}`
and `U^r_0` are configurations on the support `X`, both sums run over `plaquettesIn X`, so
their values are independent of continuation across the boundary. In `prop:lumped-real`
and `prop:wilson-terms` the same `χ_X` selects plaquettes with all four corners in `X`. -/
def localWilsonPart (c₀ U₀ : Config N C.size) : ℂ :=
  -plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (fun p ↦ invCouplingSq g φ n p.1) c₀ +
    ((g n ^ 2)⁻¹ : ℝ) * plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 U₀

/-- **The five signed action differences** (Core, proof of `lem:wilson-tail`, (1)–(5)),
in the order of the proof. Here `c₃` is the full minimiser and `V` the free one. -/
def wilsonBrackets (c₁ c₃ c₀ U₀ V : Config N C.size) : ℂ :=
  let γ : ℝ := (g n ^ 2)⁻¹
  let χ := ℓ.wilsonInnerWeight X
  let w := (fun p ↦ invCouplingSq g φ n p.1) * χ
  let ζ := χ - ℓ.boxActionWeight X
  (-(plaquetteAction w c₁ - plaquetteAction w c₀)) +
    γ * (plaquetteAction χ c₃ - plaquetteAction χ V) -
    γ * (plaquetteAction ζ U₀ - plaquetteAction ζ V) +
    γ * (plaquetteAction (ℓ.wilsonOuterWeight X) c₃ - plaquetteAction (ℓ.wilsonOuterWeight X) c₁) +
    γ * (plaquetteAction (ℓ.wilsonCollarWeight X) c₀ - plaquetteAction (ℓ.wilsonCollarWeight X) U₀)

/-- **The two coupling terms** (Core, proof of `lem:wilson-tail`), with `e = g''⁻² - g_n⁻²`. -/
def wilsonCouplingError (c₁ c₀ : Config N C.size) : ℂ :=
  let e : Site C.size × Fin 4 × Fin 4 → ℝ := fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹
  (-plaquetteAction (e * ℓ.wilsonOuterWeight X) c₁) +
    plaquetteAction (e * ℓ.wilsonCollarWeight X) c₀

/-- **Splitting off a constant coupling away from an inner weight** (Core, `lem:wilson-tail`). -/
private theorem plaquetteAction_weight_split {m : ℕ} [NeZero m]
    (w θ χ : Site m × Fin 4 × Fin 4 → ℝ) (γ : ℝ) (U : Config N m) :
    plaquetteAction (w * θ) U =
      plaquetteAction (w * χ) U + γ * plaquetteAction (θ - χ) U +
        plaquetteAction ((fun p ↦ w p - γ) * (θ - χ)) U := by
  rw [← plaquetteAction_smul, ← plaquetteAction_add, ← plaquetteAction_add]
  congr 1
  funext p
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

/-- **The algebraic identity of `lem:wilson-tail`** at arbitrary configurations in all five
places. It uses only linearity in the weight and the insertion of the free action on `χ_in`. -/
theorem wilsonActions_sub_local_eq (c₁ c₃ c₀ U₀ V : Config N C.size) :
    -weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator (invCouplingSq g φ n)) c₁ +
      ((g n ^ 2)⁻¹ : ℝ) *
        weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator 1) c₃ +
      ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction (ℓ.boxActionWeight X) U₀ -
      ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction (ℓ.boxActionWeight X) V - ℓ.localWilsonPart X g φ c₀ U₀ =
    ℓ.wilsonBrackets X g φ c₁ c₃ c₀ U₀ V + ℓ.wilsonCouplingError X g φ c₁ c₀ := by
  let w := fun p : Site C.size × Fin 4 × Fin 4 ↦ invCouplingSq g φ n p.1
  let Y : Set (Site C.size) := ℓ.componentNbhd X 1
  let Z := (C.pi n ℓ.ord_le).unionSites X
  have h₁ : (fun p : Site C.size × Fin 4 × Fin 4 ↦ Y.indicator (invCouplingSq g φ n) p.1) =
      w * (fun p ↦ Y.indicator 1 p.1) := by
    funext p
    by_cases h : p.1 ∈ Y <;> simp [h, w]
  have h₀ : (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ Z then w p else 0) =
      w * (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ Z then 1 else 0) := by
    funext p
    simp only [Pi.mul_apply]
    split <;> simp
  simp only [localWilsonPart, weightedAction, plaquetteActionOn_eq_plaquetteAction_ite,
    Pi.one_apply]
  rw [h₁, h₀, plaquetteAction_weight_split w _ (ℓ.wilsonInnerWeight X) (g n ^ 2)⁻¹ c₁,
    plaquetteAction_weight_split w _ (ℓ.wilsonInnerWeight X) (g n ^ 2)⁻¹ c₀]
  simp only [wilsonBrackets, wilsonCouplingError, wilsonOuterWeight, wilsonCollarWeight,
    plaquetteAction_sub, w, Y, Z]
  ring

/-- **The Wilson tail at the given forms** (Core, `def:wilson-part`, `lem:wilson-tail`).
The configuration of `def:label-data` is supplied as `c₀`. No identity at truncated parameters
is needed. -/
theorem AreSmallOld.wilsonPart_sub_local_eq {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]
    [NeZero N] (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (φ : ℕ → Site C.size → ℝ)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) (c₀ : Config N C.size) :
    h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃ -
      ℓ.localWilsonPart X 𝔫.g φ c₀ (𝒵.boxConfig 𝔫 R s X U) =
    ℓ.wilsonBrackets X 𝔫.g φ (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃)
      (h𝒳.fullConfig hL 𝔫 X 𝒵 U) c₀ (𝒵.boxConfig 𝔫 R s X U) (𝒵.freeConfig 𝔫 X U) +
      ℓ.wilsonCouplingError X 𝔫.g φ (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) c₀ :=
  ℓ.wilsonActions_sub_local_eq X 𝔫.g φ _ _ c₀ _ _

/-! ### Support of the weights and the coupling on the inner part -/

variable {ℓ X g φ} {P : OperationParams} {p : Site C.size × Fin 4 × Fin 4}

/-- **`ζ_X ≤ χ_in`** (Core, proof of `lem:wilson-tail`). -/
theorem boxActionWeight_le_wilsonInnerWeight (p : Site C.size × Fin 4 × Fin 4) :
    ℓ.boxActionWeight X p ≤ ℓ.wilsonInnerWeight X p := by
  unfold wilsonInnerWeight
  split_ifs with h
  · exact (boxActionWeight_mem_Icc p).2
  push Not at h
  obtain ⟨z, hz, y, hy, hnear⟩ := h
  have h : (dinf z y : ℝ) * 2 ≤ (C.M * C.R n * C.L ^ n : ℕ) := by
    exact_mod_cast (Nat.mul_comm _ _).trans_le hnear.le
  exact (boxActionWeight_eq_zero_of_dinf_le hz (mem_compl.1 hy) (by linarith)).le

/-- **All positive plaquettes based in `W_h` are inner** (Core, `lem:wilson-tail`, (1)).
They lie deep in `X` since `W_h ⊆ W_{n-1}` and the latter is ten layers from the exterior. -/
theorem IsSmallOld.wilsonInnerWeight_eq_one_of_mem_oldNbhd (hX : ℓ.IsSmallOld P X)
    (hp : p.2.1 < p.2.2) (hx : p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0) :
    ℓ.wilsonInnerWeight X p = 1 := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  have hx' : p.1 ∈ ℓ.oldNbhd X (n - 1) 0 :=
    hX.oldNbhd_subset_oldNbhd le_rfl (by omega) (by omega) (by norm_num) hx
  unfold wilsonInnerWeight
  refine ite_eq_left ?_
  intro z hz y hy
  have hxz : dinf p.1 z ≤ 1 := dinf_le_iff.2 <| Cubes.near_iff.1 <|
    touch_of_corners hp.ne (.inl rfl) (by simpa [plaqCorners] using hz)
  have := hX.distGE_oldNbhd_last_compl p.1 hx' y hy
  have := dinf_triangle p.1 z y
  omega

/-- **`χ_in` vanishes unless all four corners lie in `X`** (Core, `lem:wilson-tail`). -/
theorem wilsonInnerWeight_eq_zero_of_notMem {z : Site C.size}
    (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) (hx : z ∉ (C.pi n ℓ.ord_le).unionSites X) :
    ℓ.wilsonInnerWeight X p = 0 := by
  unfold wilsonInnerWeight
  refine ite_eq_right fun h ↦ ?_
  have := h z hz z (mem_compl.2 hx)
  rw [dinf_self] at this
  have := C.one_le_M_mul_R_mul_pow n
  omega

/-- **Support of the outer and collar indicators** (Core, `lem:wilson-tail`). For either
indicator, its difference from `χ_in` can be nonzero only outside `W_h`, where it is one. -/
theorem IsSmallOld.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (hX : ℓ.IsSmallOld P X)
    {A : Prop} [Decidable A] (hin : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (C.pi n ℓ.ord_le).unionSites X → A) (hp : p.2.1 < p.2.2)
    (hne : (if A then 1 else 0) - ℓ.wilsonInnerWeight X p ≠ 0) :
    A ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ ℓ.wilsonInnerWeight X p = 0 := by
  have ha : A := by
    by_contra h
    obtain ⟨z, hz, hx⟩ := not_subset.1 (mt hin h)
    exact hne (by rw [ite_eq_right h, wilsonInnerWeight_eq_zero_of_notMem hz hx, sub_self])
  have hχ : ℓ.wilsonInnerWeight X p ≠ 1 := fun hi ↦ hne (by rw [ite_eq_left ha, hi, sub_self])
  refine ⟨ha, fun h ↦ hχ (hX.wilsonInnerWeight_eq_one_of_mem_oldNbhd hp h), ?_⟩
  unfold wilsonInnerWeight at hχ ⊢
  exact ite_eq_right fun h ↦ hχ (ite_eq_left h)

/-- **`lem:treated-coupling`(iii) throughout `X^∼` outside `W_h`** (Core, proof of
`lem:wilson-tail`). A site of `X^∼` outside `X` cannot belong to another component, so it is
in `Λ_n ⊆ Ω_n` and only the last decrement is needed. -/
theorem IsSmallOld.abs_invCouplingSq_sub_le_of_mem_componentNbhd (hX : ℓ.IsSmallOld P X)
    (h : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) {β : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    {x : Site C.size} (hx : x ∈ ℓ.componentNbhd X 1) (hxW : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) :
    |invCouplingSq g φ n x - (g n ^ 2)⁻¹| ≤ (P.depth + 1) * β := by
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  · exact hX.abs_invCouplingSq_sub_le h hφ hβ hxX hxW
  have hxZ : x ∉ ℓ.Z n := by
    intro hZ
    obtain ⟨X', hX', hx'⟩ := ℓ.exists_mem_largeComponents_of_mem_Z hZ
    have hxB : x ∈ ℓ.bodyDomain X 0 := componentNbhd_two_subset_bodyDomain
      ((C.r n ℓ.ord_le).enlargeSites_mono_left (by norm_num : 1 ≤ 2) _ hx)
    exact disjoint_left.1 (hX.disjoint_bodyDomain hX' (fun heq ↦ hxX (heq ▸ hx'))
      (by norm_num : 0 ≤ 3)) hxB hx'
  have hxΩ : x ∈ ℓ.Ω n := ℓ.Λ_subset_Ω n (by simpa [Z] using hxZ)
  have hm := invCouplingSq_mem_uIcc_of_mem_layer h hφ g le_rfl hxΩ
    (by rw [ℓ.Ω_of_lt _ (Nat.lt_succ_self n)]; simp)
  have hn := hβ n hX.oldOrder_lt.le le_rfl
  have hβ₀ := (abs_nonneg _).trans hn
  refine le_trans (b := β) ?_ (le_mul_of_one_le_left hβ₀ (by simp))
  rw [Set.uIcc_comm] at hm
  exact (Set.abs_sub_left_of_mem_uIcc hm).trans hn

/-- **The count `𝒩_𝖻`** (Core, `lem:wilson-tail`), in the units of the layers of the sites. -/
def wilsonCount (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (j : Site C.size → ℕ) : ℝ :=
  ∑ x ∈ ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0, (C.spacing 0 / C.spacing (j x)) ^ 4

/-- **The two coupling terms cost at most `6 (N+1) β_max 𝒩_𝖻 t²`** (Core, `lem:wilson-tail`).
Here `j` records the layer units at the base points. Only the plaquettes in the respective
outer sets need the bound, and both counts fit in `X^∼` outside `W_h`. -/
theorem IsSmallOld.norm_wilsonCouplingError_le [NeZero N] {G : GaugeGroup N}
    (hX : ℓ.IsSmallOld P X) (h : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) {β t : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    (j : Site C.size → ℕ) (c₁ c₀ : GField G C.size)
    (h₁ : ∀ p, p.2.1 < p.2.2 → p.1 ∈ ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0 →
      ℓ.wilsonOuterWeight X p ≠ 0 →
      (plaqDev c₁ p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2)
    (h₀ : ∀ p, p.2.1 < p.2.2 →
      p.1 ∈ (C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (P.oldOrder n) 0 →
      ℓ.wilsonCollarWeight X p ≠ 0 →
      (plaqDev c₀ p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2) :
    ‖ℓ.wilsonCouplingError X g φ c₁.toConfig c₀.toConfig‖ ≤
      6 * (P.depth + 1) * β * ℓ.wilsonCount P X j * t ^ 2 := by
  let Y := ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0
  let e : Site C.size × Fin 4 × Fin 4 → ℝ := fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹
  let f := fun x ↦ t * (C.spacing 0 / C.spacing (j x)) ^ 2
  have hβ₀ := (abs_nonneg _).trans (hβ n hX.oldOrder_lt.le le_rfl)
  have key (ψ : Site C.size × Fin 4 × Fin 4 → ℝ) (U : GField G C.size)
      (hU : ∀ p, p.2.1 < p.2.2 → ψ p ≠ 0 →
        p.1 ∈ Y ∧ ψ p = 1 ∧ (plaqDev U p : ℝ) ≤ f p.1) :
      ‖plaquetteAction (e * ψ) U.toConfig‖ ≤ 3 * ((P.depth + 1) * β) * ∑ x ∈ Y, f x ^ 2 := by
    apply norm_plaquetteAction_le_of_plaqDev_le _ _ _ _ (by positivity)
    intro p hp hne
    obtain ⟨hx, hi, hu⟩ := hU p hp (right_ne_zero_of_mul (show e p * ψ p ≠ 0 from hne))
    obtain ⟨hs, hw⟩ := mem_sdiff.1 hx
    refine ⟨hx, ?_, hu⟩
    simpa [hi, e] using hX.abs_invCouplingSq_sub_le_of_mem_componentNbhd h hφ hβ hs hw
  unfold wilsonCouplingError
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add (key _ c₁ ?_) (key _ c₀ ?_)).trans_eq ?_
  · intro p hp hn
    obtain ⟨hx, hw, hi⟩ := hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p)
      (A := p.1 ∈ ℓ.componentNbhd X 1)
      (fun h ↦ ℓ.unionSites_subset_componentNbhd X (h (mem_plaqCorners_self _ _ _))) hp
      (by simpa [wilsonOuterWeight, Set.indicator] using hn)
    exact ⟨mem_sdiff.2 ⟨hx, hw⟩, by simp [wilsonOuterWeight, hx, hi],
      h₁ p hp (mem_sdiff.2 ⟨hx, hw⟩) hn⟩
  · intro p hp hn
    obtain ⟨hc, hw, hi⟩ := hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero
      (p := p) id hp hn
    have hx := hc (mem_plaqCorners_self _ _ _)
    exact ⟨mem_sdiff.2 ⟨ℓ.unionSites_subset_componentNbhd X hx, hw⟩,
      by simp [wilsonCollarWeight, hc, hi], h₀ p hp (mem_sdiff.2 ⟨hx, hw⟩) hn⟩
  have hsum : (∑ x ∈ Y, f x ^ 2) = t ^ 2 *
      ∑ x ∈ Y, (C.spacing 0 / C.spacing (j x)) ^ 4 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by unfold f; ring
  rw [hsum]
  unfold Y wilsonCount
  ring

end Label

end CoreLean.WilsonLoop
