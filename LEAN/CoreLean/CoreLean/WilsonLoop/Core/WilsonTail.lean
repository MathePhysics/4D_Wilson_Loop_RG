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
* `Label.IsSmallOld.norm_wilsonCouplingError_le` bounds the two coupling terms together, and
  `Label.IsSmallOld.norm_wilsonOuterCoupling_le` the one of the outer plaquettes.
* `Label.localWilsonPartInner` is the local part with the change of the coupling on the inner
  plaquettes only, `Label.localWilsonPart_eq_localWilsonPartInner_sub` compares the two, and
  `Label.AreSmallOld.wilsonPart_sub_localInner_eq` is the splitting for it.

## Implementation notes

The identity holds over ℂ for arbitrary configurations. Only the estimate of the coupling
terms uses gauge fields. It also needs the coupling outside the component, where the label
has layer `n` by separation from the other components.

The local part of the Core counts the plaquettes next to the complement of `X` with the change of
the coupling.  Their number in the units of the layers is not bounded in `n`, which the proof of
`prop:wilson-local-complex` needs.  `Label.localWilsonPartInner` is the correction; its docstring
has the argument.  `Label.localWilsonPart` is kept for `Core/WilsonTailReal.lean`.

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

section InnerWeight

variable {ℓ X}

/-- `χ_in` is an indicator. -/
theorem wilsonInnerWeight_eq_zero_or_one (p : Site C.size × Fin 4 × Fin 4) :
    ℓ.wilsonInnerWeight X p = 0 ∨ ℓ.wilsonInnerWeight X p = 1 :=
  (ite_eq_or_eq _ _ _).symm

/-- `χ_in ≥ 0`. -/
theorem wilsonInnerWeight_nonneg (p : Site C.size × Fin 4 × Fin 4) :
    0 ≤ ℓ.wilsonInnerWeight X p := by
  rcases wilsonInnerWeight_eq_zero_or_one (ℓ := ℓ) (X := X) p with h | h <;> simp [h]

/-- `χ_in ≤ 1`. -/
theorem wilsonInnerWeight_le_one (p : Site C.size × Fin 4 × Fin 4) :
    ℓ.wilsonInnerWeight X p ≤ 1 := by
  rcases wilsonInnerWeight_eq_zero_or_one (ℓ := ℓ) (X := X) p with h | h <;> simp [h]

/-- `|χ_in| ≤ 1`. -/
theorem abs_wilsonInnerWeight_le_one (p : Site C.size × Fin 4 × Fin 4) :
    |ℓ.wilsonInnerWeight X p| ≤ 1 :=
  (abs_of_nonneg (wilsonInnerWeight_nonneg p)).trans_le (wilsonInnerWeight_le_one p)

end InnerWeight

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

/-- **The local Wilson part with the change of the coupling on the inner plaquettes** (Core,
`lem:wilson-tail`, `prop:wilson-local-complex`, corrected; issue #339):
`-A(g_n⁻²χ_X + eχ_in, c_X^{(0)}) + g_n⁻²A(χ_X, U^r_0)`, `e = g''(·)⁻² - g_n⁻²`.

The Core has `e χ_X` in the place of `e χ_in` (`Label.localWilsonPart`), and it bounds the terms
with `e` by `|e| ≤ (N + 1)β_max` and the number `𝒩ˢ_X ≤ C(L M R_n)⁴N` of the sites of `X` outside
`W_h` in the units of their layers.  The sequence of `c_X^{(0)}` is localised to `X` and has next to
the complement of `X` the layer `0`, so that this number is at least `(M L^n)³` and has no such
bound (`Label.IsSmallOld.pow_three_le_scaledSiteCount`,
`Label.IsSmallOld.exists_forall_lt_scaledSiteCount`), while `e` has no decay there.  On the
plaquettes of `χ_in` the number has the bound
(`Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le`).  The rest `A(eχ_coll, c_X^{(0)})`
(`Label.wilsonCollarCoupling`) is a term of the difference `𝖶_X - W^loc_X` in the proof of
`lem:wilson-tail`, where it cancels for this definition
(`Label.AreSmallOld.wilsonPart_sub_localInner_eq`). -/
def localWilsonPartInner (c₀ U₀ : Config N C.size) : ℂ :=
  -plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
      (fun p ↦ (g n ^ 2)⁻¹ + (invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonInnerWeight X p) c₀ +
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

/-- `A(eχ_out, c₁)` (Core, proof of `lem:wilson-tail`), with `e = g''⁻² - g_n⁻²`. -/
def wilsonOuterCoupling (c₁ : Config N C.size) : ℂ :=
  plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonOuterWeight X) c₁

/-- `A(eχ_coll, c_X^{(0)})` (Core, proof of `lem:wilson-tail`), with `e = g''⁻² - g_n⁻²`. -/
def wilsonCollarCoupling (c₀ : Config N C.size) : ℂ :=
  plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonCollarWeight X) c₀

/-- **The two coupling terms** `-A(eχ_out, c₁) + A(eχ_coll, c_X^{(0)})` (Core, proof of
`lem:wilson-tail`). -/
def wilsonCouplingError (c₁ c₀ : Config N C.size) : ℂ :=
  -ℓ.wilsonOuterCoupling X g φ c₁ + ℓ.wilsonCollarCoupling X g φ c₀

variable {g} in
/-- The five differences read the couplings up to the order `n` only. -/
theorem wilsonBrackets_congr {g' : ℕ → ℝ} (h : ∀ i ≤ n, g i = g' i)
    (c₁ c₃ c₀ U₀ V : Config N C.size) :
    ℓ.wilsonBrackets X g φ c₁ c₃ c₀ U₀ V = ℓ.wilsonBrackets X g' φ c₁ c₃ c₀ U₀ V := by
  simp only [wilsonBrackets, invCouplingSq_congr h, h n le_rfl]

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
  simp only [wilsonBrackets, wilsonCouplingError, wilsonOuterCoupling, wilsonCollarCoupling,
    wilsonOuterWeight, wilsonCollarWeight, plaquetteAction_sub, w, Y, Z]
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

variable (ℓ X g φ) in
/-- **The two local Wilson parts differ by the coupling term of the collar** (Core,
`lem:wilson-tail`): `W^loc_X = W^loc'_X - A(eχ_coll, c_X^{(0)})`, with the local part of the Core on
the left and `Label.localWilsonPartInner` on the right. -/
theorem localWilsonPart_eq_localWilsonPartInner_sub (c₀ U₀ : Config N C.size) :
    ℓ.localWilsonPart X g φ c₀ U₀ =
      ℓ.localWilsonPartInner X g φ c₀ U₀ - ℓ.wilsonCollarCoupling X g φ c₀ := by
  have hw : (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X
        then invCouplingSq g φ n p.1 else 0) =
      (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X
        then (g n ^ 2)⁻¹ + (invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonInnerWeight X p
        else 0) +
      (fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonCollarWeight X := by
    funext p
    simp only [Pi.add_apply, Pi.mul_apply, wilsonCollarWeight, Pi.sub_apply]
    split_ifs with h
    · ring
    · obtain ⟨z, hz, hx⟩ := not_subset.1 h
      rw [wilsonInnerWeight_eq_zero_of_notMem hz hx]
      ring
  simp only [localWilsonPart, localWilsonPartInner, wilsonCollarCoupling,
    plaquetteActionOn_eq_plaquetteAction_ite]
  rw [hw, plaquetteAction_add]
  ring

/-- **The Wilson tail for the local part with the inner coupling** (Core, `def:wilson-part`,
`lem:wilson-tail`): the five differences and `-A(eχ_out, c₁)`. -/
theorem AreSmallOld.wilsonPart_sub_localInner_eq {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]
    [NeZero N] (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (φ : ℕ → Site C.size → ℝ)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) (c₀ : Config N C.size) :
    h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃ -
      ℓ.localWilsonPartInner X 𝔫.g φ c₀ (𝒵.boxConfig 𝔫 R s X U) =
    ℓ.wilsonBrackets X 𝔫.g φ (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃)
      (h𝒳.fullConfig hL 𝔫 X 𝒵 U) c₀ (𝒵.boxConfig 𝔫 R s X U) (𝒵.freeConfig 𝔫 X U) -
      ℓ.wilsonOuterCoupling X 𝔫.g φ (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) := by
  have h := h𝒳.wilsonPart_sub_local_eq hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃ c₀
  rw [localWilsonPart_eq_localWilsonPartInner_sub, wilsonCouplingError] at h
  linear_combination h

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

/-- **The sites of `𝖻_X^{∼3}` outside `X` have the layer `n` of the label** (Core, proof of
`lem:wilson-tail`): they do not belong to another component of `Z_n`, so they lie in
`Λ_n ⊆ Ω_n`. -/
theorem IsSmallOld.mem_Ω_of_mem_bodyDomain_of_notMem (hX : ℓ.IsSmallOld P X) {k : ℕ} (hk : k ≤ 3)
    {x : Site C.size} (hx : x ∈ ℓ.bodyDomain X k)
    (hxX : x ∉ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.Ω n := by
  have hxZ : x ∉ ℓ.Z n := by
    intro hZ
    obtain ⟨X', hX', hx'⟩ := ℓ.exists_mem_largeComponents_of_mem_Z hZ
    exact disjoint_left.1 (hX.disjoint_bodyDomain hX' (fun heq ↦ hxX (heq ▸ hx')) hk) hx hx'
  exact ℓ.Λ_subset_Ω n (by simpa [Z] using hxZ)

/-- The sites of `X^∼` outside `X` have the layer `n` of the label
(`IsSmallOld.mem_Ω_of_mem_bodyDomain_of_notMem`). -/
theorem IsSmallOld.mem_Ω_of_mem_componentNbhd_of_notMem (hX : ℓ.IsSmallOld P X)
    {x : Site C.size} (hx : x ∈ ℓ.componentNbhd X 1)
    (hxX : x ∉ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.Ω n :=
  hX.mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le 3) (componentNbhd_two_subset_bodyDomain
    ((C.r n ℓ.ord_le).enlargeSites_mono_left (by norm_num : 1 ≤ 2) _ hx)) hxX

/-- **`lem:treated-coupling`(iii) in the last domain** (Core, `eq:coupling-function`): at the sites
of the layer `n` of the label the coupling `g''(x)⁻²` lies between `g_{n-1}⁻²` and `g_n⁻²`, so that
only the last decrement enters. -/
theorem abs_invCouplingSq_sub_le_of_mem_Ω (h : ℓ.Separated) (hφ : ℓ.AreCutoffs φ)
    {x : Site C.size} (hx : x ∈ ℓ.Ω n) :
    |invCouplingSq g φ n x - (g n ^ 2)⁻¹| ≤ |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| := by
  have hm := invCouplingSq_mem_uIcc_of_mem_layer h hφ g le_rfl hx
    (by rw [ℓ.Ω_of_lt _ (Nat.lt_succ_self n)]; simp)
  rw [Set.uIcc_comm] at hm
  exact Set.abs_sub_left_of_mem_uIcc hm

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
  have hn := hβ n hX.oldOrder_lt.le le_rfl
  exact ((abs_invCouplingSq_sub_le_of_mem_Ω h hφ
    (hX.mem_Ω_of_mem_componentNbhd_of_notMem hx hxX)).trans hn).trans
      (le_mul_of_one_le_left ((abs_nonneg _).trans hn) (by simp))

/-- **The count `𝒩_𝖻`** (Core, `lem:wilson-tail`), in the units of the layers of the sites. -/
def wilsonCount (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (j : Site C.size → ℕ) : ℝ :=
  ∑ x ∈ ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0, (C.spacing 0 / C.spacing (j x)) ^ 4

/-- **A coupling term on a set of sites** (Core, `lem:wilson-tail`, the last two terms): let `ψ` be
a weight with `|ψ| ≤ 1` of plaquettes based in `E`, where `|g''(x)⁻² - g_n⁻²| ≤ β` and the
plaquettes of `U` are at most `t (a₀/a_{j(x)})²`.  Then the term is at most
`3 β t² ∑_{x ∈ E} (a₀/a_{j(x)})⁴`. -/
theorem norm_plaquetteAction_coupling_le_of_forall [NeZero N] {G : GaugeGroup N}
    {E : Finset (Site C.size)} {β t : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : ∀ x ∈ E, |invCouplingSq g φ n x - (g n ^ 2)⁻¹| ≤ β)
    (j : Site C.size → ℕ) (ψ : Site C.size × Fin 4 × Fin 4 → ℝ) (U : GField G C.size)
    (hU : ∀ p, p.2.1 < p.2.2 → ψ p ≠ 0 → p.1 ∈ E ∧ |ψ p| ≤ 1 ∧
      (plaqDev U p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2) :
    ‖plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ψ) U.toConfig‖ ≤
      3 * β * (∑ x ∈ E, (C.spacing 0 / C.spacing (j x)) ^ 4) * t ^ 2 := by
  refine (norm_plaquetteAction_le_of_plaqDev_le _ _ E
    (fun x ↦ t * (C.spacing 0 / C.spacing (j x)) ^ 2) hβ₀ fun p hp hne ↦ ?_).trans_eq ?_
  · obtain ⟨hx, hi, hu⟩ := hU p hp (right_ne_zero_of_mul hne)
    refine ⟨hx, ?_, hu⟩
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul (hβ _ hx) hi (abs_nonneg _) hβ₀).trans_eq (mul_one β)
  · rw [mul_assoc (3 * β), sum_mul]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)

/-- **A coupling term costs at most `3 (N+1) β_max 𝒩_𝖻 t²`** (Core, `lem:wilson-tail`,
`lem:treated-coupling`(iii)).  The indicator `ψ` selects plaquettes based in `X^∼` outside `W_h`,
where the plaquettes of `U` are at most `t (a₀/a_{j(x)})²`, `j` the units of the layers at the base
points. -/
theorem IsSmallOld.norm_plaquetteAction_coupling_le [NeZero N] {G : GaugeGroup N}
    (hX : ℓ.IsSmallOld P X) (h : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) {β t : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    (j : Site C.size → ℕ) (ψ : Site C.size × Fin 4 × Fin 4 → ℝ) (U : GField G C.size)
    (hU : ∀ p, p.2.1 < p.2.2 → ψ p ≠ 0 →
      p.1 ∈ ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ ψ p = 1 ∧
        (plaqDev U p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2) :
    ‖plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ψ) U.toConfig‖ ≤
      3 * (P.depth + 1) * β * ℓ.wilsonCount P X j * t ^ 2 := by
  have hβ₀ := (abs_nonneg _).trans (hβ n hX.oldOrder_lt.le le_rfl)
  refine (norm_plaquetteAction_coupling_le_of_forall (t := t)
    (by positivity : 0 ≤ (P.depth + 1) * β)
    (fun x hx ↦ hX.abs_invCouplingSq_sub_le_of_mem_componentNbhd h hφ hβ (mem_sdiff.1 hx).1
      (mem_sdiff.1 hx).2) j ψ U fun p hp hn ↦ ?_).trans_eq (by rw [wilsonCount]; ring)
  obtain ⟨hx, hi, hu⟩ := hU p hp hn
  exact ⟨hx, by simp [hi], hu⟩

/-- **The coupling term of the outer plaquettes** (Core, `lem:wilson-tail`): `|A(eχ_out, c₁)|` is at
most `3 (N+1) β_max 𝒩_𝖻 t²`. -/
theorem IsSmallOld.norm_wilsonOuterCoupling_le [NeZero N] {G : GaugeGroup N}
    (hX : ℓ.IsSmallOld P X) (h : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) {β t : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    (j : Site C.size → ℕ) (c₁ : GField G C.size)
    (h₁ : ∀ p, p.2.1 < p.2.2 → p.1 ∈ ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0 →
      ℓ.wilsonOuterWeight X p ≠ 0 →
      (plaqDev c₁ p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2) :
    ‖ℓ.wilsonOuterCoupling X g φ c₁.toConfig‖ ≤
      3 * (P.depth + 1) * β * ℓ.wilsonCount P X j * t ^ 2 := by
  refine hX.norm_plaquetteAction_coupling_le h hφ hβ j _ c₁ fun p hp hn ↦ ?_
  obtain ⟨hx, hw, hi⟩ := hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p)
    (A := p.1 ∈ ℓ.componentNbhd X 1)
    (fun h ↦ ℓ.unionSites_subset_componentNbhd X (h (mem_plaqCorners_self _ _ _))) hp
    (by simpa [wilsonOuterWeight, Set.indicator] using hn)
  exact ⟨mem_sdiff.2 ⟨hx, hw⟩, by simp [wilsonOuterWeight, hx, hi],
    h₁ p hp (mem_sdiff.2 ⟨hx, hw⟩) hn⟩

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
  rw [wilsonCouplingError]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add (hX.norm_wilsonOuterCoupling_le h hφ hβ j c₁ h₁)
    (hX.norm_plaquetteAction_coupling_le (t := t) h hφ hβ j _ c₀ fun p hp hn ↦ ?_)).trans_eq
      (by ring)
  obtain ⟨hc, hw, hi⟩ := hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero
    (p := p) id hp hn
  have hx := hc (mem_plaqCorners_self _ _ _)
  exact ⟨mem_sdiff.2 ⟨ℓ.unionSites_subset_componentNbhd X hx, hw⟩,
    by simp [wilsonCollarWeight, hc, hi], h₀ p hp (mem_sdiff.2 ⟨hx, hw⟩) hn⟩

end Label

end CoreLean.WilsonLoop
