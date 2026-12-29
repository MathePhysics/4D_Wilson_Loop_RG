module

public import CoreLean.WilsonLoop.Core.CollarLayers
public import CoreLean.WilsonLoop.Core.LumpedActionFirstOrder
public import CoreLean.WilsonLoop.Core.PlaquetteActionOnWeight

/-!
# The first order of the lumped action with the weights of the Core

In Step B, (B1) of the proof of `prop:wilson-local-complex` of the Core the first order of the
action of `c^{(0)}_X` in the fields `x = (B', (g_jB_j)_j)` occurs with the weights `g_n⁻²χ_h`,
`g_n⁻²χ'_h` and `eχ'_h`, where `χ_h` is the indicator of the plaquettes with all their corners in
`Y_h = W_h^{∼3}`, `χ'_h = χ_X - χ_h`, and `e = g''(·)⁻² - g_n⁻²`.  Here the parts (iii)–(v) of (B1)
are stated together for these weights, at real fields of the size of `lem:label-data-real`.

## Main definitions

* `CoreLean.WilsonLoop.Label.nearWeight`, `CoreLean.WilsonLoop.Label.farWeight`: the weights
  `γχ_h` and `γχ'_h` for a function `γ` of the sites.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_plaquettesIn_oldFarSites`: the plaquettes of `X` which
  are not in `Y_h` lie in `𝖷_⋆`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_le_of_base_mem`:
  (B1)(v), the estimate of the derivative for any weight on the plaquettes of `𝖷_⋆`, with the count
  of the sites of a set which contains their base points.  The case of all the sites of `X` is
  `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_le`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_weight_le`:
  (B1)(iii)–(v).

## Implementation notes

* The function `γ` is `g_n⁻²` for (iii) and (iv) and `e` for (v).  By
  `Label.IsSmallOld.abs_invCouplingSq_sub_le` (`lem:treated-coupling`(iii)) the hypothesis on `γ` in
  (v) holds for `e` with `w₀ = (N + 1)β_max`.
* The Core bounds (v) by `C(N + 1)β_max 𝒩ˢ_X (t_X + ρ_⋄)‖δ‖`.  Here it is Cauchy's estimate on the
  polydisc, `S‖δ‖/r_⋄` with the number `S` of (B2) for the weight `eχ'_h`, that is
  `C(N + 1)β_max 𝒩ˢ_X (ρ_⋄/r_⋄)(t + ρ_⋄)‖δ‖`.  Two steps lead to the second term of `η_c`:
  * the number `t` is `Label.labelDataSize` at the radius `ε ≥ r_⋄` of `prop:box-pair`, and not at
    the size `ε₀ ≤ ε` of the real fields, with which the Core forms `t_X`; it is
    `t_X + M⁷(ε - ε₀)`, which for `ε = r_⋄` is at most `t_X + M⁷r_⋄ ≤ t_X + Cρ_⋄`;
  * `‖δ‖ ≤ δ'_n ≤ r_⋄`.

  So (v) is at most `C(N + 1)β_max 𝒩ˢ_X (t_X + ρ_⋄)ρ_⋄`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(iii)–(v)), `lem:treated-coupling`(iii),
  `lem:label-data-real`(ii).
-/

@[expose] public section

open Filter Finset Metric Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The weights -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (γ : Site C.size → ℝ)

/-- **The weight `γχ_h`** (Core, `sec:component-complex`): the function `γ` of the sites, read at
the base of a plaquette, on the plaquettes with all their corners in `Y_h = W_h^{∼3}`, and `0` on
the others. -/
def nearWeight (p : Site C.size × Fin 4 × Fin 4) : ℝ :=
  if p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) then γ p.1 else 0

/-- **The weight `γχ'_h`** (Core, `sec:component-complex`), `χ'_h = χ_X - χ_h`: the function `γ` of
the sites, read at the base of a plaquette, on the plaquettes which are not in `Y_h = W_h^{∼3}`, and
`0` on those of `Y_h`. -/
def farWeight (p : Site C.size × Fin 4 × Fin 4) : ℝ :=
  if p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) then 0 else γ p.1

/-- `γχ_h + γχ'_h = γχ_X`. -/
theorem nearWeight_add_farWeight (p : Site C.size × Fin 4 × Fin 4) :
    ℓ.nearWeight P X γ p + ℓ.farWeight P X γ p = γ p.1 := by
  unfold nearWeight farWeight
  split_ifs <;> simp

variable {ℓ P X}

/-- **The plaquettes of `χ'_h` lie in `𝖷_⋆`** (Core, `prop:wilson-local-complex`, Step B, first
sentence): a plaquette of `X` with a corner outside `W_h^{∼3}` has all its corners at a distance of
at least `½σ` from `W_h^{∼2}`. -/
theorem IsSmallOld.mem_plaquettesIn_oldFarSites (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (h : p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    p ∈ plaquettesIn (ℓ.oldFarSites P X) := by
  obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
  obtain ⟨y, hy, hy₃⟩ := not_subset.1 fun h' ↦ h (mem_plaquettesIn.2 ⟨hlt, h'⟩)
  have hd {x : Site C.size} (hx : x ∈ plaqCorners p.1 p.2.1 p.2.2) : dinf p.1 x ≤ 1 := by
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1
      (plaqCorners_subset_siteNbhd hlt.ne (mem_singleton_self p.1) (mem_plaqCorners_self ..) hx)
    rw [mem_singleton.1 hz] at hxz
    rwa [dinf_comm]
  refine mem_plaquettesIn.2 ⟨hlt, fun x hx ↦ mem_filter.2 ⟨hpX hx, fun w hw ↦ ?_⟩⟩
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 2 1 w hw y (mem_compl.2 hy₃)
  have h₂ := dinf_triangle w p.1 y
  have h₃ := dinf_triangle w x p.1
  have h₄ := hd hx
  have h₅ := hd hy
  have h₆ := C.two_mul_pow_le_M_mul_R_mul_pow (P.oldOrder n + 1) (P.oldOrder n + 1)
  have h₇ : 28 * C.L ^ P.oldOrder n ≤ C.L ^ (P.oldOrder n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hL
  have h₈ := pow_pos C.L_pos (P.oldOrder n)
  rw [dinf_comm x w, dinf_comm x p.1] at *
  omega

/-- The base of a plaquette of `X` with a corner outside `W_h^{∼3}` lies outside `W_h`. -/
theorem IsSmallOld.fst_notMem_oldNbhd_of_notMem (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (h : p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 := fun h' ↦ by
  have := (mem_filter.1 ((mem_plaquettesIn.1 (hX.mem_plaquettesIn_oldFarSites hL hp h)).2
    (mem_plaqCorners_self ..))).2 p.1 (oldNbhd_mono (Nat.zero_le 2) h')
  simp at this

/-- The bound of the weight `γχ_h` by that of `γ` on `Y_h`. -/
theorem abs_nearWeight_le {γ : Site C.size → ℝ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hγ : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, |γ x| ≤ w₀) (p : Site C.size × Fin 4 × Fin 4) :
    |ℓ.nearWeight P X γ p| ≤ w₀ := by
  unfold nearWeight
  split_ifs with h
  · exact hγ _ ((mem_plaquettesIn.1 h).2 (mem_plaqCorners_self ..))
  · rwa [abs_zero]

/-- The bound of the weight `γχ'_h` on the plaquettes of `X` by that of `γ` on `X ∖ W_h`. -/
theorem IsSmallOld.abs_farWeight_le (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {γ : Site C.size → ℝ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hγ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → |γ x| ≤ w₀)
    (p : Site C.size × Fin 4 × Fin 4)
    (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) : |ℓ.farWeight P X γ p| ≤ w₀ := by
  unfold farWeight
  split_ifs with h
  · rwa [abs_zero]
  · exact hγ _ ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..))
      (hX.fst_notMem_oldNbhd_of_notMem hL hp h)

/-- The bound of the weight `γχ'_hη`, `|η| ≤ 1`, on the plaquettes of `X` by that of `γ` on
`X ∖ W_h`. -/
theorem IsSmallOld.abs_farWeight_mul_le (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {γ : Site C.size → ℝ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hγ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → |γ x| ≤ w₀)
    {η : Site C.size × Fin 4 × Fin 4 → ℝ}
    (hη : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |η p| ≤ 1)
    (p : Site C.size × Fin 4 × Fin 4)
    (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) :
    |(ℓ.farWeight P X γ * η) p| ≤ w₀ := by
  rw [Pi.mul_apply, abs_mul, ← mul_one w₀]
  exact mul_le_mul (hX.abs_farWeight_le hL hw₀ hγ p hp) (hη p hp) (abs_nonneg _) hw₀

/-- The weight `γχ'_hη` vanishes on the plaquettes with all their corners in `Y_h`. -/
theorem farWeight_mul_eq_zero (η : Site C.size × Fin 4 × Fin 4 → ℝ)
    {p : Site C.size × Fin 4 × Fin 4} (h : p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    (ℓ.farWeight P X γ * η) p = 0 := by
  rw [Pi.mul_apply, farWeight, ite_eq_left h, zero_mul]

/-- **The base points of the plaquettes of `χ'_hχ_in`** are inner sites of `X` outside `W_h`, whose
number in the units of their layers is uniformly bounded
(`Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le`). -/
theorem IsSmallOld.fst_mem_of_wilsonInnerWeight_ne_zero (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (h₃ : p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) (h : ℓ.wilsonInnerWeight X p ≠ 0) :
    p.1 ∈ ℓ.wilsonInnerSites X \ ℓ.oldNbhd X (P.oldOrder n) 0 :=
  mem_sdiff.2 ⟨mem_wilsonInnerSites_of_wilsonInnerWeight_ne_zero h (mem_plaqCorners_self ..),
    hX.fst_notMem_oldNbhd_of_notMem hL hp h₃⟩

end Label

/-! ### The first order -/

section FirstOrder

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- The lumped action for a difference of two weights. -/
theorem Label.IsSmallOld.lumpedAction_sub_weight {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
    (V : GField G (C.cellNum n)) (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales)
    (F : ComplexData N C.toScales) (ζ ζ' : Site C.size × Fin 4 × Fin 4 → ℝ) :
    hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F (ζ - ζ') =
      hX.lumpedAction hL 𝔫 Z V V₀ F ζ - hX.lumpedAction hL 𝔫 Z V V₀ F ζ' :=
  funext fun _ ↦ plaquetteActionOn_sub_weight _ _ _ _

/-- The lumped action for a multiple of a weight. -/
theorem Label.IsSmallOld.lumpedAction_smul_weight {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
    (V : GField G (C.cellNum n)) (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales)
    (F : ComplexData N C.toScales) (g : ℝ) (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F (g • ζ) =
      (g : ℂ) • hX.lumpedAction hL 𝔫 Z V V₀ F ζ :=
  funext fun _ ↦ plaquetteActionOn_smul_weight _ _ _ _

/-- **The first order of the action of the plaquettes of `𝖷_⋆`** (Core, `prop:wilson-local-complex`,
Step B, (B1)(v), with `cor:label-data-orders`(i)): in the setting of
`HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le_of_base_mem`, for a weight `ζ` of any
sign with `|ζ| ≤ w₀` on the plaquettes of `X`, which vanishes at those with a corner outside `𝖷_⋆`,
and a set `T` of sites which contains the base points of the plaquettes of `X` with `ζ ≠ 0`, the
derivative at `x = 0` of the lumped action at the averages `e^{i𝔠}V`, `‖𝔠‖_∞ < r_⋄`, is at most
`2S/r_⋄`, with the number `S` for `w₀` (`Label.IsSmallOld.lumpedActionBoundOn`). -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_le_of_base_mem
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc CX a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) → Label.labelDataSize C P n δ ε ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ < rd →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → ζ p = 0) →
      ∀ {T : Finset (Site C.size)},
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 → p.1 ∈ T) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex ζ (𝔠, x)) 0‖ ≤
        2 * hX.lumpedActionBoundOn hL 𝔫 T Kd.B₆ C₂₄ Kc CX δ ε rd w₀ / rd := by
  obtain ⟨Kc, CX, a₀, δ, hKc, hCX, ha₀, hδ, H⟩ :=
    hS.exists_quadraticTail_action_sub_le_of_base_mem hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, CX, a₀, δ, hKc, hCX, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, c, hc₁, hc₁', hc₁'', hcX, hc₀, H⟩ := H a ha haa
  refine ⟨c₁, cX, c, hc₁, hc₁', hc₁'', hcX, hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε hF hsize hsm 𝔠 h𝔠 ζ w₀ hw₀ hζ hζX T hT
  obtain ⟨S, hS'⟩ : ∃ S, S = hX.lumpedActionBoundOn hL 𝔫 T Kd.B₆ C₂₄ Kc CX δ ε rd w₀ := ⟨_, rfl⟩
  rw [← hS']
  -- a weight which is not negative
  have key {w : Site C.size × Fin 4 × Fin 4 → ℝ}
      (hw : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), 0 ≤ w p ∧ w p ≤ w₀)
      (hwX : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → w p = 0)
      (hwT : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), w p ≠ 0 → p.1 ∈ T) :
      DifferentiableAt ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V
        (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex w (𝔠, x)) 0 ∧
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
        F.toComplex w (𝔠, x)) 0‖ ≤ S / rd := by
    obtain ⟨hana, -, hbd, -⟩ := H hL h𝔫 h𝔱 hX hPa hrd hrdε hZ.pow_sixteen hZ.pow_five hsize hsm hF
      hZ.data_eq hZ.coord_eq hZ.isRegularCentre hw₀ hw hwX hwT _ rfl
    rw [← hS'] at hbd
    have hmem {x : hX.OrderCoordinates hL hG} (hx : x ∈ ball 0 rd) :
        ((𝔠, x) : ℓ.OuterCoordinates P.toOperationParams X hG × hX.OrderCoordinates hL hG) ∈
          ball 0 rd ×ˢ ball 0 rd := ⟨mem_ball_zero_iff.2 h𝔠, hx⟩
    have hd (x) (hx : x ∈ ball 0 rd) : DifferentiableAt ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V
        (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex w (𝔠, x)) x :=
      (hana _ (hmem hx)).differentiableAt.comp x
        ((differentiableAt_const 𝔠).prodMk differentiableAt_id)
    refine ⟨hd 0 (mem_ball_self hrd), ?_⟩
    rw [← fderiv_sub_const (hX.lumpedAction (hG := hG) hL 𝔫 Z V
      (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex w 0)]
    exact norm_fderiv_le_of_forall_mem_ball_norm_le hrd
      (fun x hx ↦ ((hd x hx).sub_const _).differentiableWithinAt) fun x hx ↦ hbd _ (hmem hx)
  obtain ⟨hd₁, h₁⟩ := key (w := fun p ↦ max (ζ p) 0)
    (fun p hp ↦ ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hζ p hp)) hw₀⟩)
    (fun p hp h ↦ by simp [hζX p hp h])
    (fun p hp h ↦ hT p hp fun h0 ↦ h (by simp [h0]))
  obtain ⟨hd₂, h₂⟩ := key (w := fun p ↦ max (-ζ p) 0)
    (fun p hp ↦ ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hζ p hp)) hw₀⟩)
    (fun p hp h ↦ by simp [hζX p hp h])
    (fun p hp h ↦ hT p hp fun h0 ↦ h (by simp [h0]))
  have hsplit : ζ = (fun p ↦ max (ζ p) 0) - fun p ↦ max (-ζ p) 0 :=
    funext fun p ↦ (max_zero_sub_eq_self (ζ p)).symm
  rw [hsplit, hX.lumpedAction_sub_weight]
  refine ((congrArg norm (fderiv_sub hd₁ hd₂)).trans_le (norm_sub_le _ _)).trans ?_
  rw [mul_div_assoc, two_mul]
  exact add_le_add h₁ h₂

/-- **The first order of the action of the plaquettes of `𝖷_⋆`** (Core, `prop:wilson-local-complex`,
Step B, (B1)(v), with `cor:label-data-orders`(i)), with the count of all the sites of `X` and
`ε = r_⋄`: the case `T = X` of
`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_le_of_base_mem`. In the setting
of `HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le`, for a weight `ζ` of any sign with
`|ζ| ≤ w₀` on the plaquettes of `X`, which vanishes at those with a corner outside `𝖷_⋆`, the
derivative at `x = 0` of the lumped action at the averages `e^{i𝔠}V`, `‖𝔠‖_∞ < r_⋄`, is at most
`2S/r_⋄`, with the number `S` for `w₀` (`Label.IsSmallOld.lumpedActionBound`). -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc CX a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' rd (2 * a) V F.toComplex Z →
      hX.IsRealFields hL 𝔫 rd V F 0 (fun _ _ ↦ 0) → Label.labelDataSize C P n δ rd ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ < rd →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → ζ p = 0) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V)
          F.toComplex ζ (𝔠, x)) 0‖ ≤
        2 * hX.lumpedActionBound hL 𝔫 Kd.B₆ C₂₄ Kc CX δ rd w₀ / rd := by
  obtain ⟨Kc, CX, a₀, δ, hKc, hCX, ha₀, hδ, H⟩ :=
    hS.exists_norm_fderiv_lumpedAction_le_of_base_mem hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, CX, a₀, δ, hKc, hCX, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, c, hc₁, hc₁', hc₁'', hcX, hc₀, H⟩ := H a ha haa
  refine ⟨c₁, cX, c, hc₁, hc₁', hc₁'', hcX, hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R rd V F Z hZ hF hsize hsm 𝔠 h𝔠 ζ w₀ hw₀ hζ hζX
  exact H h𝔫 h𝔱 hPa hZ hZ.pos le_rfl hF hsize hsm h𝔠 hw₀ hζ hζX
    fun p hp _ ↦ (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..)

/-- The condition on the radius for a larger constant `c₁₀`. -/
theorem Label.IsSmallOld.IsPairCentre.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {rd a : ℝ} {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (h : hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ rd a V F Z) (hc : c₁₀ ≤ c₁₀') :
    hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀' rd a V F Z :=
  { h with
    pow_sixteen := h.pow_sixteen.trans (by linarith)
    pow_five := h.pow_five.trans (by linarith) }

omit [NeZero N] [CompactSpace G.carrier] in
/-- The number `S` increases in `K_⋄` and decreases in the rate `δ`. -/
theorem Label.IsSmallOld.lumpedActionBoundOn_mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (T : Finset (Site C.size)) {B₆ Kc Kc' CX δ δ' ε rd w₀ : ℝ} (hB₆ : 0 ≤ B₆) (hC₂₄ : 0 ≤ C₂₄)
    (hKc : 0 ≤ Kc) (hK : Kc ≤ Kc') (hCX : 0 ≤ CX) (hδ : δ' ≤ δ) (hε : 0 ≤ ε) (hrd : 0 ≤ rd)
    (hw₀ : 0 ≤ w₀) :
    hX.lumpedActionBoundOn hL 𝔫 T B₆ C₂₄ Kc CX δ ε rd w₀ ≤
      hX.lumpedActionBoundOn hL 𝔫 T B₆ C₂₄ Kc' CX δ' ε rd w₀ := by
  have hNs := (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount_nonneg T
  have hs₀ := Label.labelDataSize_nonneg (C := C) (P := P) (n := n) (δ := δ) hε
  have hs := Label.labelDataSize_antitone (C := C) (P := P) (n := n) (ε := ε) hδ
  unfold lumpedActionBoundOn
  have h₀ : 0 ≤ 1 + C₂₄ * (C.M : ℝ) ^ 7 := by positivity
  have hKc' := hKc.trans hK
  gcongr

/-- **The plaquettes of the centre near the old region** (Core, `prop:wilson-local-complex`, Step 0
at `B' = 0`, `B_j = 0`): there are `a₀ > 0`, `δ > 0` and `C₀ ≥ 1`, and for `a_⋆ ≤ a₀` numbers
`0 < c₁₀'' ≤ c₁₀` and `c_X > 0`, chosen before the lattice, the label and the fields, such that for
the real centre `Z` of the pair at vanishing fields, with `eq:box-general-smallness` for `c₁₀''` and
the size `labelDataSize` at `r_⋄` at most `c_X`, and `V` with plaquettes of at most `ε ≤ r_⋄` in
`X`, the plaquettes in `W_h^{∼3}` with a corner outside `W_h^{∼2}` of the configurations `c^{(m)}_X`
of the centre are at most `C₀(M⁷L^{-2N}ε + a_⋆e^{-δLMR_{h+1}})` in the unit `a_h`. -/
theorem HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_centre_le (hL28 : 28 ≤ L)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ C₀ : ℝ, 0 < a₀ ∧ 0 < δ ∧ 1 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {rd a' : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' rd a' V F.toComplex Z →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ rd → hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) →
      Label.labelDataSize C P n δ rd ≤ cX →
      ∀ m ≤ P.depth, ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3),
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 2) →
        (plaqDev ((hX.realLabelConfig hL 𝔫 Z.data Z.coord m).extend 1) p : ℝ) ≤
          C₀ * ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε +
            P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) *
              (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
  obtain ⟨a₀, δ, C₀, ha₀, hδ, hC₀, H⟩ :=
    hS.exists_plaqDev_realLabelConfig_le hL28 hK hMc hc hb hQ
  obtain ⟨c₂, hc₂, -, H₂⟩ := hS.exists_lastStageData_pairReference_eq hL28 hK hMc hc hb
  refine ⟨a₀, δ, C₀, ha₀, hδ, hC₀, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hc₁', hcX, H⟩ := H a ha haa
  refine ⟨min c₁ c₂, cX, by positivity, (min_le_left _ _).trans hc₁', hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R rd a' V F Z hZ ε hε hεrd hF hsize m hm p hp hp₂
  have hZ₁ := hZ.mono (min_le_left c₁ c₂)
  have hZ₂ := hZ.mono (min_le_right c₁ c₂)
  obtain ⟨W, hW, H⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    ((mul_le_mul_of_nonneg_left hεrd (by positivity)).trans hZ₁.pow_sixteen)
    ((mul_le_mul_of_nonneg_left hεrd (by positivity)).trans hZ₁.pow_five)
    ((Label.labelDataSize_mono_eps hεrd).trans hsize) R V F _ _ hF
  obtain rfl : W = Z.data := Data.toComplex_injective ((hW.trans (H₂ hL h𝔫 h𝔱 hX hε hεrd
    hZ₂.pow_sixteen hZ₂.pow_five hF.plaqSmallOn R _ _)).trans hZ.data_eq.symm)
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have key := (H 0 (fun _ ↦ 0) le_rfl (P.δ'_pos n).le (fun i hi b hb ↦ by simp)
    (fun m hm ↦ by simp [Label.StageCoordinates.toForms]) (fun j _ _ ↦ (P.δ'_pos j).le) m
      (by omega)).2 p hp fun h' ↦ hp₂ (mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, h'⟩)
  rw [sum_const_zero, add_zero, add_zero] at key
  rwa [hZ.coord_eq]

omit [NeZero N] [CompactSpace G.carrier] in
/-- The size of the plaquettes of the centre near the old region is at most `labelDataSize`. -/
private theorem Label.plaqSize_le_labelDataSize {C : CubeSystem} {P : ROperationParams} {n : ℕ}
    {δ δ' θ ε rd : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hε : 0 ≤ ε) (hεrd : ε ≤ rd) (hδ : δ ≤ δ') :
    (C.M : ℝ) ^ 7 * θ ^ 2 * ε +
      P.aStar * Real.exp (-(δ' * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤
        labelDataSize C P n δ rd := by
  have h₂ : (C.M : ℝ) ^ 7 * θ ^ 2 * ε ≤ (C.M : ℝ) ^ 7 * rd :=
    mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hθ₀ hθ₁)) hεrd hε
      (by positivity)
  have h₃ : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have h₄ := (P.δ'_pos n).le
  have h₅ : P.aStar * Real.exp (-(δ' * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤
      P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := by
    have := P.aStar_pos
    gcongr
  rw [labelDataSize]
  linarith

/-- The bound of (B1)(iv) with one constant and one rate. -/
private theorem oldNbhd_bound_le {C₁ C₂ C₄ w₀ T u v E e e' x : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₄ : 1 ≤ C₄) (hw₀ : 0 ≤ w₀) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (he : e ≤ E)
    (he' : e' ≤ E) (hE : 0 ≤ E) :
    C₂ * w₀ * T ^ 4 * (C₄ * (u + e') + v + e) * x ≤
      (1 + C₁ + 2 * C₂ * C₄) * w₀ * T ^ 4 * (u + v + E) * x := by
  calc _ ≤ C₂ * w₀ * T ^ 4 * (2 * C₄ * (u + v + E)) * x := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left he' (zero_le_one.trans hC₄)]
    _ = 2 * C₂ * C₄ * w₀ * T ^ 4 * (u + v + E) * x := by ring
    _ ≤ _ := by
        gcongr
        linarith

/-- **The first order of the lumped action with the weights of the Core** (Core,
`prop:wilson-local-complex`, Step B, (B1)(iii)–(v)).  There are `ϱ`, depending on the numbers `K`
and `Kd` only, and for `M_c ≥ ϱ` and the numbers of the box and of `lem:two-minimisers`(ii) there
are `K_⋄, C_X, C₀ ≥ 1`, `a₀ > 0` and `δ > 0`, and for every `a_⋆ ≤ a₀` numbers `0 < c₁₀'' ≤ min
(c₁₀, c₁₀')`, `c_X > 0` and `c_⋄ > 0`, chosen before the lattice, the label and the fields, with the
following property.  Let `Z` be the real centre of the pair at vanishing fields, with
`eq:box-general-smallness` for `c₁₀''` at `ε`, let `V` and `F` have the bounds of
`lem:label-data-real` with `ε₀ ≤ ε`, with `labelDataSize` at `ε` at most `c_X`, let `0 < r_⋄ ≤ ε`
with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and let `‖𝔠‖_∞ ≤ ρ_c < r_⋄`.  With `σ` the side of the cubes
of `𝗋_{h+1}` and `T = L M R_{h+1}`, for the derivatives at `0`, at the averages `e^{i𝔠}V`:

* (iii) if `|γ| ≤ w₀` on `X ∖ W_h`, that of the action with the weight `γχ'_hη` in a direction
  `(B', 0)`, `B'` zero at a distance of more than `½σ` from `W_h^{∼2}`, is at most
  `C₀w₀𝒩ˢe^{-δT}‖B'‖`, with `𝒩ˢ` the number of the sites of `𝒯` in the units of their layers;
* (iv) if `|γ| ≤ w₀` on `Y_h`, that of the action with the weight `γχ_h` in a direction
  `x = (B', (g_jB_j)_j)`, `B'` zero within less than `½σ` of `W_h^{∼2}`, is at most
  `C₀w₀T⁴(M⁷L^{-2N}ε₀ + C₂₄M⁷ρ_cL^{-N} + e^{-δT})‖x‖`;
* (v) if `|γ| ≤ w₀` on `X ∖ W_h`, the norm of that of the action with the weight `γχ'_hη` is at
  most `2S/r_⋄`, with the number `S` for `w₀` and the sites of `𝒯`
  (`Label.IsSmallOld.lumpedActionBoundOn`).

Here `|η| ≤ 1` on the plaquettes of `X`, and `𝒯` contains the base points of those with `η ≠ 0`
which are not in `Y_h`.  The Core has `η = 1` and counts all the sites of `X`, `𝒯 = X`; their number
is not bounded in `n` (`Label.IsSmallOld.pow_three_le_scaledSiteCount`).  With `η = χ_in` the set
`𝒯` of the inner sites of `X` outside `W_h` is admitted
(`Label.IsSmallOld.fst_mem_of_wilsonInnerWeight_ne_zero`), whose number is bounded; for the
plaquettes with `χ_in = 0` see `HasSupportMovedMinimiser.exists_norm_lumpedAction_collar_sub_le`.

In the Core `γ = g_n⁻²` in (iii) and (iv), and `γ = e = g''(·)⁻² - g_n⁻²`,
`w₀ = (N + 1)β_max` in (v) (`Label.IsSmallOld.abs_invCouplingSq_sub_le`). -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_weight_le
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc CX C₀ a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε → hX.IsRealFields hL 𝔫 ε₀ V F 0 (fun _ _ ↦ 0) →
      Label.labelDataSize C P n δ ε ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {ρ : ℝ}, 0 < ρ → ρ < rd → ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ρ →
      ∀ {γ : Site C.size → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      ((∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → |γ x| ≤ w₀) →
        ∀ {η : Site C.size × Fin 4 × Fin 4 → ℝ} {T : Finset (Site C.size)},
        (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |η p| ≤ 1) →
        (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
          p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) → η p ≠ 0 → p.1 ∈ T) →
        ∀ {B' : hX.BoxCoordinates hL hG},
        (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
          ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
            C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) →
        ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
            F.toComplex (ℓ.farWeight P.toOperationParams X γ * η) (𝔠, x)) 0
              (B', 0)‖ ≤
          C₀ * w₀ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * ‖B'‖) ∧
      ((∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, |γ x| ≤ w₀) →
        ∀ {B' : hX.BoxCoordinates hL hG},
        (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
          ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
            C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
        ∀ (B : (j : Finset.Ico (P.oldOrder n) n) →
          (ℓ.stageCoordinateSets P.toOperationParams X j (Finset.mem_Ico.mp j.2).2).starBonds →
            LieSpace hG)
          {x : hX.OrderCoordinates hL hG}, x = (B', fun j b ↦ LieSpace.toLieC hG (B j b)) →
        ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
            F.toComplex (ℓ.nearWeight P.toOperationParams X γ) (𝔠, x)) 0 x‖ ≤
          C₀ * w₀ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
            ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε₀ +
              C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹ +
              Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) * ‖x‖) ∧
      ((∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → |γ x| ≤ w₀) →
        ∀ {η : Site C.size × Fin 4 × Fin 4 → ℝ} {T : Finset (Site C.size)},
        (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |η p| ≤ 1) →
        (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
          p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) → η p ≠ 0 → p.1 ∈ T) →
        ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
            F.toComplex (ℓ.farWeight P.toOperationParams X γ * η) (𝔠, x)) 0‖ ≤
          2 * hX.lumpedActionBoundOn hL 𝔫 T Kd.B₆ C₂₄ Kc CX δ ε rd w₀ / rd) := by
  obtain ⟨C₁, δ₁, ϱ₁, hC₁, hδ₁, H₁⟩ := hS.exists_norm_fderiv_lumpedAction_box_le_of_base_mem hK
  obtain ⟨C₂, δ₂, ϱ₂, hC₂, hδ₂, H₂⟩ := hS.exists_norm_fderiv_lumpedAction_oldNbhd_le hK
  refine ⟨max ϱ₁ ϱ₂, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨Kc₁, a₁, hKc₁, ha₁, H₁⟩ := H₁ hMc hϱ₁ hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₂, a₂, hKc₂, ha₂, H₂⟩ := H₂ hMc hϱ₂ hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₃, CX, a₃, δ₃, hKc₃, hCX, ha₃, hδ₃, H₃⟩ :=
    hS.exists_norm_fderiv_lumpedAction_le_of_base_mem hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨a₄, δ₄, C₄, ha₄, hδ₄, hC₄, H₄⟩ :=
    hS.exists_plaqDev_realLabelConfig_centre_le hL28 hK hMc hc hb hQ
  refine ⟨max Kc₁ (max Kc₂ Kc₃), CX, 1 + C₁ + 2 * C₂ * C₄,
    min (min (a₁ / 2) (a₂ / 2)) (min (min a₃ a₄) 1), min (min δ₁ δ₂) (min δ₃ δ₄),
    hKc₁.trans (le_max_left _ _), hCX, by
      linarith [mul_nonneg (mul_nonneg zero_le_two hC₂) (zero_le_one.trans hC₄)],
    by positivity, by positivity, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₁, haa₂⟩, ⟨haa₃, haa₄⟩, haa₅⟩ := haa
  obtain ⟨c₁, hc₁, H₁⟩ := H₁ a ha (by linarith)
  obtain ⟨c₂, hc₂, H₂⟩ := H₂ a ha (by linarith)
  obtain ⟨d₃, cX₃, c₃, hd₃, hd₃', hd₃'', hcX₃, hc₃, H₃⟩ := H₃ a ha haa₃
  obtain ⟨d₄, cX₄, hd₄, -, hcX₄, H₄⟩ := H₄ a ha haa₄
  have hC₄₀ : 0 < C₄ := by linarith
  have hC₂₄₀ : 0 < C₂₄ := by linarith
  refine ⟨min d₃ d₄, min (min (min cX₃ cX₄) (a₂ / C₄)) (min c₁ c₂ / C₂₄), min c₁ (min c₂ c₃),
    by positivity, (min_le_left _ _).trans hd₃', (min_le_left _ _).trans hd₃'', by positivity,
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε ε₀ hε₀ hεε hF hsize hsm ρ hρ hρrd 𝔠
    h𝔠 γ w₀ hw₀
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((C.L : ℝ) ^ P.depth)⁻¹ := ⟨_, rfl⟩
  have hT₀ : 0 ≤ T := by rw [hT]; positivity
  have hθ₀ : 0 ≤ θ := by rw [hθ]; positivity
  have hθ₁ : θ ≤ 1 := by
    rw [hθ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hZ₃ := hZ.mono ((min_le_left d₃ d₄).trans hd₃'')
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (min δ₁ δ₂) (min δ₃ δ₄) := ⟨_, rfl⟩
  rw [← hδ] at hsize ⊢
  have hδle : δ ≤ min (min δ₁ δ₂) (min δ₃ δ₄) := hδ.le
  simp only [le_min_iff] at hδle hsize hsm
  obtain ⟨⟨hδl₁, hδl₂⟩, hδl₃, hδl₄⟩ := hδle
  obtain ⟨⟨⟨hs₃, hs₄⟩, hs₂⟩, hsM⟩ := hsize
  obtain ⟨hsm₁, hsm₂, hsm₃⟩ := hsm
  have hκ {K' c' : ℝ} (h1 : 1 ≤ K') (hK' : K' ≤ max Kc₁ (max Kc₂ Kc₃))
      (h : max Kc₁ (max Kc₂ Kc₃) ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c') :
      K' ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c' := le_trans (by gcongr) h
  have hexp {δ' : ℝ} (h : δ ≤ δ') : Real.exp (-(δ' * T)) ≤ Real.exp (-(δ * T)) := by gcongr
  have hM₇ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ min c₁ c₂ := by
    rw [mul_assoc, ← le_div_iff₀' hC₂₄₀]
    exact (Label.le_of_labelDataSize_le hZ.pos.le hsM).1
  have hmem {η : Site C.size × Fin 4 × Fin 4 → ℝ} {𝒯 : Finset (Site C.size)}
      (h𝒯 : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) → η p ≠ 0 → p.1 ∈ 𝒯) (p)
      (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
      (h : (ℓ.farWeight P.toOperationParams X γ * η) p ≠ 0) : p.1 ∈ 𝒯 :=
    h𝒯 p hp (fun h' ↦ h (Label.farWeight_mul_eq_zero γ η h')) (right_ne_zero_of_mul h)
  refine ⟨fun hγ η 𝒯 hη h𝒯 B' hB' ↦ ?_, fun hγ B' hB' B x hx ↦ ?_, fun hγ η 𝒯 hη h𝒯 ↦ ?_⟩
  · refine (H₁ h𝔫 h𝔱 hZ₃ hrd hrdε (hM₇.trans (min_le_left _ _))
      (hκ hKc₁ (le_max_left _ _) hsm₁) (h𝔠.trans hρrd.le) hB' hw₀
      (hX.abs_farWeight_mul_le hL hw₀ hγ hη)
      (fun p _ h0 h ↦ h0 (Label.farWeight_mul_eq_zero γ η h)) (hmem h𝒯)).trans ?_
    have hNs := (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount_nonneg 𝒯
    rw [← hT]
    gcongr
    linarith [mul_nonneg (mul_nonneg zero_le_two hC₂) hC₄₀.le]
  · -- the size of the plaquettes of the centre
    obtain ⟨α, hα⟩ : ∃ α, α = C₄ * ((C.M : ℝ) ^ 7 * θ ^ 2 * ε₀ + P.aStar * Real.exp (-(δ₄ * T))) :=
      ⟨_, rfl⟩
    have haS := P.aStar_pos
    have hαc : α ≤ a₂ := by
      rw [hα, ← le_div_iff₀' hC₄₀, hT]
      exact (Label.plaqSize_le_labelDataSize hθ₀ hθ₁ hε₀.le hεε hδl₄).trans hs₂
    have hbd := H₂ h𝔫 h𝔱 hZ₃ hrd hrdε (hM₇.trans (min_le_right _ _))
      (hκ hKc₂ ((le_max_left _ _).trans (le_max_right _ _)) hsm₂) hρ hρrd.le
      h𝔠 (α := α) (by rw [hα]; positivity) hαc
      (by
        rw [hα, hT, hθ]
        exact H₄ h𝔫 h𝔱 hPa (hZ.mono (min_le_right _ _)) hε₀ hεε hF
          ((Label.labelDataSize_antitone hδl₄).trans hs₄))
      hB' B hw₀ (fun p _ ↦ Label.abs_nearWeight_le hw₀ hγ p)
      (fun p _ h0 ↦ by_contra fun h ↦ h0 (ite_eq_right h)) hx
    refine hbd.trans ?_
    rw [hX.spacing_oldOrder_div, ← hθ, ← hT, hα]
    exact oldNbhd_bound_le hC₁ hC₂ hC₄ hw₀ (by positivity) (by positivity) (norm_nonneg _)
      (hexp hδl₂) ((mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith)).trans (hexp hδl₄))
      (Real.exp_nonneg _)
  · refine (H₃ h𝔫 h𝔱 hPa (hZ.mono (min_le_left _ _)) hrd hrdε
      { hF with plaqSmallOn := hF.plaqSmallOn.mono hεε }
      ((Label.labelDataSize_antitone hδl₃).trans hs₃)
      (hκ hKc₃ ((le_max_right _ _).trans (le_max_right _ _)) hsm₃) (h𝔠.trans_lt hρrd) hw₀
      (hX.abs_farWeight_mul_le hL hw₀ hγ hη)
      (fun p hp h ↦ Label.farWeight_mul_eq_zero γ η <| by_contra fun h' ↦
        h (hX.mem_plaquettesIn_oldFarSites hL hp h')) (hmem h𝒯)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hX.lumpedActionBoundOn_mono hL 𝔫 _ Kd.B₆_nonneg hC₂₄₀.le (zero_le_one.trans hKc₃)
        ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hCX) hδl₃ hZ.pos.le hrd.le
        hw₀)
      zero_le_two) hrd.le

end FirstOrder

end CoreLean.WilsonLoop
