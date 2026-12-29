module

public import CoreLean.WilsonLoop.Core.LabelDataComplexFamily
public import CoreLean.WilsonLoop.Core.LabelDataOrders
public import CoreLean.WilsonLoop.Core.LumpedActionReal
public import CoreLean.WilsonLoop.Core.OldRegionLabelAction

/-!
# The lumped action as a holomorphic function of the data of a label

Step B of the proof of `prop:wilson-local-complex` of the Core considers the action of `c^{(0)}_X`
on the plaquettes away from the old region as a function of the exponents `𝔠` of the averages and of
the fields `x = (B', (g_jB_j)_j)` of the component.  Here this function, for a weight which vanishes
at the plaquettes with a corner outside `𝖷_⋆`, is shown to be holomorphic on the polydisc of radius
`r_⋄` about the centre with vanishing fields, and to differ there from its value at the centre by at
most a number `S` (`cor:label-data-orders`(i)).  By `cor:label-data-orders`(ii) its part of the
order at least two in `x` changes little with `𝔠`: this is (B2) of that proof.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.lumpedAction`: the action of `c^{(0)}_X` as a function of
  `(𝔠, x)`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lumpedActionBoundOn`: the number `S` with the count of the
  sites of a set `T`; `CoreLean.WilsonLoop.Label.IsSmallOld.lumpedActionBound` is that of `T = X`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_analyticOnNhd_lumpedAction`: the lumped
  action is holomorphic, for every weight.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le_of_base_mem`, and
  `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le`, its case
  `T = X`.

## Implementation notes

The background of the box does not depend on `x`, so that the part of the order at least two of the
function `Ψ` of the Core is that of the action of `c^{(0)}_X` alone, with the sign changed.

As in `lem:label-data-complex`, the size `ε` of the real fields is at least the radius `r_⋄` of the
polydisc.

The number `𝒩ˢ_X` counts all the sites of `X`, also those of the fine layers of the localised
sequence next to the complement of `X`; it is at least `(M L^n)³`
(`Label.IsSmallOld.pow_three_le_scaledSiteCount`, `Core/CollarCount.lean`).  For a weight which
vanishes there only the sites of a set `T` which contains the base points of its plaquettes enter.
The set `T` to be used is that of the inner sites of `X` outside of `W_h`, with the uniform count
`Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le`; the plaquettes with other base points in
`X \ W_h` are those of the outer collar, where
`HasSupportMovedMinimiser.exists_norm_action_collar_sub_le` applies.

## References

* Core, `prop:wilson-local-complex` (Step B, (B2)), `cor:label-data-orders`,
  `lem:label-data-complex`.
-/

@[expose] public section

open Metric Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The action of `c^{(0)}_X` with the weight `w` on the plaquettes of `X`**, as a function of the
exponents `𝔠` of the averages `e^{i𝔠}V` and the fields `x = (B', (g_jB_j)_j)` of the component
(Core, `prop:wilson-local-complex`, Step B). -/
def Label.IsSmallOld.lumpedAction {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hG : G.LieInput} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales)
    (w : Site C.size × Fin 4 × Fin 4 → ℝ)
    (p : ℓ.OuterCoordinates P X hG × hX.OrderCoordinates hL hG) : ℂ :=
  plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 p)

/-- **The number `S` of (B2) with the count of the sites of `T`** (Core,
`prop:wilson-local-complex`, `cor:label-data-orders`(i)):
`180 w₀ 𝒩ˢ(T) ρ_⋄ (√N L² C_X s + 10 ρ_⋄)`, with `𝒩ˢ(T)` the number of the sites of `T` in the units
of the layers of the first stage (`DomainSeq.scaledSiteCount`),
`ρ_⋄ = 2L²B₆K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄`, for a weight of at most `w₀` and the size `s`
(`Label.labelDataSize`) of the real fields for `ε`. -/
def Label.IsSmallOld.lumpedActionBoundOn {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (T : Finset (Site C.size)) (B₆ C₂₄ Kc CX δ ε rd w₀ : ℝ) : ℝ :=
  180 * w₀ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
    (2 * ((C.L : ℝ) ^ 2 * (B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd))))) *
    (Real.sqrt N * ((C.L : ℝ) ^ 2 * (CX * Label.labelDataSize C P n δ ε)) +
      10 * (2 * ((C.L : ℝ) ^ 2 *
        (B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd))))))

/-- **The number `S` of (B2)** (Core, `prop:wilson-local-complex`, `cor:label-data-orders`(i)):
the number `Label.IsSmallOld.lumpedActionBoundOn` with the count of all the sites of `X` and the
size of the real fields for `ε = r_⋄`. -/
def Label.IsSmallOld.lumpedActionBound {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (B₆ C₂₄ Kc CX δ rd w₀ : ℝ) : ℝ :=
  hX.lumpedActionBoundOn hL 𝔫 ((C.pi n ℓ.ord_le).unionSites X) B₆ C₂₄ Kc CX δ rd rd w₀

omit [NeZero N] [CompactSpace G.carrier] in
/-- The number `S` is that of the set `T` of all the sites of `X`, for `ε = r_⋄`. -/
theorem Label.IsSmallOld.lumpedActionBound_eq_lumpedActionBoundOn {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (B₆ C₂₄ Kc CX δ rd w₀ : ℝ) :
    hX.lumpedActionBound hL 𝔫 B₆ C₂₄ Kc CX δ rd w₀ = hX.lumpedActionBoundOn hL 𝔫
      ((C.pi n ℓ.ord_le).unionSites X) B₆ C₂₄ Kc CX δ rd rd w₀ := rfl

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The lumped action is holomorphic on the polydisc of the data, for every weight** (Core,
`cor:label-data-orders`, `lem:label-data-complex`): there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every
`a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the fields, such
that in the setting of `prop:box-pair` at `ε`, with `C₂₄M⁷ε ≤ c_⋄`, for the real centre `Z` with the
averages `V` and vanishing fields, with regular data, and for `0 < r_⋄ ≤ ε` with
`K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, the function `Label.IsSmallOld.lumpedAction` is holomorphic for
`‖𝔠‖_∞, ‖x‖_∞ < r_⋄`. -/
theorem HasSupportMovedMinimiser.exists_analyticOnNhd_lumpedAction
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X) {ε rd : ℝ}, 0 < rd → rd ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {R : SignedPerm (Fin 4)} {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ {F : ComplexData N C.toScales} {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig 0 F →
      Z.coord = (fun _ _ ↦ 0) → hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      ∀ w : Site C.size × Fin 4 × Fin 4 → ℝ, AnalyticOnNhd ℂ
        (hX.lumpedAction (hG := hG) hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F w)
          (ball 0 rd ×ˢ ball 0 rd) := by
  obtain ⟨Kc, Cgm, c₀, hKc, -, hc₀, hdata⟩ :=
    hS.exists_labelData_complex_analytic.{0} hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨Kc, c₀, hKc, hc₀, fun a ha haa ↦ ?_⟩
  obtain ⟨c, hc, hdata⟩ := hdata a ha haa
  refine ⟨min c c₀, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε rd hrd hrdε h16 h5 hM₇ hsm R V hV F Z hZd hZc hZ w
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  refine analyticOnNhd_plaquetteActionOn _ w fun μ x hx p hp ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := Label.IsSmallOld.isNearRealFields_and_analyticAt (hX := hX)
    (hL := hL) V (p := p) (r := rd) ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩
  obtain ⟨-, -, hana⟩ := (hdata C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P
    X hX ε rd hrd hrdε h16 h5
    (hM₇.trans (min_le_right _ _)) V hV
    R F 0 (fun j hj b' _ ↦ ⟨(G.lieSubmodule hG).zero_mem, by simpa using hc₀.le⟩) Z hZd
    hZ (fun m hm ↦ by
      simpa only [hZc, Label.StageCoordinates.toForms, map_zero, norm_zero] using hc₀.le)
    (hsm.trans (min_le_left _ _)) (fun q ↦ q.1.move V) (fun q ↦ q.2.1.toField)
    (fun q ↦ q.2.2.toForms) p (by rw [hZc]; exact h1) h2 h3 h4).2 0 (Nat.zero_le _)
  exact hana (μ, x) hx

/-- **The lumped action on the polydisc of the data** (Core, `prop:wilson-local-complex`, Step B,
(B2); `cor:label-data-orders`).  There are `K_⋄, C_X ≥ 1`, `a₀ > 0` and `δ > 0`, and for every
`a_⋆ ≤ a₀` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')`, `c_X > 0` and `c_⋄ > 0`, chosen before the
lattice, the label and the fields, with the following property.  Let `ε` satisfy
`eq:box-general-smallness` with `c₁₀''`, let `V` and `F` have the bounds of `lem:label-data-real`
with `ε`, of a size of at most `c_X`, and let `Z` be the real centre with the averages `V` and
vanishing fields, with regular data.  Let `0 < r_⋄ ≤ ε` and `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, as in
`lem:label-data-complex`.  Let `0 ≤ w ≤ w₀` be a
weight on the plaquettes of `X` which vanishes at those with a corner outside `𝖷_⋆`
(`Label.oldFarSites`), let `T` be a set of sites which contains the base points of the plaquettes
of `X` with `w ≠ 0`, and let `Φ(𝔠, x)` be the action of `c^{(0)}_X` with the weight `w` at the
averages `e^{i𝔠}V` and the fields `x` (`Label.IsSmallOld.lumpedAction`).  Then with `S` the number
`Label.IsSmallOld.lumpedActionBoundOn`

* `Φ` is holomorphic for `‖𝔠‖_∞, ‖x‖_∞ < r_⋄`;
* `Φ(0, 0) = A(w, c^{(0)}_X[Z])`, the action at the centre, and `|Φ(𝔠, x) - Φ(0, 0)| ≤ S` there;
* if `δ'_j ≤ δ'_n ≤ ½ r_⋄` for `h ≤ j ≤ n`, then
  `|Φ_{≥2}(𝔠; x) - Φ_{≥2}(0; x)| ≤ 24 S (δ'_n/r_⋄)² ρ/r_⋄` for `‖𝔠‖_∞ ≤ ρ ≤ ¼ r_⋄` and all
  (complex) fields `x` with `‖B'‖_∞ ≤ δ'_n` and `g_j‖B_j‖_∞ ≤ δ'_j`. -/
theorem HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le_of_base_mem
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc CX a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ {ε rd : ℝ}, 0 < rd → rd ≤ ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' →
      (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' → Label.labelDataSize C P n δ ε ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {R : SignedPerm (Fin 4)} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) →
      Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig 0 F.toComplex →
      Z.coord = (fun _ _ ↦ 0) → hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), 0 ≤ w p ∧ w p ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → w p = 0) →
      ∀ {T : Finset (Site C.size)},
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), w p ≠ 0 → p.1 ∈ T) →
      ∀ Φ : ℓ.OuterCoordinates P.toOperationParams X hG × hX.OrderCoordinates hL hG → ℂ,
      Φ = hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex w →
      AnalyticOnNhd ℂ Φ (ball 0 rd ×ˢ ball 0 rd) ∧
      Φ 0 = plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (Z.field 0).toConfig ∧
      (∀ p ∈ ball 0 rd ×ˢ ball 0 rd,
        ‖Φ p - Φ 0‖ ≤ hX.lumpedActionBoundOn hL 𝔫 T Kd.B₆ C₂₄ Kc CX δ ε rd w₀) ∧
      ((∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j ≤ P.δ' n) → P.δ' n ≤ rd / 2 →
        ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ}, ‖𝔠‖ ≤ ρ → ρ ≤ rd / 4 →
        ∀ {x : hX.OrderCoordinates hL hG}, ‖x.1‖ ≤ P.δ' n → (∀ j, ‖x.2 j‖ ≤ P.δ' j) →
        ‖quadraticTail Φ 𝔠 x - quadraticTail Φ 0 x‖ ≤
          24 * hX.lumpedActionBoundOn hL 𝔫 T Kd.B₆ C₂₄ Kc CX δ ε rd w₀ * (P.δ' n / rd) ^ 2 * ρ /
            rd) := by
  obtain ⟨Kc₁, CX, a₁, δ, hKc₁, hCX, ha₁, hδ, haction⟩ :=
    hS.exists_norm_plaquetteActionOn_lumped_sub_le_of_isRegularCentre hK hMc hc hb hc₁₀' hc₁₄ hC₂₄
      hbox hQ
  obtain ⟨Kc₂, c₀, hKc₂, hc₀, hdata⟩ :=
    hS.exists_analyticOnNhd_lumpedAction hK hMc hc₁₄ hC₂₄ hbox
  have hB₆ := Kd.B₆_nonneg
  refine ⟨max Kc₁ Kc₂, CX, min a₁ (c₀ / 2), δ, hKc₁.trans (le_max_left _ _), hCX, by positivity, hδ,
    fun a ha haa ↦ ?_⟩
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨c₁, cX, c, hc₁, hc₁le, hc₁le', hcX, hc', haction⟩ := haction a ha haa₁
  obtain ⟨c₂, hc₂, hdata⟩ := hdata a ha (by linarith)
  have hC₂₄₀ : 0 < C₂₄ := by linarith
  refine ⟨c₁, min cX (c₂ / C₂₄), min c c₂, hc₁, hc₁le, hc₁le', by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε rd hrd hrdε h16 h5 hsize hsm R V F Z hF hZd hZc hZ w w₀ hw₀
    hw hwX T hT Φ hΦ
  obtain ⟨hsm₁, hsm₂⟩ := le_min_iff.1 hsm
  obtain ⟨hsize, hsize₂⟩ := le_min_iff.1 hsize
  have hε := hrd.trans_le hrdε
  have hM₇ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₂ := by
    rw [mul_assoc, ← le_div_iff₀' hC₂₄₀]
    exact (Label.le_of_labelDataSize_le hε.le hsize₂).1
  have hκ {K' : ℝ} (h1 : 1 ≤ K') (hK' : K' ≤ max Kc₁ Kc₂) :
      K' ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤
        max Kc₁ Kc₂ ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) := by gcongr
  have hana : AnalyticOnNhd ℂ Φ (ball 0 rd ×ˢ ball 0 rd) := by
    subst hΦ
    exact hdata hL h𝔫 h𝔱 hX hrd hrdε (h16.trans (by linarith)) (h5.trans (by linarith)) hM₇
      ((hκ hKc₂ (le_max_right _ _)).trans hsm₂) hF.plaqSmallOn hZd hZc hZ w
  -- the estimate on the polydisc of any radius `rc ≤ r_⋄`
  have hrc {rc : ℝ} (hrc₀ : 0 < rc) (hrc : rc ≤ rd) := haction C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    h16 h5 hsize R V F _ _ hF Z hZd hZc hZ rc hrc₀ (hrc.trans hrdε) (le_trans (by gcongr)
      ((hκ hKc₁ (le_max_left _ _)).trans hsm₁))
  -- with `rc → 0`, the value at the origin is the action at the centre
  have hzero : Φ 0 = plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (Z.field 0).toConfig := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun rc ↦
      180 * w₀ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
        (2 * ((C.L : ℝ) ^ 2 *
          (Kd.B₆ * (Kc₁ ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc))))) *
        (Real.sqrt N * ((C.L : ℝ) ^ 2 * (CX * Label.labelDataSize C P n δ ε)) +
          10 * (2 * ((C.L : ℝ) ^ 2 *
            (Kd.B₆ * (Kc₁ ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc))))))) ?_ ?_
    · refine (Continuous.tendsto' ?_ 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      fun_prop
    · filter_upwards [Ioc_mem_nhdsGT hrd] with rc hr
      subst hΦ
      exact hrc hr.1 hr.2 _ _ _ (Label.IsSmallOld.isNearRealFields_zero V
        (by rw [Prod.fst_zero, norm_zero]; exact hr.1.le)
        (by rw [Prod.snd_zero, norm_zero]; exact hr.1.le)) w w₀ hw₀ hw hwX T hT
  have hbd (p) (hp : p ∈ ball 0 rd ×ˢ ball 0 rd) :
      ‖Φ p - Φ 0‖ ≤ hX.lumpedActionBoundOn hL 𝔫 T Kd.B₆ C₂₄ (max Kc₁ Kc₂) CX δ ε rd w₀ := by
    rw [hzero]
    subst hΦ
    refine (hrc hrd le_rfl _ _ _
      (Label.IsSmallOld.isNearRealFields_zero V (mem_ball_zero_iff.1 hp.1).le
        (mem_ball_zero_iff.1 hp.2).le) w w₀ hw₀ hw hwX T hT).trans ?_
    have hSs := (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount_nonneg T
    have hs₀ := Label.labelDataSize_nonneg (C := C) (P := P) (n := n) (δ := δ) hε.le
    unfold Label.IsSmallOld.lumpedActionBoundOn
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  exact ⟨hana, hzero, hbd, fun hδ' hδr 𝔠 ρ h𝔠 hρ x hx₁ hx₂ ↦
    Label.IsSmallOld.norm_quadraticTail_sub_zero_le hrd hana hbd hδ' hδr h𝔠 hρ hx₁ hx₂⟩

/-- **The lumped action on the polydisc of the data** (Core, `prop:wilson-local-complex`, Step B,
(B2); `cor:label-data-orders`), with the count of all the sites of `X` and `ε = r_⋄`: the case `T =
X` of `HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le_of_base_mem`. There are `K_⋄, C_X
≥ 1`, `a₀ > 0` and `δ > 0`, and for every `a_⋆ ≤ a₀` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')`, `c_X >
0` and `c_⋄ > 0`, chosen before the lattice, the label and the fields, with the following property.
Let `r_⋄` satisfy `eq:box-general-smallness` with `c₁₀''` and `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, let
`V` and `F` have the bounds of `lem:label-data-real` with `ε = r_⋄`, of a size of at most `c_X`, and
let `Z` be the real centre with the averages `V` and vanishing fields, with regular data. Let `0 ≤ w
≤ w₀` be a weight on the plaquettes of `X` which vanishes at those with a corner outside `𝖷_⋆`
(`Label.oldFarSites`), and `Φ(𝔠, x)` the action of `c^{(0)}_X` with the weight `w` at the averages
`e^{i𝔠}V` and the fields `x` (`Label.IsSmallOld.lumpedAction`). Then with `S` the number
`Label.IsSmallOld.lumpedActionBound`

* `Φ` is holomorphic for `‖𝔠‖_∞, ‖x‖_∞ < r_⋄`;
* `Φ(0, 0) = A(w, c^{(0)}_X[Z])`, the action at the centre, and `|Φ(𝔠, x) - Φ(0, 0)| ≤ S` there;
* if `δ'_j ≤ δ'_n ≤ ½ r_⋄` for `h ≤ j ≤ n`, then
  `|Φ_{≥2}(𝔠; x) - Φ_{≥2}(0; x)| ≤ 24 S (δ'_n/r_⋄)² ρ/r_⋄` for `‖𝔠‖_∞ ≤ ρ ≤ ¼ r_⋄` and all
  (complex) fields `x` with `‖B'‖_∞ ≤ δ'_n` and `g_j‖B_j‖_∞ ≤ δ'_j`. -/
theorem HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc CX a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ {rd : ℝ}, 0 < rd → (C.M : ℝ) ^ 16 * rd ≤ 5 * c₁₀'' →
      (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c₁₀'' → Label.labelDataSize C P n δ rd ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {R : SignedPerm (Fin 4)} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRealFields hL 𝔫 rd V F 0 (fun _ _ ↦ 0) →
      Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V V.toConfig 0 F.toComplex →
      Z.coord = (fun _ _ ↦ 0) → hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), 0 ≤ w p ∧ w p ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → w p = 0) →
      ∀ Φ : ℓ.OuterCoordinates P.toOperationParams X hG × hX.OrderCoordinates hL hG → ℂ,
      Φ = hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex w →
      AnalyticOnNhd ℂ Φ (ball 0 rd ×ˢ ball 0 rd) ∧
      Φ 0 = plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (Z.field 0).toConfig ∧
      (∀ p ∈ ball 0 rd ×ˢ ball 0 rd,
        ‖Φ p - Φ 0‖ ≤ hX.lumpedActionBound hL 𝔫 Kd.B₆ C₂₄ Kc CX δ rd w₀) ∧
      ((∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j ≤ P.δ' n) → P.δ' n ≤ rd / 2 →
        ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ}, ‖𝔠‖ ≤ ρ → ρ ≤ rd / 4 →
        ∀ {x : hX.OrderCoordinates hL hG}, ‖x.1‖ ≤ P.δ' n → (∀ j, ‖x.2 j‖ ≤ P.δ' j) →
        ‖quadraticTail Φ 𝔠 x - quadraticTail Φ 0 x‖ ≤
          24 * hX.lumpedActionBound hL 𝔫 Kd.B₆ C₂₄ Kc CX δ rd w₀ * (P.δ' n / rd) ^ 2 * ρ /
            rd) := by
  obtain ⟨Kc, CX, a₀, δ, hKc, hCX, ha₀, hδ, H⟩ :=
    hS.exists_quadraticTail_action_sub_le_of_base_mem hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, CX, a₀, δ, hKc, hCX, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, c, hc₁, hc₁', hc₁'', hcX, hc₀, H⟩ := H a ha haa
  refine ⟨c₁, cX, c, hc₁, hc₁', hc₁'', hcX, hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa rd hrd h16 h5 hsize hsm R V F Z hF hZd hZc hZ w w₀ hw₀ hw hwX
  exact H hL h𝔫 h𝔱 hX hPa hrd le_rfl h16 h5 hsize hsm hF hZd hZc hZ hw₀ hw hwX
    fun p hp _ ↦ (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..)

end CoreLean.WilsonLoop
