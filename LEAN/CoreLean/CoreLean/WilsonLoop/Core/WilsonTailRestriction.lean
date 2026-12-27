module

public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.SupportRestrictAverages
public import CoreLean.WilsonLoop.Core.TwoMinimisersNear

/-!
# Restricting the two configurations of a Wilson bracket — `lem:wilson-tail`

## Main definitions and statements

* `DomainSeq.IsLayerReference` describes the datum or its straight continuation at a bond.
* `MinimiserConstants.exists_abs_action_sub_le_of_restrict` is "The restriction" in the proof of
  `lem:wilson-tail`. It applies to two axial minimisers on different supports and sequences.

## Implementation notes

We use only the inclusions of the domains and supports of the finer localised sequence.
The five applications choose the cubes of its support and prove the distance estimate separately.
The input comparison is on the data. The distance need only hold for bonds where the actual
averages differ, which can be fewer than the bonds at which straight continuation is used.

## References

Core, `lem:wilson-tail`, `lem:component-configurations`, `cor:axial-straight`, `prop:comparison`(i),
`lem:two-minimisers`, `lem:two-minimisers-near`, `eq:a-star`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator
open _root_.CoreLean.GaugeGroup

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The field used at a bond of a finer sequence** (Core, `lem:wilson-tail`, "The restriction").
At a bond of the original layer one can read the data directly. Within a coarser layer one can
read their straight continuation. The alternatives are independent for the two configurations. -/
inductive DomainSeq.IsLayerReference (hr : G.IsLogRadius r) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} (D : DomainSeq S e he R) (V : Data G S) {i : ℕ} (hi : i ≤ S.k)
    (c : Fin 4 × Site (S.cellNum i)) : GField G (S.cellNum i) → Prop
  | datum (hc : c ∈ D.layerBonds i hi) : IsLayerReference hr D V hi c (V i)
  | straight {j : ℕ} (hj : j ≤ S.k) (hij : i ≤ j)
      (hc : c ∈ S.bondsWithin i hi (D.Ω j \ D.Ω (j + 1))) :
      IsLayerReference hr D V hi c (Data.averages hr (straightExt S j hj (V j)) i)

variable [NeZero N]

/-- **The average is within `C_s α` of the reference** (Core, `cor:axial-straight` as used in
`lem:wilson-tail`). Any continuation of the field gives the same average if the two blocks
of the bond are in the support. -/
theorem exists_bondDeviation_le_of_isLayerReference (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      {D : DomainSeq S e he R} {W : Finset (Site S.size)}, D.Ω 1 ⊆ W →
      ∀ {V : Data G S} {U : GField G S.size} {α : ℝ} {t : RetainedGauge.TransportRule},
      0 ≤ α → α ≤ cs → restrict W U ∈ constraintSet hr D W hG α V →
      D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V (restrict W U) →
      ∀ {i : ℕ} {hi : i ≤ S.k} {c : Fin 4 × Site (S.cellNum i)} {A : GField G (S.cellNum i)},
      S.bondCells hi c ⊆ W → D.IsLayerReference hr V hi c A →
        bondDeviation (Data.averages hr U i) A c ≤ ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro S e he R D W hW V U α t hα hαc hU hax i hi c A hc hA
  have h₁ := hc (S.centre_mem_bondCells_left hi c)
  have h₂ := hc (S.centre_mem_bondCells_right hi c)
  rw [bondDeviation_congr (Data.averages_apply_congr_of_restrict_eq
    (restrict_extend V.background (restrict W U)).symm hi hc) rfl,
    Data.averages_apply_of_le hr _ hi]
  cases hA with
  | datum hd =>
    rw [bondDeviation_congr (hU.2 i hi c hd h₁ h₂) rfl, bondDeviation_self]
    exact zero_le
  | straight hj hij hd =>
    rw [Data.averages_apply_of_le hr _ hi]
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hd
    exact H t D hW hα hαc _ hU hax hj (fun _ _ _ _ ↦ rfl) hij c
      (mem_inter.2 ⟨h₁, hx⟩) (mem_inter.2 ⟨h₂, hy⟩)

namespace MinimiserConstants

variable {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The logarithm on precisely the bonds of disagreement** (Core, `lem:logarithm`(ii),
`lem:wilson-tail`). A deviation at most `δ` on the layers in `Z` gives the setting of
`lem:two-minimisers`(ii) with `b₁ = 0`, `b₂ = 2δ`. Bonds outside the support cost no distance. -/
theorem exists_isTwoMinimisersSetting_of_deviationOnLayersLe
    {eMc : ℕ} {Kd : BackgroundFieldNumbers} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (Z : D.Support K.eM₁ heM₁ K.R₂) (hD : K.Fits D) (heMc : eMc ≤ e) (hR : 27 ≤ R)
    {V₁ V₂ : Data G S} {U₁ U₂ : SupportField G Z.sites}
    (h₁ : IsCritical hr D Z.sites hG K.a₀v V₁ U₁) (h₂ : IsCritical hr D Z.sites hG K.a₀v V₂ U₂)
    (hV₁ : IsRegularData hr D Z.sites V₁ (K.εStar Kd eMc))
    {δ : ℝ} (hδ : 0 ≤ δ) (hrδ : δ ≤ r) (hV : V₂.DeviationOnLayersLe D Z.sites V₁ δ) :
    ∃ B S₂, K.IsTwoMinimisersSetting hr hG eMc Kd Z V₁ V₂ U₁ U₂ B S₂ 0 (2 * δ) ∧
      ∀ i (hi : i ≤ S.k), ∀ c ∈ S₂ i, c ∈ S.bondsWithin i hi Z.sites ∧
        V₂ i c.1 c.2 ≠ V₁ i c.1 c.2 := by
  obtain ⟨B, hEq, hB, hdev, hoff⟩ := hV.exists_eqOnLayers_expMul_bondDeviation hr hG hδ hrδ
  let S₂ : (i : ℕ) → Set (Fin 4 × Site (S.cellNum i)) := fun i ↦
    {c | ∃ hi : i ≤ S.k, c ∈ S.bondsWithin i hi Z.sites ∧ V₂ i c.1 c.2 ≠ V₁ i c.1 c.2}
  refine ⟨B, S₂, ?_, fun _ _ _ ⟨_, h⟩ ↦ h⟩
  refine {
    fits := hD
    eMc_le := heMc
    twentySeven_le := hR
    isCritical_left := h₁
    isCritical_right := h₂
    isRegularData := hV₁
    b₁_nonneg := le_rfl
    b₂_nonneg := by positivity
    eqOnLayers := hEq
    norm_le_of_notMem := ?_
    norm_le_of_mem := fun i _ c _ _ ↦ (hB i c).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hδ) }
  intro i hi c _ hc
  by_cases h : c ∈ S.bondsWithin i hi Z.sites
  · have heq : V₂ i c.1 c.2 = V₁ i c.1 c.2 := by_contra fun hne ↦ hc ⟨hi, h, hne⟩
    simpa only [bondDeviation_congr heq rfl, bondDeviation_self, ENNReal.toReal_zero, mul_zero]
      using hdev i c
  · rw [hoff i hi c (mt Scales.mem_bondsWithin.2 h), map_zero, norm_zero]

/-- **The restriction for all five brackets** (Core, proof of `lem:wilson-tail`). There are
constants of `cor:axial-straight` depending only on the group and its log radius. Take `C_s`
at least that large and `2 B₃ a_⋆ ≤ c_s`. Let two configurations be minimal in axial gauge on
their respective supports for data regular with `2 a_⋆`. On a common finer sequence supported
on `Z`, compare the layer data, straight continued as necessary, to within `b` at each bond.
Then `lem:two-minimisers-near` holds on `Π` with `b₂ = 2 (4 C_s B₃ a_⋆ + b)` and distance `d`
to the ends of the bonds in `Z` where the averages differ.

The numerical bounds are the entries of `eq:a-star` and `eq:operation-class` used here.
The common sequence can be any refinement with the stated inclusions, in particular the
localisation to the cubes within three quarters of the shell width of `Π`. -/
theorem exists_abs_action_sub_le_of_restrict (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {L : ℕ} {K : MinimiserConstants G r L}
      {eMc : ℕ} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG eMc Kd Q → Cs ≤ Q.Cs →
      ∀ {aStar b : ℝ}, 0 ≤ aStar → 2 * aStar ≤ K.a₁v → 2 * K.B₃ * aStar ≤ cs →
      K.IsOperationClass Kd eMc (2 * K.B₃ * aStar) → 0 ≤ b →
      b + 4 * Q.Cs * K.B₃ * aStar ≤ 4 * Q.Cs * K.B₃ * Q.aCirc →
      4 * Q.Cs * K.B₃ * aStar + b ≤ r →
      ∀ {S : Scales} {e e₁ e₂ : ℕ} {he : e ≤ S.mT} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT}
      {R R₁ R₂ : ℕ} [NeZero R] [NeZero R₁] [NeZero R₂] {D : DomainSeq S e he R}
      {D₁ : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂} {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (Z : D.Support K.eM₁ heM₁ K.R₂) (W₁ : D₁.Support K.eM₁ heM₁ K.R₂)
      (W₂ : D₂.Support K.eM₁ heM₁ K.R₂), K.Fits D → eMc ≤ e → 27 ≤ R →
      K.Fits D₁ → K.Fits D₂ → (∀ i, D.Ω i ⊆ D₁.Ω i) → (∀ i, D.Ω i ⊆ D₂.Ω i) →
      Z.sites ⊆ W₁.sites → Z.sites ⊆ W₂.sites →
      ∀ {V₁ V₂ : Data G S} {U₁ U₂ : GField G S.size} {t₁ t₂ : RetainedGauge.TransportRule},
      IsRegularData hr D₁ W₁.sites V₁ (2 * aStar) → IsRegularData hr D₂ W₂.sites V₂ (2 * aStar) →
      IsMinimal hr D₁ W₁.sites hG K.a₀v V₁ (restrict W₁.sites U₁) →
      IsMinimal hr D₂ W₂.sites hG K.a₀v V₂ (restrict W₂.sites U₂) →
      D₁.IsAxialGaugeOn W₁.sites (TransportRule.ofRetained S hr hG t₁) hr V₁
        (restrict W₁.sites U₁) →
      D₂.IsAxialGaugeOn W₂.sites (TransportRule.ofRetained S hr hG t₂) hr V₂
        (restrict W₂.sites U₂) →
      (∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∈ S.bondsWithin i hi Z.sites →
        ∃ A₁ A₂, D₁.IsLayerReference hr V₁ hi c A₁ ∧ D₂.IsLayerReference hr V₂ hi c A₂ ∧
          bondDeviation A₂ A₁ c ≤ ENNReal.ofReal b) →
      ∀ {Pl : Finset (Site S.size × Fin 4 × Fin 4)}, Pl ⊆ plaquettesIn Z.sites →
      ∀ {w : Site S.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, (∀ p ∈ Pl, 0 ≤ w p) →
      (∀ p ∈ Pl, w p ≤ w₀) → ∀ {j : Site S.size → ℕ},
      (∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, j p.1 ≤ D.toDomSeq.sc z) → ∀ {d : ℝ},
      (∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi,
        c ∈ S.bondsWithin i hi Z.sites →
        Data.averages hr U₂ i c.1 c.2 ≠ Data.averages hr U₁ i c.1 c.2 → ∀ y ∈ bondEnds c,
          d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y)) →
      |(plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) U₁.toConfig).re -
          (plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) U₂.toConfig).re| ≤
        6 * (10 * Q.Cc) * (2 * K.B₃ * aStar + 10 * Q.Cc * (2 * (4 * Q.Cs * K.B₃ * aStar + b))) *
          w₀ * (∑ x ∈ Pl.image Prod.fst, (S.spacing 0 / S.spacing (j x)) ^ 4) *
            (2 * (4 * Q.Cs * K.B₃ * aStar + b)) * Real.exp (-(Q.δ₂ / 2 * d)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_le_of_isLayerReference hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro L K eMc Kd Q hK hcomp hCsQ aStar b ha ha₁ hac hα hb hroom hrb S e e₁ e₂ he he₁ he₂
    R R₁ R₂ _ _ _ D D₁ D₂ heM₁ Z W₁ W₂ hD heMc hR hD₁ hD₂ hΩ₁ hΩ₂ hZ₁ hZ₂ V₁ V₂ U₁ U₂
    t₁ t₂ hV₁ hV₂ hU₁ hU₂ hax₁ hax₂ href Pl hPl w w₀ hw hw₀ j hj d hd
  have hcol := Z.hasCollar hD.two_le_R₂_mul
  have hblocks := Z.containsLayerBlocks hD.two_mul_L_le hD.two_le_R₂_mul
  -- Restrict criticality and the sharper regularity class separately.
  have key {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}
      (W : D'.Support K.eM₁ heM₁ K.R₂) (hD' : K.Fits D') (hΩ : ∀ i, D.Ω i ⊆ D'.Ω i)
      (hZ : Z.sites ⊆ W.sites) {V : Data G S} {U : GField G S.size}
      (hV : IsRegularData hr D' W.sites V (2 * aStar))
      (hU : IsMinimal hr D' W.sites hG K.a₀v V (restrict W.sites U)) :
      restrict W.sites U ∈ constraintSet hr D' W.sites hG (2 * K.B₃ * aStar) V ∧
      IsCritical hr D Z.sites hG K.a₀v (Data.averages hr U) (restrict Z.sites U) ∧
      restrict Z.sites U ∈ regularFields D Z.sites hG (2 * K.B₃ * aStar) := by
    have hM := hK.minimalOrbit hD' W
    have hreg := hM.mem_regularFields_of_isMinimal (by positivity) ha₁ hV hU
    rw [show K.B₃ * (2 * aStar) = 2 * K.B₃ * aStar by ring] at hreg
    have hcrit := hM.isCritical_of_isMinimal (by positivity) ha₁ hV hU
    exact ⟨⟨hreg, hU.1.2⟩,
      hcrit.restrict_averages_of_Ω_subset hΩ hD'.two_mul_L_le hD.two_mul_L_le
        (W.hasCollar hD'.two_le_R₂_mul) hcol hZ,
      regularFields_subset_of_Ω_subset hΩ (restrict_mem_regularFields_of_subset hZ hreg)⟩
  obtain ⟨hm₁, hc₁, hu₁⟩ := key W₁ hD₁ hΩ₁ hZ₁ hV₁ hU₁
  obtain ⟨hm₂, hc₂, hu₂⟩ := key W₂ hD₂ hΩ₂ hZ₂ hV₂ hU₂
  have hreg : IsRegularData hr D Z.sites (Data.averages hr U₁) (K.εStar Kd eMc) := by
    obtain rfl := hD.L_eq
    exact (hc₁.isRegularData_of_mem_regularFields hD.two_mul_L_le hcol hα.nonneg
      hα.le_regAvgSmallConst hu₁).mono hα.le_εStar
  -- Compare through the two layer references, paying for at most two straight continuations.
  have hdev : (Data.averages hr U₂).DeviationOnLayersLe D Z.sites (Data.averages hr U₁)
      (4 * Q.Cs * K.B₃ * aStar + b) := by
    intro i hi c hc hx hy
    obtain ⟨A₁, A₂, h₁, h₂, hA⟩ := href i hi c hc (Scales.mem_bondsWithin.2 ⟨hx, hy⟩)
    have hZ := hblocks i hi c hc hx hy
    have hleft := H W₁.Ω_one_subset hα.nonneg hac hm₁ hax₁ (hZ.trans hZ₁) h₁
    have hright := H W₂.Ω_one_subset hα.nonneg hac hm₂ hax₂ (hZ.trans hZ₂) h₂
    refine (bondDeviation_le_add_add _ _ A₂ A₁ c).trans
      ((add_le_add (add_le_add hright hA) hleft).trans ?_)
    have hpos := mul_nonneg (show 0 ≤ Cs by linarith) hα.nonneg
    rw [← ENNReal.ofReal_add hpos hb, ← ENNReal.ofReal_add (add_nonneg hpos hb) hpos]
    apply ENNReal.ofReal_le_ofReal
    linear_combination 2 * mul_le_mul_of_nonneg_right hCsQ hα.nonneg
  have hδ : 0 ≤ 4 * Q.Cs * K.B₃ * aStar + b := by
    have := Q.Cs_nonneg
    have := K.B₃_nonneg
    positivity
  obtain ⟨B, S₂, hset, hS₂⟩ := exists_isTwoMinimisersSetting_of_deviationOnLayersLe
    Z hD heMc hR hc₁ hc₂ hreg hδ hrb hdev
  have h := hcomp.abs_action_sub_le hset (by linarith) hα hu₁ hu₂ hPl hw hw₀ hj
    (d := d) (fun p hp z hz i hi c hc hS ↦
      hd p hp z hz i hi c hc (hS₂ i hi c hS).1 (hS₂ i hi c hS).2) U₁ U₂
  simpa only [extend_restrict] using h

end MinimiserConstants

end CoreLean.WilsonLoop
