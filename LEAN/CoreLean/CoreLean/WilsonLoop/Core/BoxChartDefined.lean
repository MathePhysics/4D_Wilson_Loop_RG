module

public import CoreLean.WilsonLoop.Core.BoxChartCritical
public import CoreLean.WilsonLoop.Core.ExpFieldPlaquette
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Proof.SoftTestFunctionProd

/-!
# Definedness of the box weight on the real exponential chart

## Main statements

* `AdmissibleConstants.exists_box_plaquette_bound` gives the uniform coupling bound.
* `Label.DenominatorHyp.freeDataProperty_of_isBoxSmall` applies `prop:free-data` to
  the extension in `prop:box-background`(i).
* `Label.boxChartField_mem_smallExtensions` controls the plaquettes after a real move.
* `Label.isBoxWeightDefined_boxChartField` gives both the logarithms and the free
  minimiser in the chart wherever the product of the soft cut-offs is nonzero.
* `Label.boxChartIntegral_eq_integral` removes the indicator of definedness.

## Implementation notes

The cut-off uses the operator norm of each matrix, whereas the plaquette test uses
the normalised Hilbert–Schmidt norm. The background is fixed by the outer field.
Off the free bonds the chart does not change it. Outside the chart the Haar factor
is zero, so no logarithm identity there is needed, and the only condition on the radius
of the cut-off is the one for the plaquettes: the logarithms converge on all of `chartBall`.

## References

* Core `def:box-weight`, `eq:box-weight`, `prop:free-data`, `prop:box-background`(i),
  `prop:box-denominator` (“The variable” and “The exponent”).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {n : ℕ} {C : CubeSystem} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)}
  {s : ℝ} {V : GField G (C.cellNum n)} {B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG}
  (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)

/-- The real field of `prop:box-denominator` has the prescribed exterior of
`prop:free-data`, independently of the choice of coordinates. -/
theorem boxChartField_mem_extensions :
    ℓ.boxChartField P X 𝔫 R s hG V B ∈ GField.extensions (ℓ.treatedBoxBonds P X) V := by
  unfold boxChartField boxFreeField
  exact GField.glue_mem_extensions _ _ _

include hV

/-- Outside the free bonds, including on the gauge tree, the field of
`prop:box-denominator` is unchanged from its value at zero. -/
theorem boxChartField_apply_of_notMem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ ℓ.boxFreeBonds P X R) :
    ℓ.boxChartField P X 𝔫 R s hG V B b.1 b.2 = ℓ.boxBackgroundAt P X 𝔫 R s V b.1 b.2 := by
  rw [boxChartField_eq_expField hV, expField_apply, Function.extend_val_apply' hb, Pi.zero_apply,
    LieSpace.expChart_zero, one_mul]

/-- The four real bond moves cost at most `4t` on each plaquette. Thus the chart
stays in the small extensions of `prop:free-data` if the plaquette bound of
`prop:box-background`(i) leaves this much room. -/
theorem boxChartField_mem_smallExtensions [NeZero N] {εp t : ℝ}
    (hp : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) εp
      (ℓ.boxBackgroundAt P X 𝔫 R s V)) (ht : 0 ≤ t) (hst : εp + 4 * t ≤ s)
    (hB : ∀ b, ‖LieSpace.val (B b)‖ ≤ t) :
    ℓ.boxChartField P X 𝔫 R s hG V B ∈ C.smallExtensions n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s V := by
  refine ⟨boxChartField_mem_extensions, fun p hpm ↦ ?_⟩
  have hd := hs_plaq_expField_sub_le (V := ℓ.boxBackgroundAt P X 𝔫 R s V)
    (A := Function.extend Subtype.val B 0) p.2.1 p.2.2 p.1 fun b _ ↦ by
      by_cases hb : b ∈ ℓ.boxFreeBonds P X R
      · rw [Function.extend_val_apply hb]
        exact hB _
      · simpa [Function.extend_val_apply' hb] using ht
  rw [← boxChartField_eq_expField hV] at hd
  have hp' := hp p hpm
  refine le_trans ?_ ((add_le_add hp' hd).trans hst)
  refine le_of_eq_of_le (congrArg CoreLean.hs ?_) (hs_add_le _ _)
  abel

/-- On the chart the logarithmic cut-off of `eq:box-weight` reduces to the
product in the free coordinates of `prop:box-denominator`. -/
theorem boxWeightCutoff_boxChartField (hκ : 0 < 𝔫.κs) (hB : ∀ b, B b ∈ chartBall hG) :
    ℓ.boxWeightCutoff P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B) =
      ∏ b, softChiReal 𝔫.κs (‖LieSpace.val (B b)‖ / (P.M₀ * (𝔫.ε n).toReal)) := by
  unfold boxWeightCutoff CubeTestParams.boxWeightCutoff
  rw [CubeTestParams.boxBackground_eq_of_mem_extensions hV boxChartField_mem_extensions]
  have hsub : ℓ.boxFreeBonds P X R ⊆ ℓ.treatedBoxBonds P X :=
    fun _ hb ↦ (mem_boxFreeBonds.mp hb).1
  rw [← prod_subset hsub, ← prod_coe_sort]
  · exact prod_congr rfl fun b _ ↦ by rw [bondLog_boxChartField (hB b)]
  · intro b _ hb
    rw [bondLog, boxChartField_apply_of_notMem hV hb]
    simp [boxBackgroundAt, softChiReal_eq_one hκ zero_le_one]

variable [NeZero N] {Ve : GField G (C.cellNum n)} {ε B₈ : ℝ}
  (H : 𝔫.cubeTest.FreeDataProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) V Ve ε s B₈)
  (hκ : 0 < 𝔫.κs) (hε : 0 < (𝔫.ε n).toReal)
  (hsmall : B₈ * (C.M : ℝ) ^ 6 * ε + 4 * ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal)) ≤ s)

include H hκ hε hsmall

/-- On the support of the real cut-off of `prop:box-denominator` in the chart, all
logarithms converge and `U_{n,X}` is defined. In `prop:box-background`(i) take `ε = 5 ε_n`
and `s = c₉ M⁻¹⁰` in the conclusion `H` of `prop:free-data`. -/
theorem isBoxWeightDefined_boxChartField (hB : ∀ b, B b ∈ chartBall hG)
    (hχ : ∏ b, softChiReal 𝔫.κs (‖LieSpace.val (B b)‖ / (P.M₀ * (𝔫.ε n).toReal)) ≠ 0) :
    ℓ.IsBoxWeightDefined P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B) := by
  have hc := mul_pos P.M₀_pos hε
  have hBχ := norm_lt_of_prod_softChiReal_ne_zero (B := fun b ↦ LieSpace.val (B b)) hκ hc hχ
  refine ⟨(CubeTestParams.hasBoxBackground_iff_of_mem_extensions boxChartField_mem_extensions).2 hV,
    ?_, ?_⟩
  · intro b _
    rw [CubeTestParams.boxBackground_eq_of_mem_extensions hV boxChartField_mem_extensions,
      ← boxBackgroundAt_def, boxChartField_eq_expField hV]
    refine (bondDeviation_expField_le _ _ b).trans_lt (ENNReal.ofReal_lt_one.2 ?_)
    by_cases hb : b ∈ ℓ.boxFreeBonds P X R
    · rw [Function.extend_val_apply hb]
      exact (hB ⟨b, hb⟩).trans (Real.log_two_lt_d9.trans_le (by norm_num))
    · simp [Function.extend_val_apply' hb]
  · have hp := H.plaqSmallOn _ (CubeTestParams.boxBackground_spec hV).1
    exact H.isFreeDefined _ (boxChartField_mem_smallExtensions hV hp
      (mul_nonneg (by positivity) hc.le) hsmall fun b ↦ (hBχ b).le)

/-- In the Haar chart, the cut-off including the indicator of definedness in
`def:box-weight` equals the product in the exponential coordinates. -/
theorem boxWeightCutoffOn_boxChartField (hB : ∀ b, B b ∈ chartBall hG) :
    ℓ.boxWeightCutoffOn P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B) =
      ∏ b, softChiReal 𝔫.κs (‖LieSpace.val (B b)‖ / (P.M₀ * (𝔫.ε n).toReal)) := by
  by_cases hd : ℓ.IsBoxWeightDefined P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B)
  · rw [boxWeightCutoffOn_of_isBoxWeightDefined hd, boxWeightCutoff_boxChartField hV hκ hB]
  rw [boxWeightCutoffOn_of_not_isBoxWeightDefined hd]
  exact (not_ne_iff.mp (mt (isBoxWeightDefined_boxChartField hV H hκ hε hsmall hB) hd)).symm

/-- **The indicator-free integral of `prop:box-denominator`.** After `B = g_n B̂`
the exponent is the negative action increment divided by `g_n²`. The support of
the product of cut-offs is contained in the domain of the minimiser. -/
theorem boxChartIntegral_eq_integral :
    ℓ.boxChartIntegral P X 𝔫 R s hG V =
      ∫ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG,
        (∏ b, softChiReal 𝔫.κs (‖LieSpace.val (𝔫.g n • B b)‖ / (P.M₀ * (𝔫.ε n).toReal))) *
        Real.exp (-(ℓ.boxWeightAction X 𝔫 (ℓ.boxChartField P X 𝔫 R s hG V (𝔫.g n • B)) -
          ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V)) / 𝔫.g n ^ 2) *
        ∏ b, (haarDensity hG (𝔫.g n • B b) / haarDensityZero hG) := by
  unfold boxChartIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun B ↦ ?_)
  dsimp only
  by_cases hB : ∀ b, (𝔫.g n • B) b ∈ chartBall hG
  · rw [boxWeight, boxWeightCutoffOn_boxChartField hV H hκ hε hsmall hB,
      mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, neg_sub, sub_div,
      sub_eq_neg_add, neg_div]
    simp only [Pi.smul_apply]
  · push Not at hB
    obtain ⟨b, hb⟩ := hB
    rw [Pi.smul_apply] at hb
    have hz : ∏ b, (haarDensity hG (𝔫.g n • B b) / haarDensityZero hG) = 0 :=
      prod_eq_zero (mem_univ b) (by rw [haarDensity_eq_zero_of_notMem hG hb, zero_div])
    rw [hz, mul_zero, mul_zero]

end CoreLean.WilsonLoop.Label

namespace CoreLean.WilsonLoop.Label.DenominatorHyp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {a : AdmissibleConstants} {γ₀ : ℝ} {S : ParameterSystem} {ĝ : ℕ → ℝ}
  {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ} {ℓ : Label S.toCubeSystem n}
  {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx} {V Ve : GField G (S.cellNum n)}

/-- Apply `prop:free-data` at the extension of `prop:box-background`(i). Taking
`c₁₀ = c₉ / (5 B₈)` in `eq:box-smallness` supplies both inequalities of
`eq:free-data-smallness` with `ε = 5 ε_n`. -/
theorem freeDataProperty_of_isBoxSmall {c₉ B₈ : ℝ}
    (h : ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hsmall : S.IsBoxSmall (c₉ / (5 * B₈)) n)
    (he : Ve ∈ GField.extensions (ℓ.treatedBoxBonds P X) V)
    (hp : S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (5 * S.ε n) Ve) :
    𝔫.cubeTest.FreeDataProperty 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) V Ve (5 * S.ε n) (c₉ * (S.M : ℝ)⁻¹ ^ 10) B₈ := by
  have hS := h.minimiserSetting
  have hB := zero_lt_one.trans_le hc.one_le
  rw [hS.cubeTest_eq]
  refine hc.property _ hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ _ _ _ h.isSmallOld.one_le
    _ _ h.isSmallOld.isFreeDataRegion _ _ _ he hp ?_ ?_
  · linarith only [(le_div_iff₀ (by positivity : 0 < 5 * B₈)).mp hsmall.pow_sixteen_mul_ε_le]
  · have hle : c₉ / (5 * B₈) ≤ c₉ / 5 :=
      div_le_div_of_nonneg_left hc.pos.le (by norm_num) (by linarith [hc.one_le])
    linarith only [hsmall.pow_five_mul_R_mul_ε_le.trans hle]

end CoreLean.WilsonLoop.Label.DenominatorHyp

namespace CoreLean.WilsonLoop.AdmissibleConstants

/-- For fixed `M` and `M₀` the plaquette bound after the four moves on the cut-off
is arbitrarily small, simultaneously at every order (Core, `prop:box-denominator`).
Use `s = c₉ M⁻¹⁰` for the small extensions of `prop:free-data`. -/
theorem exists_box_plaquette_bound (a : AdmissibleConstants) (M : ℕ) {B₈ M₀ s : ℝ}
    (hB : 0 ≤ B₈) (hM₀ : 0 < M₀) (hs : 0 < s) :
    ∃ γ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      S.M = M → S.κs ≤ 1 / 4 → ĝ S.k ≤ γ → ∀ n ≤ S.k,
        B₈ * (S.M : ℝ) ^ 6 * (5 * S.ε n) + 4 * ((1 + S.κs) * (M₀ * S.ε n)) ≤ s := by
  obtain ⟨γ, hγ, h⟩ := a.exists_box_chart_radius
    (M₀ := 5 * B₈ * (M : ℝ) ^ 6 + 4 * M₀) (by positivity) hs
  refine ⟨γ, hγ, fun S ĝ ha hM hκ hg n hn ↦ ?_⟩
  rw [hM]
  refine le_trans ?_ (h ha hκ hg n hn)
  have hk := S.κs_pos
  have he := S.ε_pos n hn
  linarith only [show 0 ≤ S.κs * (B₈ * (M : ℝ) ^ 6 * S.ε n) by positivity]

end CoreLean.WilsonLoop.AdmissibleConstants
