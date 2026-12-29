module

public import CoreLean.WilsonLoop.Core.FreeMinimiserContinuity
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOnFinset
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityIntegral
public import CoreLean.WilsonLoop.GaugeGroup.LogChartBall

/-!
# The normalisation of the box in exponential coordinates

## Main definitions

* `Label.boxFreeField` fills in `1` on the gauge tree and retains the outer field.
* `Label.boxChartField` writes the free bonds as `e^{iB} V^r_Λ`.
* `Label.boxChartIntegral` is the integral after the substitution `B = g_n B̂`.
* `Label.BoxChartHyp` records existence of the background and the cut-off conditions
  for the change of variables.

## Main statements

* `Label.boxNormaliser_eq_lintegral_free` removes the Dirac factors on the gauge tree.
* `Label.boxNormaliser_eq_integral_chart` gives the integral of “The variable” in
  Core `prop:box-denominator`.
* `Label.boxNormaliser_eq_mul_boxChartIntegral` extracts the background action and the
  Gaussian constant. `Label.boxNormaliser_pos_iff_boxChartIntegral_pos` and
  `Label.boxRemainder_eq_neg_log_boxChartIntegral` reduce the remaining claims to `𝒥₀`.

## Implementation notes

Upstream's `RetainedUnit.lem_haar_density` treats the chart of a single bond. We use
`setLIntegral_pi_image_chartBall` for the right translates on all free bonds.
The weight includes the indicator of the domain of the minimiser. At a fixed outer field
`boxBackground_glue` makes the background constant, so only the Borel property of the
minimiser is needed. No measurability in the outer field enters here.

The scaling uses the same `exp_haarBondConstant` as `exp_stepConstant`. Here the index
set consists of the free bonds and there is no gauge normalisation factor.

## References

* Core, `def:box-weight`, `prop:box-denominator`, `lem:logarithm`, `lem:haar-density`,
  `eq:box-denominator`, `eq:step-constant`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {n : ℕ} {C : CubeSystem}
  (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)

/-- The field of `def:box-weight`(ii) with free values `v`, tree values `1` and exterior `V`. -/
def boxFreeField (V : GField G (C.cellNum n))
    (v : ↥(ℓ.boxFreeBonds P X R) → G.carrier) :
    GField G (C.cellNum n) :=
  GField.glue (ℓ.treatedBoxBonds P X) (fun b ↦ Function.extend Subtype.val v (fun _ ↦ 1) b.1) V

/-- The field `e^{iB} V^r_Λ` of `prop:box-denominator` on the free bonds, with tree values
`1` and exterior `V`. -/
def boxChartField (hG : G.LieInput) (V : GField G (C.cellNum n))
    (B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG) :
    GField G (C.cellNum n) :=
  ℓ.boxFreeField P X R V (LieSpace.expChartAt
    (GField.restrict _ (ℓ.boxBackgroundAt P X 𝔫 R s V)) B)

/-- The conditions for “The variable” in `prop:box-denominator`. The positive scales are
those of `def:admissible` and `def:soft-test`. The radius condition is coverage of the
logarithmic cut-off by the chart, as given by `GaugeGroup.IsChartRadius.coversLogBall`. -/
structure BoxChartHyp (V : GField G (C.cellNum n)) : Prop where
  /-- The background exists at the outer field. -/
  background : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V
  /-- The softness is positive. -/
  κs_pos : 0 < 𝔫.κs
  /-- The threshold is positive and finite. -/
  ε_pos : 0 < (𝔫.ε n).toReal
  /-- The support of the cut-offs lies within the logarithm and Haar chart radii. -/
  radius : CoversLogBall G.lieInput_of_compactSpace ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal))

/-- The Core's `𝒥` of “The integral” in `prop:box-denominator`, written before the expansion of
“The exponent”.
In `w^r_X` we substitute `B = g_n B̂`, extract the action at the background and
divide each Haar density by `σ₀`. The weight retains the indicator of the domain
of `U_{n,X}` from `eq:box-weight`. -/
def boxChartIntegral (hG : G.LieInput) (V : GField G (C.cellNum n)) : ℝ :=
  ∫ B, ℓ.boxWeight P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V (𝔫.g n • B)) *
    Real.exp (ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2) *
    ∏ b, (haarDensity hG (𝔫.g n • B b) / haarDensityZero hG)

variable {ℓ P X 𝔫 R s} {V : GField G (C.cellNum n)} {hG : G.LieInput}

omit [CompactSpace G.carrier] in
@[simp]
theorem boxFreeField_apply
    (v : ↥(ℓ.boxFreeBonds P X R) → G.carrier)
    (b : ↥(ℓ.boxFreeBonds P X R)) :
    ℓ.boxFreeField P X R V v b.1.1 b.1.2 = v b := by
  rw [boxFreeField, GField.glue_of_mem (mem_boxFreeBonds.mp b.2).1, Function.extend_val_apply b.2]

/-- The background at a field of `def:box-weight`(ii) is the one at its exterior
(Core, `def:box-background`(iii)). -/
@[simp]
theorem boxBackgroundAt_boxFreeField
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (v : ↥(ℓ.boxFreeBonds P X R) → G.carrier) :
    ℓ.boxBackgroundAt P X 𝔫 R s (ℓ.boxFreeField P X R V v) = ℓ.boxBackgroundAt P X 𝔫 R s V :=
  CubeTestParams.boxBackground_glue hV _

/-- At zero the field is the background, since the latter is `1` on `G_r`
(Core, `def:box-background`, `prop:box-denominator`). -/
theorem boxChartField_zero
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V) :
    ℓ.boxChartField P X 𝔫 R s hG V 0 = ℓ.boxBackgroundAt P X 𝔫 R s V := by
  rw [boxChartField, LieSpace.expChartAt_zero, boxFreeField]
  refine Eq.trans ?_ (GField.glue_restrict_of_mem_extensions
    (W := ℓ.boxBackgroundAt P X 𝔫 R s V) CubeTestParams.boxBackground_mem_extensions)
  congr 1
  funext b
  by_cases hb : b.1 ∈ ℓ.boxGaugeTreeAt P X R
  · have hn : b.1 ∉ ℓ.boxFreeBonds P X R :=
      fun h ↦ (mem_boxFreeBonds.mp h).2 hb
    rw [Function.extend_val_apply' hn, GField.restrict_apply]
    exact ((CubeTestParams.boxBackground_spec hV).2 b.1 hb).symm
  · rw [Function.extend_val_apply (mem_boxFreeBonds.mpr ⟨b.2, hb⟩)]
    rfl

/-- The logarithm in `eq:box-weight` is exactly the free coordinate wherever that
coordinate is in the ball of `lem:haar-density` (Core, `prop:box-denominator`). -/
theorem bondLog_boxChartField
    {B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG}
    {b : ↥(ℓ.boxFreeBonds P X R)} (hb : B b ∈ chartBall hG) :
    bondLog (ℓ.boxChartField P X 𝔫 R s hG V B) (ℓ.boxBackgroundAt P X 𝔫 R s V) b.1 =
      LieSpace.val (B b) := by
  rw [bondLog, boxChartField, boxFreeField_apply, LieSpace.expChartAt_apply,
    GField.restrict_apply, mul_inv_cancel_right, Average.logU, LieSpace.smul_logM_expChart hb]

/-- The Dirac factors of `def:box-weight`(ii) leave just product Haar measure on the
free bonds (Core, `prop:box-denominator`). -/
theorem boxNormaliser_eq_lintegral_free (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s V =
      ∫⁻ v, ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (ℓ.boxFreeField P X R V v))
        ∂Measure.pi fun _ ↦ haar G := by
  rw [boxNormaliser_eq_lintegral, boxHaar, Measure.lintegral_piDiracOn_sdiff]
  rfl

/-- The support of the weight at fixed exterior lies in the product of the translated
chart images (Core, `prop:box-denominator`, “The variable”). -/
theorem BoxChartHyp.mem_pi_image_chartBall (h : ℓ.BoxChartHyp P X 𝔫 R s V) (hG : G.LieInput)
    {v : ↥(ℓ.boxFreeBonds P X R) → G.carrier}
    (hv : ℓ.boxWeight P X 𝔫 R s (ℓ.boxFreeField P X R V v) ≠ 0) :
    v ∈ Set.univ.pi (fun b ↦ (fun Y ↦ LieSpace.expChart Y *
      GField.restrict _ (ℓ.boxBackgroundAt P X 𝔫 R s V) b) '' chartBall hG) := by
  obtain ⟨hd, hc⟩ := boxWeight_ne_zero_iff.mp hv
  intro b _
  have hb := (mem_boxFreeBonds.mp b.2).1
  have hdev := hd.bondDeviation_lt_one b.1 hb
  have hχ := CubeTestParams.boxWeightCutoff_ne_zero_iff.mp hc b.1 hb
  have hlt := lt_of_not_ge (mt (softChiReal_eq_zero h.κs_pos) hχ)
  have hB := (div_lt_iff₀ (mul_pos P.M₀_pos h.ε_pos)).mp hlt
  rw [← boxBackgroundAt_def, boxBackgroundAt_boxFreeField h.background] at hB hdev
  rw [norm_bondLog_eq_norm_logM, boxFreeField_apply] at hB
  rw [bondDeviation, boxFreeField_apply, ← ENNReal.coe_one, ENNReal.coe_lt_coe] at hdev
  obtain ⟨Y, hY, he⟩ := h.radius hdev hB
  exact ⟨Y, hY, by simp only [he, GField.restrict_apply, inv_mul_cancel_right]⟩

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)

include hS in
/-- At fixed exterior with a background, the weight is Borel on the free bonds
(Core, `def:box-weight`(ii), `thm:minimiser`). This does not require continuity up
to gauge or Borel dependence of the background on the exterior. -/
theorem measurable_boxWeight_boxFreeField
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V) :
    Measurable fun v ↦ ℓ.boxWeight P X 𝔫 R s (ℓ.boxFreeField P X R V v) := by
  have H := (hS.minimiserHyp_freeSeq ℓ.ord_le
    ((C.pi n ℓ.ord_le).isUnion_unionSites X)).toMinimiserUniquenessHyp
  exact (measurable_boxWeight_glue_left_of_hasBoxBackground hV
    (𝔫.cubeTest.isClosed_setOf_isFreeDefined 𝔫.𝔱 H).measurableSet
    (H.measurable_freeMinimiser 𝔫.𝔱)).comp (measurable_pi_iff.mpr fun b ↦
      (measurable_pi_apply b.1).comp (measurable_extend_val 1))

include hS in
/-- **The variable** in Core `prop:box-denominator`. The normaliser is the integral over
the Lie algebra on the free bonds, with the product Haar density (zero off the chart).
The weight still vanishes wherever the configuration is undefined. -/
theorem boxNormaliser_eq_integral_chart (h : ℓ.BoxChartHyp P X 𝔫 R s V) :
    ℓ.boxNormaliser P X 𝔫 R s V =
      ENNReal.ofReal (∫ B, ℓ.boxWeight P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B) *
        ∏ b, haarDensity hG (B b)) := by
  rw [← ENNReal.ofReal_toReal (boxNormaliser_ne_top V), boxNormaliser_eq_lintegral_free]
  exact congrArg ENNReal.ofReal (toReal_lintegral_pi_haar_eq_integral_chart hG
    (GField.restrict _ (ℓ.boxBackgroundAt P X 𝔫 R s V))
    (measurable_boxWeight_boxFreeField hS h.background) (fun _ ↦ (boxWeight_mem_Icc _).1)
    fun _ hv ↦ h.mem_pi_image_chartBall hG hv)

/-! ### The substitution `B = g B̂` -/

omit [NeZero N] in
/-- The integral of `prop:box-denominator` depends only on the exterior where the
background exists (the remark after the proposition). -/
theorem boxChartIntegral_glue
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxChartIntegral P X 𝔫 R s hG (GField.glue _ v V) = ℓ.boxChartIntegral P X 𝔫 R s hG V := by
  simp only [boxChartIntegral, boxChartField, boxFreeField, GField.glue_glue,
    CubeTestParams.boxBackground_glue hV]

/-- The unexpanded integral of `prop:box-denominator` is nonnegative. -/
theorem boxChartIntegral_nonneg (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxChartIntegral P X 𝔫 R s hG V :=
  integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (boxWeight_mem_Icc _).1 (Real.exp_pos _).le)
    (prod_nonneg fun _ _ ↦ div_nonneg (haarDensity_nonneg hG _) (haarDensityZero_pos hG).le)

include hS

/-- **The normaliser after rescaling**, Core `prop:box-denominator`, “The integral”.
This is `𝒩^r_X = exp(-A(ζ_X,U^r_0)/g_n² - boxGaussianLog) 𝒥₀`. -/
theorem boxNormaliser_eq_mul_boxChartIntegral (h : ℓ.BoxChartHyp P X 𝔫 R s V)
    (hg : 0 < 𝔫.g n) :
    ℓ.boxNormaliser P X 𝔫 R s V = ENNReal.ofReal
      (Real.exp (-ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2 -
        ℓ.boxGaussianLog P X 𝔫 R hG) * ℓ.boxChartIntegral P X 𝔫 R s hG V) := by
  rw [boxNormaliser_eq_integral_chart hS h, boxGaussianLog, sub_neg_eq_add, neg_div]
  have he := integral_mul_prod_haarDensity_eq hG hg
    (ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2)
    fun B ↦ ℓ.boxWeight P X 𝔫 R s (ℓ.boxChartField P X 𝔫 R s hG V B)
  rw [Fintype.card_coe] at he
  exact congrArg ENNReal.ofReal he

/-- The positivity assertion of Core `prop:box-denominator` is equivalent to positivity
of the rescaled integral. -/
theorem boxNormaliser_pos_iff_boxChartIntegral_pos (h : ℓ.BoxChartHyp P X 𝔫 R s V)
    (hg : 0 < 𝔫.g n) :
    0 < ℓ.boxNormaliser P X 𝔫 R s V ↔ 0 < ℓ.boxChartIntegral P X 𝔫 R s hG V := by
  rw [boxNormaliser_eq_mul_boxChartIntegral hS h hg, ENNReal.ofReal_pos,
    mul_pos_iff_of_pos_left (Real.exp_pos _)]

/-- **`I^r_X = -log 𝒥₀`**, Core `eq:box-denominator`.
Positivity excludes the zero at which the real logarithm would take its junk value. -/
theorem boxRemainder_eq_neg_log_boxChartIntegral (h : ℓ.BoxChartHyp P X 𝔫 R s V)
    (hg : 0 < 𝔫.g n) (hJ : 0 < ℓ.boxChartIntegral P X 𝔫 R s hG V) :
    ℓ.boxRemainder P X 𝔫 R s hG V = -Real.log (ℓ.boxChartIntegral P X 𝔫 R s hG V) := by
  rw [boxRemainder, boxNormaliser_eq_mul_boxChartIntegral hS h hg,
    ENNReal.toReal_ofReal (mul_pos (Real.exp_pos _) hJ).le,
    Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp]
  ring

end Label

end CoreLean.WilsonLoop
