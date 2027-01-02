module

public import CoreLean.WilsonLoop.Core.StepDataMeasurability
public import CoreLean.WilsonLoop.Core.StepTermLintegral
public import CoreLean.WilsonLoop.GaugeGroup.LogChartContinuity

/-!
# The weight of a region of a step at a field `V_n` — Core `thm:step-identity`, `lem:step-term`

The step of the Core sums over the sets `(Ω_{n+1}, 𝖱, Λ_{n+1})` and changes the variables of the
block field from `V_n` to `V^{out}_n`, `W = M(V_n)` and the fluctuation `A`. This file reads one
summand backwards, as a function of `V_n`. A field `V_n` has the coordinates `V^{out}_n = V_n` on
the bonds with no end in `Ω_{n+1}`, `W = M(V_n)` on `𝖼(Ω_{n+1})` and
`A = (1/g_n) (1/i) log(V_n V^{(n)⁻¹}_W)` on `𝖻^*(Ω_{n+1})`. Its weight is `stepRegionWeight` times
the share `𝟏_Λ χ^{(n)} χ^{(n)c} χ'_n(S) / χ'_n(Ω)` of `(𝖱, Λ_{n+1})` at `A`, on the image of the
coordinates of `thm:fluctuation-coordinates`, and `0` elsewhere.

## Main definitions

* `HistoryTests.StepIdentitySetting.stepFluctAt`: the fluctuation `A` of a field `V_n`.
* `HistoryTests.StepIdentitySetting.stepImage`: the image of the coordinates of the step.
* `HistoryTests.StepIdentitySetting.stepPreimageWeight`: the weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})`.

## Main statements

* `HistoryTests.StepIdentitySetting.coordinates_stepField`: the coordinates of `eq:step-field`.
* `HistoryTests.StepIdentitySetting.sum_stepPreimageWeight_le`: the weights of `𝖱` and `Λ_{n+1}` sum
  to at most the weight of the region.
* `HistoryTests.StepIdentitySetting.measurable_stepPreimageWeight_withData`: the weight is Borel in
  the field `V_n`, the data and the fixed field of the setting.
* `HistoryTests.StepIdentitySetting.integral_stepBonds_eq_of_stepImage`: the change of variables for
  a function which vanishes off the image.
* `HistoryTests.StepIdentitySetting.integral_stepTermIntegrand_eq_integral_stepPreimageWeight`: one
  region of the step at a fibre, tested against a function of `V^{out}_n` and `W`.

## Implementation notes

* The image of the coordinates is part of the weight, so that the change of variables is used on
  the image only, and neither the gauge invariance of `Φ` nor the regularity of the data is asked.
  In particular the weights of the regions do not sum to one at each field: the gauge fixing weight
  is one only after integration over the gauge orbits.
* `logChart` is a Borel function on the ball `‖W - 1‖ < 2` only (`measurable_indicator_logChart`),
  and the deviations of the fields of the image lie there (`norm_stepDeviationAt_sub_one_lt`).

## References

* Core `thm:step-identity`, `thm:fluctuation-coordinates`, `def:step-weights`, `lem:step-term`,
  `lem:old-tests`, `lem:logarithm`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The logarithm chart is Borel where it is continuous** (Core `lem:logarithm`): extended by `0`
off the open set `‖W - 1‖ < 2`, it is a Borel function (`continuousAt_logChart`). -/
theorem measurable_indicator_logChart :
    Measurable ({W : G.carrier |
      ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2}.indicator
        (logChart hG)) := by
  have ho : IsOpen {W : G.carrier |
      ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2} :=
    isOpen_lt ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).norm
      continuous_const
  have hc : ContinuousOn (logChart hG) {W : G.carrier |
      ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2} :=
    fun W hW ↦ (continuousAt_logChart hG hW).continuousWithinAt
  exact (hc.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const ho.measurableSet :)

end GaugeGroup.LieSpace

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

omit [CompactSpace G.carrier] in
/-- Replacing the values of a Borel field `F` on the outer bonds by the values of a Borel
field `V_n` gives a Borel field (implicit in Core `lem:step-term`). -/
theorem Label.measurable_glue_stepOutBonds {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (Ω : ℓ.newRegions hk) {α : Type*} [MeasurableSpace α]
    {F Vn : α → GField G (C.cellNum n)} (hF : Measurable F) (hVn : Measurable Vn) :
    Measurable fun a ↦ GField.glue (ℓ.stepOutBonds Ω)
      (GField.restrict (ℓ.stepOutBonds Ω) (Vn a)) (F a) :=
  (GField.measurable_glue _).comp (((GField.measurable_restrict _).comp hVn).prodMk hF)

/-! ### The coordinates of a field `V_n` and the weight of a region -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  (Ω : ℓ.newRegions hk)

/-- The averages `W = M(V_n)` on `𝖼(Ω_{n+1})` of a field `V_n` (Core `thm:step-identity`). -/
abbrev stepCoarseAt (Vn : GField G (C.cellNum n)) :
    (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier :=
  GField.restrict _ (stepAverage C.toScales H.cubeTest.hr n hk Vn)

/-- **The deviation `V_n(b) V^{(n)}_W(b)⁻¹` of a field `V_n`** on `𝖻^*(Ω_{n+1})` (Core
`thm:step-identity`, `eq:step-field`), with `W = M(V_n)` on `𝖼(Ω_{n+1})` and `V^{out}_n = V_n`. -/
def stepDeviationAt (Vn : GField G (C.cellNum n)) (b : ℓ.regionUnitBonds Ω) : G.carrier :=
  Vn ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2 *
    (H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites T.V (T.stepCoarseAt Ω Vn)
      (T.outField Ω (GField.restrict _ Vn)) ((C.unitBond n hk).symm b.1).1
        ((C.unitBond n hk).symm b.1).2)⁻¹

/-- **The fluctuation of a field `V_n`** (Core `thm:step-identity`, `eq:step-field`):
`A(b) = (1/g_n) (1/i) log(V_n(b) V^{(n)}_W(b)⁻¹)` on `𝖻^*(Ω_{n+1})`, with `W = M(V_n)` on
`𝖼(Ω_{n+1})` and `V^{out}_n = V_n` (`stepDeviationAt`). -/
def stepFluctAt (Vn : GField G (C.cellNum n)) : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG :=
  fun b ↦ T.g⁻¹ • logChart H.cubeTest.hG (T.stepDeviationAt Ω Vn b)

/-- **The image of the coordinates of the step** (Core `thm:fluctuation-coordinates`(ii)): the
fields `V_n` with `W ∈ 𝒲` and `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` which are the field `eq:step-field` of
their coordinates `V^{out}_n`, `W` and `A`. -/
def stepImage : Set (GField G (C.cellNum n)) :=
  {Vn | T.stepCoarseAt Ω Vn ∈ T.regularSet Ω (GField.restrict _ Vn) ∧
    T.stepFluctAt Ω Vn ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) ∧
    H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g (T.stepFluctAt Ω Vn) (T.stepCoarseAt Ω Vn)
      (T.outField Ω (GField.restrict _ Vn)) = Vn}

open scoped Classical in
/-- **The weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` at a field `V_n`** (Core `def:step-weights`, the proof
of `thm:step-identity`): on the image of the coordinates, the weight of the region `Ω_{n+1}`
(`stepRegionWeight`) times the share
`𝟏_Λ χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) / χ'_n(Ω_{n+1})` of `(𝖱, Λ_{n+1})` at the
fluctuation `A` of the field, and `0` elsewhere. -/
def stepPreimageWeight (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Vn : GField G (C.cellNum n)) : ℝ :=
  if Vn ∈ T.stepImage Ω then
    H.stepRegionWeight ℓ Ω T.g Vn *
      (C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω (T.stepFluctAt Ω Vn))) *
        H.stepFluctWeight Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω (T.stepFluctAt Ω Vn))) Vn /
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn)
  else 0

variable {T Ω}

/-- **The coordinates of the field `eq:step-field`, on the domain of the coordinates** (Core
`thm:fluctuation-coordinates`(i), (ii)): at a point of the coordinate setting at `a` and for
`‖g_n A‖_∞ ≤ a`, they are `V^{out}_n`, `W` and `A`. -/
theorem coordinates_stepField_of_norm_le {a : ℝ} {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hp : H.IsStepCoordinatePoint ℓ T.hLR Ω (T.W Ω).sites T.V T.ε a w (T.outField Ω Vout))
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ T.hLR Ω T.g A)‖ ≤ a) :
    GField.restrict (ℓ.stepOutBonds Ω)
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = Vout ∧
      T.stepCoarseAt Ω
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = w ∧
      T.stepFluctAt Ω
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = A := by
  set Vn := H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) with hVn
  have hout : GField.restrict (ℓ.stepOutBonds Ω) Vn = Vout := by
    funext b
    exact (stepField_mem_extensions T.g A b.1 (ℓ.mem_stepOutBonds.1 b.2).2).trans
      (GField.glue_of_mem b.2)
  have hw : T.stepCoarseAt Ω Vn = w := by
    rw [stepCoarseAt, hVn, H.stepAverage_stepField hp hA, stepNewField, GField.restrict_glue]
  refine ⟨hout, hw, funext fun ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (C.unitBond n hk).surjective b
  have ha : a < Real.pi := (le_unitFixedRadius_div_two_of_mul_le H.cubeTest.hr.pos C.L_pos
    hp.a₈_le).trans_lt ((half_le_self (unitFixedRadius_pos H.cubeTest.hr.pos C.L_pos).le).trans_lt
      (unitFixedRadius_lt_pi H.cubeTest.hr.pos C.L_pos))
  have hstar := (ℓ.starBonds_stepCoordinateSets T.hLR Ω).symm ▸ hb
  have h₂ : ‖val (T.g • A ⟨_, hb⟩)‖ ≤ a :=
    (norm_val_le_norm_lieForm (H.stepScaledFluct ℓ T.hLR Ω T.g A) ⟨_, hstar⟩).trans hA
  simp only [stepFluctAt, stepDeviationAt, hout, hw, Equiv.symm_apply_apply]
  rw [hVn, H.stepField_apply_of_mem_regionUnitBonds hb, mul_inv_cancel_right,
    logChart_expChart (h₂.trans_lt ha), inv_smul_smul₀ T.hyp.g_pos.ne']

/-- **The coordinates of the field `eq:step-field`** (Core `thm:fluctuation-coordinates`(i), (ii)):
for `W ∈ 𝒲` and a fluctuation `A` of the domain, they are `V^{out}_n`, `W` and `A`. -/
theorem coordinates_stepField {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    GField.restrict (ℓ.stepOutBonds Ω)
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = Vout ∧
      T.stepCoarseAt Ω
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = w ∧
      T.stepFluctAt Ω
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = A :=
  coordinates_stepField_of_norm_le (T.isStepCoordinatePoint_stepRadius hw)
    (T.norm_lieForm_stepScaledFluct_le Ω hA)

/-- The field `eq:step-field` of `W ∈ 𝒲` and a fluctuation of the domain lies in the image of the
coordinates. -/
theorem stepField_mem_stepImage {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) ∈ T.stepImage Ω := by
  obtain ⟨h₁, h₂, h₃⟩ := coordinates_stepField hw hA
  exact ⟨by rwa [h₁, h₂], by rwa [h₃], by rw [h₁, h₂, h₃]⟩

/-! ### The sum of the weights over `𝖱` and `Λ_{n+1}` -/

/-- **The tests of the fluctuation sum to the deviation tests** at the field `eq:step-field` (Core,
the proof of `thm:step-identity`, "The fluctuation"; `lem:old-tests`(iii)), for `W ∈ 𝒲` and a
fluctuation of the domain at which `χ_{n+1}(Ω_{n+1})` and `ζ(Ω^c_{n+1})` do not vanish
(`OldTestsConstants.Holds.sum_stepFluctWeight_eq_deviationTestProduct`). -/
theorem sum_stepFluctWeight_stepField {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) {Vn : GField G (C.cellNum n)}
    (hVn : H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) = Vn)
    (h0 : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepZeta ℓ hk T.g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ 0) :
    ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
        H.stepFluctWeight Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω A)) Vn =
      H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn := by
  subst hVn
  let σ : ℓ.StepChoice hk := ⟨Ω, ∅, empty_subset _, ∅⟩
  exact T.holds.sum_stepFluctWeight_eq_deviationTestProduct T.hyp.numbers (σ := σ)
    (T.oldTestsNewRegular_stepField σ hw hA) (mt (H.regionTest_mul_stepZeta_eq_zero ℓ Ω T.g) h0)
    fun c hc b ↦ T.bondDeviation_stepField_le σ hw hA hc

variable (T Ω)

/-- The weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` on the image of the coordinates (Core
`def:step-weights`). -/
theorem stepPreimageWeight_of_mem {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
    {Λ : Finset (C.r (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)} (h : Vn ∈ T.stepImage Ω) :
    T.stepPreimageWeight Ω R t' Λ Vn = H.stepRegionWeight ℓ Ω T.g Vn *
      (C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω (T.stepFluctAt Ω Vn))) *
        H.stepFluctWeight Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω (T.stepFluctAt Ω Vn))) Vn /
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn) :=
  ite_eq_left h

/-- The weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` vanishes off the image of the coordinates (Core
`thm:fluctuation-coordinates`(ii)). -/
theorem stepPreimageWeight_of_notMem {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
    {Λ : Finset (C.r (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)} (h : Vn ∉ T.stepImage Ω) :
    T.stepPreimageWeight Ω R t' Λ Vn = 0 :=
  ite_eq_right h

/-- The weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` is nonnegative (Core `def:step-weights`). -/
theorem stepPreimageWeight_nonneg (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Vn : GField G (C.cellNum n)) :
    0 ≤ T.stepPreimageWeight Ω R t' Λ Vn := by
  by_cases h : Vn ∈ T.stepImage Ω
  · rw [T.stepPreimageWeight_of_mem Ω h]
    exact mul_nonneg (H.stepRegionWeight_nonneg ..) (div_nonneg
      (mul_nonneg CubeSystem.regionIndicator_nonneg (H.stepFluctWeight_mem_Icc ..).1)
      (H.deviationTestProduct_mem_Icc ..).1)
  · rw [T.stepPreimageWeight_of_notMem Ω h]

/-- **The weights of the sets `𝖱` and `Λ_{n+1}` sum to at most the weight of the region `Ω_{n+1}`**
(Core, the proof of `thm:step-identity`, "The fluctuation"; `lem:old-tests`(iii)), at every field.
-/
theorem sum_stepPreimageWeight_le (t' : ℝ≥0∞) (Vn : GField G (C.cellNum n)) :
    ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, ∑ Λ, T.stepPreimageWeight Ω R t' Λ Vn ≤
      H.stepRegionWeight ℓ Ω T.g Vn := by
  by_cases h : Vn ∈ T.stepImage Ω
  swap
  · simp only [T.stepPreimageWeight_of_notMem Ω h, sum_const_zero]
    exact H.stepRegionWeight_nonneg ..
  simp only [T.stepPreimageWeight_of_mem Ω h, ← mul_sum, ← sum_div, ← sum_mul,
    C.sum_regionIndicator, one_mul]
  by_cases h0 : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
    H.stepZeta ℓ hk T.g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) = 0
  · have : H.stepRegionWeight ℓ Ω T.g Vn = 0 := by
      rw [stepRegionWeight]
      linear_combination (H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn *
        H.𝔱.gaugeFixingWeight n hk T.g (H.ε n).toReal
          ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) Vn) * h0
    rw [this, zero_mul]
  rw [sum_stepFluctWeight_stepField h.1 h.2.1 h.2.2 h0]
  exact mul_le_of_le_one_right (H.stepRegionWeight_nonneg ..) (div_self_le_one _)

/-- **One number bounds the weights of a region** (Core `thm:step-identity`;
`sum_stepPreimageWeight_le`, `exists_forall_abs_stepRegionWeight_le`); it reads the coupling of the
setting but not its data. -/
theorem stepPreimageWeight_le {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.regionInnerCubes Ω)
    (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx) (Vn : GField G (C.cellNum n)) :
    T.stepPreimageWeight Ω R t' Λ Vn ≤ H.stepRegionWeight ℓ Ω T.g Vn :=
  ((single_le_sum (f := fun Λ ↦ T.stepPreimageWeight Ω R t' Λ Vn)
      (fun Λ _ ↦ T.stepPreimageWeight_nonneg Ω R t' Λ Vn) (mem_univ Λ)).trans
    (single_le_sum (f := fun R ↦ ∑ Λ, T.stepPreimageWeight Ω R t' Λ Vn)
      (fun R _ ↦ sum_nonneg fun Λ _ ↦ T.stepPreimageWeight_nonneg Ω R t' Λ Vn)
      (mem_powerset.2 hR))).trans (T.sum_stepPreimageWeight_le Ω t' Vn)

/-! ### The weight is Borel -/

include T in
/-- The weight of a region is a Borel function of the field (Core `def:step-weights`). -/
theorem measurable_stepRegionWeight : Measurable (H.stepRegionWeight ℓ Ω T.g) := by
  have hM := measurable_stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  have h₁ := (H.measurable_regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)).comp hM
  have h₂ := T.minimiserSetting.measurable_deviationTestProduct hk ((C.r (n + 1) hk).unionSites Ω)
  have h₃ := H.𝔱.measurable_gaugeFixingWeight (hn := hk) T.g (H.ε n).toReal
    ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω))
  have h₄ := (T.minimiserSetting.measurable_stepZeta ℓ hk T.g Ω).comp (measurable_id'.prodMk hM)
  exact (((h₁.mul h₂).mul h₃).mul h₄ :)

section Measurable

variable {α : Type*} [MeasurableSpace α] {V : α → Data G C.toScales}
  {F Vn : α → GField G (C.cellNum n)}
  (hT : ∀ a (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
    H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites (V a) T.ε
      (GField.glue (ℓ.stepOutBonds Ω) Vout (F a)))
  (hV : Measurable V) (hF : Measurable F)
  (hVn : Measurable Vn)

variable {Ω} in
/-- On the image of the coordinates `V_n(b) V^{(n)}_W(b)⁻¹ = e^{i g_n A(b)}` (Core
`eq:step-field`). -/
theorem stepDeviationAt_eq_expChart {Vn : GField G (C.cellNum n)} (h : Vn ∈ T.stepImage Ω)
    (b : ℓ.regionUnitBonds Ω) :
    T.stepDeviationAt Ω Vn b = expChart (T.g • T.stepFluctAt Ω Vn b) := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨b, rfl⟩ := (C.unitBond n hk).surjective b
  have he := H.stepField_apply_of_mem_regionUnitBonds (hLR := T.hLR) (W := (T.W Ω).sites)
    (V := T.V) (g := T.g) (A := T.stepFluctAt Ω Vn) (w := T.stepCoarseAt Ω Vn)
    (Vo := T.outField Ω (GField.restrict _ Vn)) hb
  rw [h.2.2] at he
  rw [stepDeviationAt]
  simp only [Equiv.symm_apply_apply]
  rw [he, mul_inv_cancel_right]

variable {Ω} in
/-- **On the image of the coordinates the deviation is at a distance less than `2` from `1`**, where
the logarithm is continuous (Core `lem:logarithm`): `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n < 2`. -/
theorem norm_stepDeviationAt_sub_one_lt {Vn : GField G (C.cellNum n)} (h : Vn ∈ T.stepImage Ω)
    (b : ℓ.regionUnitBonds Ω) :
    ‖((T.stepDeviationAt Ω Vn b : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2 := by
  rw [T.stepDeviationAt_eq_expChart h]
  refine (norm_expChart_sub_one_le _).trans_lt ?_
  refine (norm_val_smul_le_of_mem_fluctDomain T.hyp.g_pos.le h.2.1 _).trans_lt ?_
  have h₁ := le_unitFixedRadius_div_two_of_mul_le H.cubeTest.hr.pos C.L_pos T.hyp.mul_stepRadius_le
  have h₂ := unitFixedRadius_lt_pi H.cubeTest.hr.pos C.L_pos
  linarith [Real.pi_lt_four]

include hVn in
/-- The coarse averages of a Borel family of fields are Borel (implicit in Core
`lem:step-term`). -/
theorem measurable_stepCoarseAt : Measurable fun a ↦ T.stepCoarseAt Ω (Vn a) :=
  (GField.measurable_restrict _).comp ((measurable_stepAverage _ _ _ _).comp hVn)

@[deprecated (since := "2027-01-01")]
alias measurable_glue_stepOutBonds := Label.measurable_glue_stepOutBonds

include hF hVn in
/-- The averages and the field `V^{out}_n` of a Borel family of fields are Borel (Core, implicit in
`lem:step-term`). -/
theorem measurable_stepCoarseAt_outField :
    (Measurable fun a ↦ T.stepCoarseAt Ω (Vn a)) ∧
      Measurable fun a ↦ GField.glue (ℓ.stepOutBonds Ω)
        (GField.restrict (ℓ.stepOutBonds Ω) (Vn a)) (F a) :=
  ⟨T.measurable_stepCoarseAt Ω hVn, Label.measurable_glue_stepOutBonds Ω hF hVn⟩

include hV hF hVn

/-- The deviation is Borel in the data, the fixed field and the field `V_n` (Core, implicit in
`lem:step-term`). -/
theorem measurable_stepDeviationAt_withData :
    Measurable fun a ↦ (T.withData (V a) (F a) (hT a)).stepDeviationAt Ω (Vn a) := by
  obtain ⟨hw, hVo⟩ := T.measurable_stepCoarseAt_outField Ω hF hVn
  have hE := H.measurable_stepEvaluationFieldAt_comp T.minimiserSetting (T.W Ω) hV hw hVo
  refine measurable_pi_iff.2 fun b ↦ ?_
  have h₁ : Measurable fun a ↦
      Vn a ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2 :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hVn)
  have h₂ : Measurable fun a ↦ H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites (V a)
      (T.stepCoarseAt Ω (Vn a)) (GField.glue (ℓ.stepOutBonds Ω)
        (GField.restrict (ℓ.stepOutBonds Ω) (Vn a)) (F a))
          ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2 :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hE)
  exact h₁.mul h₂.inv

/-- The cutoff logarithm gives a Borel version of the fluctuation wherever every deviation
lies in the ball of Core `lem:logarithm`. -/
private theorem exists_measurable_stepFluctAt_of_norm_lt :
    ∃ A : α → ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG, Measurable A ∧
      ∀ a, (∀ b, ‖(((T.withData (V a) (F a) (hT a)).stepDeviationAt Ω (Vn a) b :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2) →
        (T.withData (V a) (F a) (hT a)).stepFluctAt Ω (Vn a) = A a := by
  have hU := T.measurable_stepDeviationAt_withData Ω hT hV hF hVn
  -- the fluctuation, cut off where the logarithm is not known to be Borel
  let A : α → ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG := fun a b ↦
    T.g⁻¹ • ({W : G.carrier |
      ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2}.indicator
        (logChart H.cubeTest.hG)) ((T.withData (V a) (F a) (hT a)).stepDeviationAt Ω (Vn a) b)
  have hA : Measurable A := measurable_pi_iff.2 fun b ↦
    ((measurable_indicator_logChart H.cubeTest.hG).comp
      ((measurable_pi_apply b).comp hU)).const_smul T.g⁻¹
  exact ⟨A, hA, fun _ ha ↦ funext fun b ↦
    congrArg (T.g⁻¹ • ·) (Set.indicator_of_mem (ha b) _).symm⟩

/-- On the image of the coordinates the fluctuation agrees with a Borel function of
the data, the fixed field and the field `V_n` (implicit in Core `lem:step-term`). -/
theorem exists_measurable_stepFluctAt_withData :
    ∃ A : α → ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG, Measurable A ∧
      ∀ a, Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω →
        (T.withData (V a) (F a) (hT a)).stepFluctAt Ω (Vn a) = A a := by
  obtain ⟨A, hA, hAe⟩ := T.exists_measurable_stepFluctAt_of_norm_lt Ω hT hV hF hVn
  exact ⟨A, hA, fun a ha ↦ hAe a
    ((T.withData (V a) (F a) (hT a)).norm_stepDeviationAt_sub_one_lt ha)⟩

/-- The image condition on a field is Borel in the data, the fixed field and the field
`V_n` (implicit in Core `lem:step-term`). -/
theorem measurableSet_mem_stepImage_withData :
    MeasurableSet {a | Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω} := by
  obtain ⟨hw, hVo⟩ := T.measurable_stepCoarseAt_outField Ω hF hVn
  have hU := T.measurable_stepDeviationAt_withData Ω hT hV hF hVn
  obtain ⟨A, hA, hAe⟩ := T.exists_measurable_stepFluctAt_of_norm_lt Ω hT hV hF hVn
  -- the parameters with `W ∈ 𝒲` at which the fluctuation is small
  have hnorm : ∀ b, MeasurableSet {a | ‖(((T.withData (V a) (F a) (hT a)).stepDeviationAt Ω
      (Vn a) b : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2} := fun b ↦
    ((measurable_pi_apply b).comp hU) (isOpen_lt ((Units.continuous_val.comp
      continuous_subtype_val).sub continuous_const).norm continuous_const).measurableSet
  have hD := ((H.measurableSet_stepRegularSet_comp (T.W Ω).sites T.ε hV hw hVo).inter
    (hA (measurableSet_fluctDomain T.g (H.stepRadius O n)))).inter (MeasurableSet.iInter hnorm)
  set D := ({a | T.stepCoarseAt Ω (Vn a) ∈ H.stepRegularSet ℓ T.hLR Ω (T.W Ω).sites (V a) T.ε
    (GField.glue (ℓ.stepOutBonds Ω) (GField.restrict (ℓ.stepOutBonds Ω) (Vn a)) (F a))} ∩
      A ⁻¹' fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) ∩
        ⋂ b, {a | ‖(((T.withData (V a) (F a) (hT a)).stepDeviationAt Ω
          (Vn a) b : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2}
  have hval : Measurable fun a : D ↦ a.1 := measurable_subtype_coe
  have hS : Measurable fun a : D ↦ H.stepField ℓ T.hLR Ω (T.W Ω).sites (V a) T.g (A a)
      (T.stepCoarseAt Ω (Vn a)) (GField.glue (ℓ.stepOutBonds Ω)
        (GField.restrict (ℓ.stepOutBonds Ω) (Vn a)) (F a)) :=
    H.measurable_stepField_comp T.minimiserSetting (T.W Ω) (fun a ↦ hT _ Ω _)
      (fun a ↦ a.2.1.1) (hV.comp hval) (hw.comp hval) (hVo.comp hval) (hA.comp hval)
      T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl fun a ↦ a.2.1.2
  have hE := hD.subtype_image (measurableSet_eq_fun hS (hVn.comp hval))
  convert hE using 1
  ext a
  constructor
  · intro ha
    have hn := (T.withData (V a) (F a) (hT a)).norm_stepDeviationAt_sub_one_lt ha
    have he := hAe a hn
    obtain ⟨h₁, h₂, h₃⟩ := ha
    rw [he] at h₂ h₃
    exact ⟨⟨a, ⟨h₁, h₂⟩, Set.mem_iInter.2 hn⟩, h₃, rfl⟩
  · rintro ⟨⟨a, h, hn⟩, ha, rfl⟩
    have he := hAe a (Set.mem_iInter.1 hn)
    refine ⟨h.1, ?_, ?_⟩
    · rw [he]
      exact h.2
    · rw [he]
      exact ha

/-- **The image of the coordinates is a Borel set, on which the fluctuation is a Borel function**,
in the data, the fixed field and the field `V_n` (Core, implicit in `lem:step-term`). -/
theorem measurableSet_stepImage_withData :
    MeasurableSet {a | Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω} ∧
      ∃ A : α → ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG, Measurable A ∧
        ∀ a, Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω →
          (T.withData (V a) (F a) (hT a)).stepFluctAt Ω (Vn a) = A a :=
  ⟨T.measurableSet_mem_stepImage_withData Ω hT hV hF hVn,
    T.exists_measurable_stepFluctAt_withData Ω hT hV hF hVn⟩

/-- **The weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` is Borel in the data, the fixed field and the field
`V_n`** (Core, implicit in `lem:step-term`; `measurableSet_stepImage_withData`). -/
theorem measurable_stepPreimageWeight_withData (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    Measurable fun a ↦ (T.withData (V a) (F a) (hT a)).stepPreimageWeight Ω R t' Λ (Vn a) := by
  obtain ⟨hI, A, hA, hAe⟩ := T.measurableSet_stepImage_withData Ω hT hV hF hVn
  have hind := (CubeSystem.measurable_regionIndicator_fluctOnBonds (Ω := Ω.1) R T.g t' Λ).comp hA
  have hmag : Measurable fun a ↦ fluctMagnitude T.g (ℓ.regionFluct Ω (A a)) :=
    measurable_pi_iff.2 fun b ↦ (measurable_fluctMagnitude_fluctOnBonds T.g b).comp hA
  have hfl := (H.measurable_stepFluctWeight T.minimiserSetting Ω.1 R).comp (hmag.prodMk hVn)
  have hχ := (T.minimiserSetting.measurable_deviationTestProduct hk
    ((C.r (n + 1) hk).unionSites Ω)).comp hVn
  have hW := (((T.measurable_stepRegionWeight Ω).comp hVn).mul
    ((hind.mul hfl).div hχ)).indicator hI
  refine (congrArg Measurable (funext fun a ↦ ?_)).mpr hW
  by_cases ha : Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω
  · rw [stepPreimageWeight_of_mem _ _ ha, hAe a ha, Set.indicator_of_mem
      (show a ∈ {a | Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω} from ha)]
    rfl
  · rw [stepPreimageWeight_of_notMem _ _ ha, Set.indicator_of_notMem
      (show a ∉ {a | Vn a ∈ (T.withData (V a) (F a) (hT a)).stepImage Ω} from ha)]

end Measurable

/-! ### The change of variables on the image of the coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The change of variables of a step, on the image of the coordinates** (Core
`thm:fluctuation-coordinates`(ii), (iii), the proof of `thm:step-identity`, "The change of
variables"), at a fixed region `Ω_{n+1}` and a fixed field `V^{out}_n`: for an integrable function
`Ψ` of the fields `V_n` which vanishes off the image of the coordinates (`stepImage`),

`∫ Ψ(V_n) dV_n|_{𝖻(Ω_{n+1})} =
  ∫_𝒲 ∫_{g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n} g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})} 𝒥(W, g_n A) Ψ(V_n) dA dW`.

`StepIdentitySetting.integral_stepBonds_eq` is the same for a function which vanishes off the fields
near the reference field (`IsNearReference`), which the tests of the step and the regularity of the
data give; here neither is at hand. -/
theorem integral_stepBonds_eq_of_stepImage (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {Ψ : GField G (C.cellNum n) → E}
    (hΨ : Integrable (fun v ↦ Ψ (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout)))
      (Measure.pi fun _ ↦ haar G))
    (h0 : ∀ Vn, Ψ Vn ≠ 0 → Vn ∈ T.stepImage Ω) :
    ∫ v, Ψ (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout)) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ w in T.regularSet Ω Vout, (∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        (T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
            Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
          fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (H.stepScaledFluct ℓ T.hLR Ω T.g A)) •
          Ψ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)))
        ∂(Measure.pi fun _ ↦ haar G) := by
  let a := fluctCoordRadius H.cubeTest.r C.L
  have ha : 0 < a := fluctCoordRadius_pos H.cubeTest.hr.pos C.L_pos
  have ha₇ := mul_fluctCoordRadius_le H.cubeTest.hr.pos C.L_pos
  have hRa : H.stepRadius O n ≤ a := by
    have : H.stepRadius O n ≤ a / 4 := T.hyp.stepRadius_le_fluctCoordRadius_div_four
    linarith
  have hS := C.L_mul_cellNum_succ (j := n) (by omega)
  have hB : ∀ b : Fin 4 × Site (C.cellNum n),
      (b.1, b.2.cast hS.symm) ∈ (ℓ.stepCoordinateSets T.hLR Ω).fine ↔ b ∈ C.stepBonds hk Ω :=
    fun b ↦ ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω
  have hfam := T.isStepReferenceFamily Ω Vout
  -- the coordinates on the unit lattice of `T^{(n+1)}`
  have key := integral_smul_eq_integral_fluctCoord C.odd_L (C.three_le_cellNum_succ hk) hfam ha₇
    ((GField.integrable_glue_cast_iff hS.symm hB (haar G) Ψ (T.outField Ω Vout)).1 hΨ)
    (fun Vj hVj ↦ by
      by_contra hne
      have hVn := GField.cast_glue_mem_extensions hS.symm hB Vj (T.outField Ω Vout)
      set Vn := (GField.glue (ℓ.stepCoordinateSets T.hLR Ω).fine Vj
        ((T.outField Ω Vout).cast hS.symm)).cast hS with hVndef
      obtain ⟨h₁, h₂, h₃⟩ := h0 Vn hne
      have hout : GField.restrict (ℓ.stepOutBonds Ω) Vn = Vout := funext fun b ↦
        (hVn b.1 (ℓ.mem_stepOutBonds.1 b.2).2).trans (GField.glue_of_mem b.2)
      rw [hout] at h₁ h₃
      refine hVj _ h₁ _ ((T.norm_lieForm_stepScaledFluct_le Ω h₂).trans hRa) ?_
      have h₄ := congrArg (fun V ↦ GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).fine
        (V.cast hS.symm)) h₃
      simpa only [stepField, hVndef, GField.cast_cast, GField.cast_rfl, GField.restrict_glue]
        using h₄)
    (f := fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
  simp only [one_smul] at key
  rw [GField.integral_glue_cast hS.symm hB (haar G) Ψ, key]
  -- the integral over the fluctuations
  refine setIntegral_congr_fun hfam.measurableSet fun w hw ↦ ?_
  have hp : H.IsStepCoordinatePoint ℓ T.hLR Ω (T.W Ω).sites T.V T.ε a w (T.outField Ω Vout) :=
    ⟨hfam, hw, ha₇⟩
  have hcl : IsClosed {B : (ℓ.stepCoordinateSets T.hLR Ω).starBonds → LieSpace H.cubeTest.hG |
      ‖lieForm H.cubeTest.hG _ B‖ ≤ a} :=
    isClosed_le (LinearMap.continuous_of_finiteDimensional (lieForm H.cubeTest.hG _)).norm
      continuous_const
  refine (H.setIntegral_eq_smul_setIntegral_stepScaledFluct T.hyp.g_pos _ _).trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (s := fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hcl.preimage (H.continuous_stepScaledFluct ℓ T.hLR Ω T.g)).measurableSet
    (fun A hA ↦ (T.norm_lieForm_stepScaledFluct_le Ω hA).trans hRa) fun A hA ↦ ?_,
    ← integral_smul]
  · simp only [smul_smul]
    rfl
  · by_contra hne
    have h := (h0 _ (right_ne_zero_of_smul hne)).2.1
    exact hA.2 ((coordinates_stepField_of_norm_le hp hA.1).2.2 ▸ h)

/-! ### One region of the step at a fibre -/

/-- **The outer variable of a new term integrated out** (Core `lem:step-term`, "The change of
variables"), at a field `V^{out}_n` and a field `W ∈ 𝒲`: the integral over `A'^{out}` of the
integrand of the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})` is the integral over the fluctuations `A` of
the domain of `𝟏_Λ(A)` times the integrand over `A`
(`outerFactor_smul_regionChangeTerm_eq_integral`,
`smul_regionFluctIntegral_eq_smul_regionChangeTerm`). -/
theorem integral_stepTermIntegrand_eq_smul_regionFluctIntegral {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ b, ∀ V, ‖Φ V‖ ≤ b)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    ∫ Aout, T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout =
      H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) •
        T.regionFluctIntegral Ω R t' Λ Φ w Vout := by
  have h := T.outerFactor_smul_regionChangeTerm_eq_integral hB hN hΛn hR t' Λ hw hϑ hΦ hΦb
    fun _ ↦ 1
  simp only [one_smul, outerFactor, stepOuterFactor, one_mul] at h
  rw [← h, T.smul_regionFluctIntegral_eq_smul_regionChangeTerm hB hN Ω hΛn hR ht' Λ Φ Vout hw]

/-- **The integrand of the change of variables of a region** (Core, the proof of
`thm:step-identity`, "The change of variables"), at `W ∈ 𝒲` and a fluctuation `A` of the domain,
with `V_n` the field `eq:step-field`: the Jacobian times the weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` times
`χ_n(Ω_n) Φ` is `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` times `𝟏_Λ(A)` times the integrand over `A`.
Where `χ'_n(Ω_{n+1})` vanishes, so does every test of the fluctuation
(`sum_stepFluctWeight_stepField`), or another factor. -/
theorem jacobian_smul_stepPreimageWeight_stepField {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → E) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) {Vn : GField G (C.cellNum n)}
    (hVn : H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) = Vn) :
    (T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
            Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
          fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (H.stepScaledFluct ℓ T.hLR Ω T.g A)) •
        T.stepPreimageWeight Ω R t' Λ Vn • H.labelTest ℓ Vn • Φ Vn =
      H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) •
        C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω A)) •
          T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) := by
  have hc := T.stepOuterWeight_smul_deviationTestProduct_smul_fluctFactor Φ Ω hw hA
  have hM := H.stepAverage_stepField (T.isStepCoordinatePoint_stepRadius hw)
    (T.norm_lieForm_stepScaledFluct_le Ω hA)
  have hAe := (coordinates_stepField hw hA).2.2
  have hI := stepField_mem_stepImage hw hA
  rw [hVn] at hc hM hAe hI
  rw [fluctIntegrand, stepFluctIntegrand, hVn, T.stepPreimageWeight_of_mem Ω hI, hAe]
  rw [← T.holds.labelTest_mul_stepRegionWeight T.hyp.numbers Ω T.g Vn] at hc
  set J := T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
      Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
    fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
      (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
        (H.stepScaledFluct ℓ T.hLR Ω T.g A)
  set χ := H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn with hχ
  set i := C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω A))
  set q := H.stepFluctWeight Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω A)) Vn with hq
  by_cases h0 : χ = 0
  · -- a test of the fluctuation or another factor vanishes
    rw [h0, div_zero, mul_zero, zero_smul, smul_zero, eq_comm]
    by_cases hr : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) = 0
    · rw [stepOuterWeight, ← hM, hr, zero_mul, zero_mul, zero_smul]
    by_cases hF : T.fluctFactor Ω Φ A w (T.outField Ω Vout) = 0
    · rw [fluctFactor] at hF
      rw [hF, smul_zero, smul_zero, smul_zero]
    have hζ := stepZeta_ne_zero_of_stepFieldWeight_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_smul hF))
    rw [hVn, ← hM] at hζ
    have hs := sum_stepFluctWeight_stepField hw hA hVn (mul_ne_zero hr hζ)
    rw [← hχ, h0, sum_eq_zero_iff_of_nonneg fun R _ ↦ (H.stepFluctWeight_mem_Icc ..).1] at hs
    rw [hq, hs R (mem_powerset.2 hR), zero_smul, smul_zero, smul_zero]
  · have hc' := congrArg ((i * q / χ) • ·) hc
    simp only [smul_smul] at hc' ⊢
    have e₁ : i * q / χ * (H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
        χ) = H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) * (i * q) := by
      field_simp
    rw [e₁] at hc'
    rw [hc']
    congr 1
    ring

/-- **The change of variables of a step read backwards at one region** (Core `lem:step-term`,
"The change of variables"), at a fibre: for a bounded Borel `Φ` and a bounded Borel test `g` of
`V^{out}_n` and `W`, the integral of `g` against the integrand of the new term of
`(Ω_{n+1}, 𝖱, Λ_{n+1})` is the integral over the Haar bonds of `χ_n(Ω_n) Φ` times the weight of
`(Ω_{n+1}, 𝖱, Λ_{n+1})` and `g` at the coordinates of `V_n`. Neither the invariance of `Φ` nor the
regularity of the data is asked. -/
theorem integral_stepTermIntegrand_eq_integral_stepPreimageWeight {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → ℂ} (hΦ : Measurable Φ) (hΦb : ∃ b, ∀ V, ‖Φ V‖ ≤ b)
    {g : (ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ p, ‖g p‖ ≤ b) :
    ∫ Vout, ∫ w, ∫ Aout, g (Vout, w) * T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout
        ∂volume ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ Vj : ℓ.haarBonds → G.carrier,
        (T.stepPreimageWeight Ω R t' Λ (GField.glue ℓ.haarBonds Vj T.F) : ℂ) *
          g (GField.restrict _ (GField.glue ℓ.haarBonds Vj T.F),
            T.stepCoarseAt Ω (GField.glue ℓ.haarBonds Vj T.F)) *
          ((H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) : ℂ) *
            Φ (GField.glue ℓ.haarBonds Vj T.F)) ∂(Measure.pi fun _ ↦ haar G) := by
  obtain ⟨bg, hbg⟩ := hgb
  obtain ⟨bΦ, hbΦ⟩ := hΦb
  set Ψ : GField G (C.cellNum n) → ℂ := fun Vn ↦ (T.stepPreimageWeight Ω R t' Λ Vn : ℂ) *
    g (GField.restrict _ Vn, T.stepCoarseAt Ω Vn) * ((H.labelTest ℓ Vn : ℂ) * Φ Vn) with hΨdef
  have hΨ : ∀ (D : Finset (Fin 4 × Site (C.cellNum n))) (F : GField G (C.cellNum n)),
      Integrable (fun v : D → G.carrier ↦ Ψ (GField.glue D v F)) (Measure.pi fun _ ↦ haar G) := by
    have hWm : Measurable (T.stepPreimageWeight Ω R t' Λ) :=
      T.measurable_stepPreimageWeight_withData Ω (V := fun _ ↦ T.V) (F := fun _ ↦ T.F)
        (fun _ ↦ T.isStepReferenceFamily) measurable_const measurable_const measurable_id R t' Λ
    have hgm : Measurable fun Vn : GField G (C.cellNum n) ↦
        g (GField.restrict _ Vn, T.stepCoarseAt Ω Vn) := hg.comp
      ((GField.measurable_restrict _).prodMk
        ((GField.measurable_restrict _).comp (measurable_stepAverage _ _ _ _)))
    have hΨm : Measurable Ψ := ((Complex.measurable_ofReal.comp hWm).mul hgm).mul
      ((Complex.measurable_ofReal.comp (H.measurable_labelTest ℓ)).mul hΦ)
    obtain ⟨bW, hbW⟩ := H.exists_forall_abs_stepRegionWeight_le ℓ Ω.1 T.g
    refine fun D F ↦ .of_bound (hΨm.comp (GField.measurable_glue_left F)).aestronglyMeasurable
      (bW * bg * (1 * bΦ)) (.of_forall fun v ↦ ?_)
    have h₁ : ‖(T.stepPreimageWeight Ω R t' Λ (GField.glue D v F) : ℂ)‖ ≤ bW := by
      rw [Complex.norm_real, Real.norm_of_nonneg (T.stepPreimageWeight_nonneg ..)]
      exact (T.stepPreimageWeight_le Ω hR t' Λ _).trans ((le_abs_self _).trans (hbW _))
    have h₂ : ‖(H.labelTest ℓ (GField.glue D v F) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (H.labelTest_mem_Icc ..).1]
      exact (H.labelTest_mem_Icc ..).2
    have hbW0 := (norm_nonneg _).trans h₁
    simp only [hΨdef, norm_mul]
    have hbg0 := (norm_nonneg _).trans (hbg (GField.restrict _ T.F, T.stepCoarseAt Ω T.F))
    exact mul_le_mul (mul_le_mul h₁ (hbg _) (norm_nonneg _) hbW0)
      (mul_le_mul h₂ (hbΦ _) (norm_nonneg _) zero_le_one)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hbW0 hbg0)
  -- the change of variables at each field `V^{out}_n`
  have key : ∀ Vout : ℓ.stepOutBonds Ω → G.carrier,
      ∫ v, Ψ (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout))
          ∂(Measure.pi fun _ ↦ haar G) =
        ∫ w, ∫ Aout, g (Vout, w) * T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout
          ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
    intro Vout
    rw [T.integral_stepBonds_eq_of_stepImage Ω Vout (Ψ := Ψ) (hΨ _ _) fun Vn hVn ↦ by
        by_contra h
        exact hVn (by simp [hΨdef, T.stepPreimageWeight_of_notMem Ω h]),
      ← integral_indicator (T.isStepReferenceFamily Ω Vout).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ T.regularSet Ω Vout
    swap
    · simp only [Set.indicator_of_notMem hw, stepTermIntegrand_of_notMem_regularSet hw, mul_zero,
        integral_zero]
    simp only [Set.indicator_of_mem hw]
    rw [integral_const_mul,
      T.integral_stepTermIntegrand_eq_smul_regionFluctIntegral Ω hB hN hΛn hR ht' Λ hϑ
        hΦ.stronglyMeasurable ⟨bΦ, hbΦ⟩ hw, regionFluctIntegral, ← integral_smul,
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_fluctDomain _ _) fun A hA ↦ ?_
    obtain ⟨h₁, h₂, -⟩ := coordinates_stepField hw hA
    rw [← T.jacobian_smul_stepPreimageWeight_stepField Ω hR t' Λ Φ hw hA rfl]
    simp only [hΨdef, h₁, h₂, Complex.real_smul]
    ring
  exact ((GField.integral_glue_eq_integral_sdiff (fun _ ↦ haar G) (ℓ.stepBonds_subset_haarBonds Ω)
    T.F (Φ := Ψ) (hΨ _ _)).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun Vout ↦ key Vout))).symm

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
