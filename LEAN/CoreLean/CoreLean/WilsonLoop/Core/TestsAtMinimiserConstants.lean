module

public import CoreLean.WilsonLoop.Core.OldTestsTestedCube

/-!
# The objects of the tests at the numbers of `thm:minimiser`

Tests formed with the numbers `K` of `thm:minimiser` and a block size `M_c = L^{eMc}`
(`HistoryTests.UsesMinimiserConstants`, Core `def:cube-minimiser`(ii)) have the parameters
`K.cubeTestParams`.  Every object built from the parameters of the tests (the averages at their
radius, the regularity of data, the minimal configurations of the cubes and of a step) is then the
same object built from the numbers of `K`.  This file has the one transfer lemma
(`HistoryTests.UsesMinimiserConstants.congr_cubeTest`) and its cases used in the proof of
`lem:old-tests`, so that the statements at the numbers of `K` (`thm:minimiser`,
`prop:comparison`) apply to the tests.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.UsesMinimiserConstants.congr_cubeTest`: a function of the
  parameters of the tests takes the value it has at the parameters of `K`.
* `fieldAverage_eq`, `stepAverage_eq`, `isRegularData_afterStep_iff`, `cubeField_eq`,
  `stepMinimiser_eq`: its cases.

## Implementation notes

* The two cases at the order `C.eM` of the sequences of a step, `MinimiserSetting.isRegularData_iff`
  and `MinimiserSetting.axialMinimiser_eq`, stay in `Core/MinimiserSetting.lean`, upstream of this
  file, where `Core/LocalisedBackgroundStep.lean` uses them.

## References

* Core, `def:cube-minimiser`(ii), `def:step-setting`(iii), `lem:old-tests`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace HistoryTests.UsesMinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}
  (hU : H.UsesMinimiserConstants K hr hG eMc)
include hU

/-- **The transfer to the numbers of `K`**: a function of the parameters of the tests takes at the
parameters of the tests the value it has at the parameters `K.cubeTestParams` of `K` and `M_c`.
The parameters of `K` unfold to `r`, `hr`, `hG`, `M_c`, `K.M₁`, `K.a₀v` and `K.a₁v`, so that the
right side is the object at the numbers of `K` up to definitional unfolding. -/
theorem congr_cubeTest {α : Sort*} (f : CubeTestParams C G → α) :
    f H.cubeTest = f (K.cubeTestParams hr hG C eMc hU.eMc_le_mT) :=
  congrArg f hU.cubeTest_eq

/-- The averages at the radius of the tests are those at the radius `r` of `K`. -/
theorem fieldAverage_eq (j : ℕ) (hj : j ≤ C.k) (U : GField G C.size) :
    fieldAverage C.toScales H.cubeTest.hr j hj U = fieldAverage C.toScales hr j hj U :=
  hU.congr_cubeTest fun P ↦ fieldAverage C.toScales P.hr j hj U

/-- The average of one step at the radius of the tests is that at the radius `r` of `K`. -/
theorem stepAverage_eq (n : ℕ) (hn : n < C.k) (V : GField G (C.cellNum n)) :
    stepAverage C.toScales H.cubeTest.hr n hn V = stepAverage C.toScales hr n hn V :=
  hU.congr_cubeTest fun P ↦ stepAverage C.toScales P.hr n hn V

/-- The regularity of the new data of a step at the radius of the tests is that at the radius `r`
of `K`. -/
theorem isRegularData_afterStep_iff {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) (ε : ℝ) :
    IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W
        (Data.afterStep H.cubeTest.hr n hk V Vn) ε ↔
      IsRegularData hr (ℓ.step σ hLR).toDomainSeq W (Data.afterStep hr n hk V Vn) ε :=
  (hU.congr_cubeTest fun P ↦
    IsRegularData P.hr (ℓ.step σ hLR).toDomainSeq W (Data.afterStep P.hr n hk V Vn) ε).to_iff

/-- **The minimal configuration of a cube at the numbers of the tests is that at the numbers of
`K`** (Core, `def:cube-minimiser`(ii)). -/
theorem cubeField_eq (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) :
    H.cubeField j hj c V = stepBackgroundField hr (cubeSeq C eMc K.M₁ hU.eMc_le_mT j hj c)
      (cubeSupport C j hj c 4) hG H.𝔱 K.a₀v K.a₁v (cubeData C hr j hj V) :=
  hU.congr_cubeTest fun P ↦ stepBackgroundField P.hr (cubeSeq C P.eMc P.M₁ P.heMc j hj c)
    (cubeSupport C j hj c 4) P.hG H.𝔱 P.a₀v P.a₁v (cubeData C P.hr j hj V)

/-- The minimal configuration `U_{n+1}` of a step at the numbers of the tests is that at the numbers
of `K` (Core, `def:step-setting`(iii)). -/
theorem stepMinimiser_eq {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) :
    H.stepMinimiser ℓ σ hLR W V Vn = stepBackgroundField hr (ℓ.step σ hLR).toDomainSeq W hG H.𝔱
      K.a₀v K.a₁v (Data.afterStep hr n hk V Vn) :=
  hU.congr_cubeTest fun P ↦ stepBackgroundField P.hr (ℓ.step σ hLR).toDomainSeq W P.hG H.𝔱
    P.a₀v P.a₁v (Data.afterStep P.hr n hk V Vn)

end HistoryTests.UsesMinimiserConstants

end WilsonLoop

end CoreLean
