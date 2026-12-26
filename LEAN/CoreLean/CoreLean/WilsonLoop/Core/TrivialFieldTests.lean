module

public import CoreLean.WilsonLoop.Core.CubeTestContinuity
public import CoreLean.WilsonLoop.Core.MinimiserSetting

/-!
# The trivial field passes every test of a step

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`) says of
the trivial term `ℓ₀` that "its reference data, the trivial field, lie in the support of all its
test functions".  This file proves it for the test functions of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cube-minimiser`(ii), `def:step-regions`(i), (iii),
`def:density`), in the setting of `thm:minimiser`: the minimal configuration of a cube for the
trivial data is the trivial field, so that the plaquette tests `f_□` and the deviation tests `f'_□`
vanish at `V = 1` and the soft test functions are `1` there.

## Main statements

* `DomainSeq.MinimiserUniquenessHyp.evaluationField_one`: the field `V^{(n)}` of the trivial data is
  the trivial field.
* `HistoryTests.MinimiserSetting.test_one`: `f_□(1) = 0`.
* `HistoryTests.MinimiserSetting.regionTest_one`, `labelTest_one`: `χ_j(X)` and `χ_n(Ω_n)` are `1`
  at the trivial field.
* `HistoryTests.MinimiserSetting.continuousOn_test`, `continuousAt_test`: `f_□` is continuous on
  the fields with regular data, and at a field whose data are regular with a constant `< a^v_1`.
* `HistoryTests.MinimiserSetting.tendsto_test_nhds_one`: `f_□ → 0` at the trivial field.
* `HistoryTests.MinimiserSetting.eventually_regionTest_eq_one`, `eventually_labelTest_eq_one`:
  `χ_j(X)` and `χ_n(Ω_n)` are `1` near the trivial field.
* `HistoryTests.MinimiserSetting.deviation_one`: `f'_□(1) = 0`, with the reference field of the cube
  equal to `1` (`cubeReferenceField_one`).
* `HistoryTests.MinimiserSetting.stepTestsPass_one`: the trivial field passes the tests of every
  step.

## References

* [WL] `sec:reference-gas`; Core `def:cube-minimiser`, `def:step-regions`, `def:density`,
  `def:soft-test`, `thm:minimiser`.
-/

@[expose] public section

open Finset Filter Topology

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The data of a cube at the trivial field -/

/-- The straight extension of the trivial field is trivial (Core, `def:cube-minimiser`(i)). -/
@[simp]
theorem straightExt_one (S : Scales) (j : ℕ) (hj : j ≤ S.k) :
    straightExt S j hj (1 : GField G (S.cellNum j)) = 1 := by
  funext μ x
  exact ite_self _

/-- The average `M` of the trivial field is trivial (Core, `def:average`). -/
@[simp]
theorem stepAverage_one [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)
    (j : ℕ) (hj : j + 1 ≤ S.k) : stepAverage S hr j hj (1 : GField G (S.cellNum j)) = 1 := by
  rw [stepAverage, GField.cast_one, blockAverage_one]

/-- **The data of a cube at the trivial field are trivial** (Core, `def:cube-minimiser`(i)). -/
@[simp]
theorem cubeData_one [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem) (hr : G.IsLogRadius r)
    (j : ℕ) (hj : j ≤ C.k) : cubeData C hr j hj (1 : GField G (C.cellNum j)) = 1 := by
  funext i
  simp [cubeData]

/-- **The plaquette value of the trivial field is zero** (Core, `eq:plaquette-test`). -/
@[simp]
theorem CubeSystem.plaqTestValue_one (C : CubeSystem) (n : ℕ) (T Z : Finset (Site C.size)) :
    C.plaqTestValue n T (1 : SupportField G Z) = 0 := by
  have h : (1 : SupportField G Z).plaqSup T = 0 := Finset.sup_eq_bot_iff _ _ |>.2 fun p _ ↦ by
    rw [SupportField.extend_one_one, plaqDev_one, bot_eq_zero']
  rw [plaqTestValue, plaqValue, h, NNReal.coe_zero, mul_zero, ENNReal.ofReal_zero]

/-- **The field `V^{(n)} = M^n(U_{n+1})` of the trivial data is trivial** (Core,
`eq:evaluation-field`), under the hypotheses of `thm:minimiser`(ii) on the support and for a
transport rule which transports the trivial field trivially: the background is `1`
(`stepBackgroundField_one`), and so are its averages. -/
theorem DomainSeq.MinimiserUniquenessHyp.evaluationField_one [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}
    (h : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) {𝔱 : TransportRule G S}
    (h𝔱 : 𝔱.TransportsOne) (n : ℕ) (hn : n + 1 ≤ S.k) :
    evaluationField hr D W hG 𝔱 a₀v a₁v n hn 1 = 1 := by
  rw [evaluationField, stepBackgroundField_one h.two_mul_L_le h.containsLayerBlocks
    h.containsΩOneBonds h.minimalOrbit h.a₀v_nonneg h.a₁v_nonneg h𝔱, fieldAverage_one]

namespace HistoryTests.MinimiserSetting

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {H : HistoryTests C G} {r : ℝ}
  {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-! ### The plaquette tests -/

/-- **`f_□(1) = 0`** (Core, `def:cube-minimiser`(ii), `eq:plaquette-test`; [WL]
`sec:reference-gas`): the trivial field is minimal for the trivial data of the cube
(`isMinimal_one`), and its plaquettes are trivial. -/
@[simp]
theorem test_one (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) : H.cubeTest.test j hj c 1 = 0 := by
  refine (hS.test_eq_of_isMinimal (U := 1) ?_ ?_).trans (C.plaqTestValue_one ..)
  · rw [IsRegularCubeData, cubeData_one]
    exact (isRegularData_one _ _ _).mono (hS.a₁v_eq ▸ K.a₁v_pos.le)
  · rw [cubeData_one]
    exact isMinimal_one _ _ _ _ (hS.a₀v_eq ▸ K.a₀v_pos.le)

/-- **`χ_j(X) = 1` at the trivial field** (Core, `eq:density`, `def:soft-test`; [WL]
`sec:reference-gas`), for `κ_s > 0`. -/
theorem regionTest_one (hκ : 0 < H.κs) (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size)) :
    H.regionTest j hj X 1 = 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact H.regionTest_zero hj X 1
  · rw [H.regionTest_of_ne_zero hj0, CubeTestParams.testProduct_eq_softProduct, softProduct]
    exact prod_eq_one fun c _ ↦ by rw [hS.test_one, ENNReal.zero_div, softChi_zero hκ]

/-- **The test function `χ_n(Ω_n)` of a label is `1` at the trivial field** (Core, `def:density`;
[WL] `sec:reference-gas`). -/
theorem labelTest_one (hκ : 0 < H.κs) {n : ℕ} (ℓ : Label C n) : H.labelTest ℓ 1 = 1 :=
  hS.regionTest_one hκ ..

/-- **The plaquette tests of a step are `1` at the trivial field** (Core, `def:step-regions`(i)). -/
theorem plaquetteTestProduct_one (hκ : 0 < H.κs) {n : ℕ} (hk : n < C.k)
    (X : Finset (Site C.size)) : H.plaquetteTestProduct n hk X 1 = 1 := by
  rw [plaquetteTestProduct, stepAverage_one, ← H.regionTest_of_ne_zero n.succ_ne_zero]
  exact hS.regionTest_one hκ ..

/-! ### The plaquette tests near the trivial field -/

/-- **The plaquette test of a cube is continuous on the fields with regular data** (Core,
`def:cube-minimiser`(ii), `eq:plaquette-test`, `thm:minimiser`; the proof of `lem:step-term`), in
the setting of `thm:minimiser`: `continuousOn_cubeTest` for the problem of the cube
(`minimiserHyp_cubeSeq`). -/
theorem continuousOn_test (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) :
    ContinuousOn (H.cubeTest.test j hj c) {V | IsRegularCubeData C H.cubeTest.hr H.cubeTest.eMc
      H.cubeTest.M₁ H.cubeTest.heMc j hj c H.cubeTest.a₁v V} :=
  continuousOn_cubeTest (hS.minimiserHyp_cubeSeq c)

/-- **The plaquette test of a cube is continuous at a field whose data are regular with a constant
`ε₀ < a^v_1`** (Core, `def:cube-minimiser`(ii), `thm:minimiser`; the proof of `lem:step-term`), in
the setting of `thm:minimiser`: `continuousAt_cubeTest` for the problem of the cube
(`minimiserHyp_cubeSeq`). -/
theorem continuousAt_test {j : ℕ} {hj : j ≤ C.k} (c : (C.s j hj).Idx) {V : GField G (C.cellNum j)}
    {ε₀ : ℝ} (hV : IsRegularCubeData C H.cubeTest.hr H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc
      j hj c ε₀ V) (hε : ε₀ < H.cubeTest.a₁v) :
    ContinuousAt (H.cubeTest.test j hj c) V :=
  continuousAt_cubeTest (hS.minimiserHyp_cubeSeq c) hV hε

/-- **`f_□ → 0` at the trivial field** (Core, `def:cube-minimiser`(ii), `eq:plaquette-test`,
`thm:minimiser`; [WL] `sec:reference-gas`), in the setting of `thm:minimiser`: the plaquette test of
a cube tends to `f_□(1) = 0` (`test_one`) as the field tends to the trivial field.  The source
states only the value at the trivial field ("the trivial field lies in the support of all its test
functions"); the limit is what makes the test functions `1` near it
(`eventually_regionTest_eq_one`).

The data of the cube at the trivial field are regular with the constant `0 < a^v_1`
(`isRegularData_one`), and the test is continuous at such a field (`continuousAt_test`). -/
theorem tendsto_test_nhds_one (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) :
    Tendsto (H.cubeTest.test j hj c) (𝓝 1) (𝓝 0) := by
  have hreg : IsRegularCubeData C H.cubeTest.hr H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj
      c 0 1 := by
    rw [IsRegularCubeData, cubeData_one]
    exact isRegularData_one _ _ _
  simpa only [hS.test_one] using (hS.continuousAt_test c hreg (hS.a₁v_eq ▸ K.a₁v_pos)).tendsto

/-- **`f_□ ≤ t` near the trivial field**, for every `t > 0` (`tendsto_test_nhds_one`). -/
theorem eventually_test_le (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) {t : ℝ≥0∞} (ht : 0 < t) :
    ∀ᶠ V in 𝓝 1, H.cubeTest.test j hj c V ≤ t :=
  (hS.tendsto_test_nhds_one j hj c).eventually (ge_mem_nhds ht)

/-- **`χ_j(X) = 1` near the trivial field** (Core, `eq:density`, `def:soft-test`; [WL]
`sec:reference-gas`), for `κ_s > 0` and `ε_j > 0`: `χ̄(f_□/ε_j) = 1` once `f_□ ≤ ε_j`
(`softChi_eq_one`), which holds near the trivial field for each of the finitely many cubes
(`eventually_test_le`). -/
theorem eventually_regionTest_eq_one (hκ : 0 < H.κs) (j : ℕ) (hj : j ≤ C.k)
    (X : Finset (Site C.size)) (hε : 0 < H.ε j) : ∀ᶠ V in 𝓝 1, H.regionTest j hj X V = 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact .of_forall (H.regionTest_zero hj X)
  · filter_upwards [(eventually_all_finset _).2 fun c _ ↦ hS.eventually_test_le j hj c hε]
      with V hV
    rw [H.regionTest_of_ne_zero hj0, CubeTestParams.testProduct_eq_softProduct, softProduct]
    exact prod_eq_one fun c hc ↦ softChi_eq_one hκ <|
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hV c hc)

/-- **The test function `χ_n(Ω_n)` of a label is `1` near the trivial field** (Core, `def:density`;
[WL] `sec:reference-gas`), for `κ_s > 0` and `ε_n > 0` (`eventually_regionTest_eq_one`). -/
theorem eventually_labelTest_eq_one (hκ : 0 < H.κs) {n : ℕ} (hε : 0 < H.ε n) (ℓ : Label C n) :
    ∀ᶠ V in 𝓝 1, H.labelTest ℓ V = 1 :=
  hS.eventually_regionTest_eq_one hκ n ℓ.ord_le ℓ.densityTestRegion hε

/-! ### The deviation tests -/

/-- **The reference field of a cube at the trivial field is trivial** (Core,
`def:step-regions`(iii)), for a transport rule which transports the trivial field trivially: the
field `V^{(n)}` of the trivial data is `1` (`evaluationField_one`). -/
theorem cubeReferenceField_one {𝔱 : TransportRule G C.toScales} (h𝔱 : 𝔱.TransportsOne) {n : ℕ}
    (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) : H.cubeTest.cubeReferenceField 𝔱 n hk c 1 = 1 := by
  rw [CubeTestParams.cubeReferenceField, cubeData_one]
  exact (hS.minimiserHyp_cubeSeq c).toMinimiserUniquenessHyp.evaluationField_one h𝔱 n hk

/-- **`f'_□(1) = 0`** (Core, `def:step-regions`(iii), `eq:deviation-test`; [WL]
`sec:reference-gas`). -/
theorem deviation_one (h𝔱 : H.𝔱.TransportsOne) {n : ℕ} (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    H.deviation n hk c 1 = 0 := by
  have h : H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk 1) ≠ ⊤ := by
    rw [stepAverage_one, hS.test_one]
    exact ENNReal.zero_ne_top
  rw [deviation, CubeTestParams.deviationTest_of_test_ne_top h, stepAverage_one,
    hS.cubeReferenceField_one h𝔱]
  simp

/-- **The deviation tests of a step are `1` at the trivial field** (Core,
`def:step-regions`(iii)). -/
theorem deviationTestProduct_one (hκ : 0 < H.κs) (h𝔱 : H.𝔱.TransportsOne) {n : ℕ} (hk : n < C.k)
    (X : Finset (Site C.size)) : H.deviationTestProduct n hk X 1 = 1 := by
  rw [deviationTestProduct, softProduct]
  exact prod_eq_one fun c _ ↦ by rw [hS.deviation_one h𝔱, ENNReal.zero_div, softChi_zero hκ]

/-- **The trivial field passes the tests of every step** (Core, `def:step-regions`(i), (iii),
`def:history`(ii)(c); [WL] `sec:reference-gas`: "the trivial field lie[s] in the support of all its
test functions"). -/
theorem stepTestsPass_one (hκ : 0 < H.κs) (h𝔱 : H.𝔱.TransportsOne) {n : ℕ} (ℓ : Label C n)
    {hk : n < C.k} (σ : ℓ.StepChoice hk) : H.StepTestsPass ℓ σ 1 := by
  rw [StepTestsPass, hS.plaquetteTestProduct_one hκ, hS.deviationTestProduct_one hκ h𝔱]
  exact ⟨one_ne_zero, one_ne_zero⟩

end HistoryTests.MinimiserSetting

end WilsonLoop

end CoreLean
