module

public import CoreLean.WilsonLoop.Core.FluctuationChart
public import CoreLean.WilsonLoop.Core.StepIdentity
public import CoreLean.WilsonLoop.Core.UnitQcLieContinuity

/-!
# The outer weight of a step is continuous on `𝒲`

The outer weight `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` of a step (`HistoryTests.stepOuterWeight`;
Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-weights`(iii), `eq:step-constant`) is a
function of the field `W` on the coarse bonds `𝖼(Ω_{n+1})`.  Its last factor, the factor
`z = ∏_{c ∈ 𝖼'} |det(L q_c)|⁻¹` of the central bonds (`centralFactor`) at the reference field
`V^{ref}_W`, is continuous on the set `𝒲` of the step: `det(L q_c)` is continuous where the loops
of `c` lie strictly inside the ball (`continuousAt_det_unitQcLie`) and does not vanish in a real
invertible average (`IsRealUnitAverage.det_unitQcLie_ne_zero`); a real setting of the coordinates
is both (`IsCoordinateSetting.avgLoopsLtAt`, `IsRealCoordinateSetting.isRealUnitAverage`), and
`V^{ref}_W` is one, continuous in `W ∈ 𝒲` (`IsReferenceFamily`, the hypotheses of
`thm:fluctuation-coordinates`; `thm:background-field`(iii)).  The first factor, the test function
`χ_{n+1}(Ω_{n+1})`, is a product of `χ̄(f_□/ε_{n+1})` (`softProduct`), continuous wherever its
plaquette tests are (`continuousAt_softProduct`, `HistoryTests.continuousAt_regionTest`).  So the
outer weight is continuous on `𝒲` wherever the test function is.  The Core uses this in the proof
of `lem:step-term` ("continuous functions of the data where they are defined").

## Main statements

* `continuousAt_softProduct`, `HistoryTests.continuousAt_regionTest`: a product of soft test
  functions, and the test function `χ_j(X)`, are continuous where their plaquette tests are.
* `continuousAt_centralFactor`: `V ↦ z(V)` is continuous at a configuration whose loops of the
  bonds of `s` lie strictly inside the ball and whose `det(L q_c)` do not vanish;
  `IsRealUnitAverage.continuousAt_centralFactor`,
  `IsRealCoordinateSetting.continuousAt_centralFactor`: in particular at a real invertible
  average, and at a real setting of the coordinates.
* `IsReferenceFamily.continuousOn_centralFactor`: `W ↦ z(V^{ref}_W)` is continuous on `𝒲`.
* `HistoryTests.continuousOn_centralFactor_stepReference`,
  `HistoryTests.continuousOn_stepOuterWeight`: for a step, `W ↦ z(V^{ref}_W)` is continuous on
  `𝒲`, and so is the outer weight wherever the test function is.

## References

* Core `def:step-weights`(iii), `eq:step-constant`, `thm:fluctuation-coordinates`,
  `thm:background-field`(iii), `lem:unit-average-bond`, `prop:unit-linearising`(i), the proof of
  `lem:step-term`; [WL] `def:soft-test-function`.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### Products of soft test functions -/

section SoftProduct

variable {X ι : Type*} [TopologicalSpace X] {κ : ℝ} {t : ℝ≥0∞}

/-- **A product of soft test functions is continuous where its arguments are** ([WL]
`def:soft-test-function`): for `κ > 0` and `t ≠ 0`, `x ↦ ∏_{i ∈ s} χ̄(f_i(x)/t)` is continuous at
`x₀` if every `f_i`, `i ∈ s`, is (`continuous_softChi`). -/
theorem continuousAt_softProduct (hκ : 0 < κ) (ht : t ≠ 0) {f : X → ι → ℝ≥0∞} {s : Finset ι}
    {x₀ : X} (hf : ∀ i ∈ s, ContinuousAt (fun x ↦ f x i) x₀) :
    ContinuousAt (fun x ↦ softProduct κ t (f x) s) x₀ :=
  tendsto_finsetProd s fun i hi ↦
    (continuous_softChi hκ).continuousAt.comp
      ((ENNReal.continuous_div_const t ht).continuousAt.comp (hf i hi))

end SoftProduct

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-- **The test function `χ_j(X)` is continuous where its plaquette tests are** (Core,
`def:soft-test`; [WL] `eq:test-function`): for `κ_s > 0` and `ε_j ≠ 0`, along a family `V` of
gauge fields of `T^{(j)}`, `x ↦ χ_j(X)(V(x))` is continuous at `x₀` if the tests `f_□(V(x))` of the
cubes `□` of `𝗌_j` in `X` are (`continuousAt_softProduct`). -/
theorem continuousAt_regionTest {X : Type*} [TopologicalSpace X] {j : ℕ} {hj : j ≤ C.k}
    (hκ : 0 < H.κs) (hε : H.ε j ≠ 0) {Y : Finset (Site C.size)} {V : X → GField G (C.cellNum j)}
    {x₀ : X}
    (hV : ∀ c ∈ (C.s j hj).inner Y, ContinuousAt (fun x ↦ H.cubeTest.test j hj c (V x)) x₀) :
    ContinuousAt (fun x ↦ H.regionTest j hj Y (V x)) x₀ := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [regionTest_zero]
    exact continuousAt_const
  · simp only [H.regionTest_of_ne_zero hj0, CubeTestParams.testProduct_eq_softProduct]
    exact continuousAt_softProduct hκ hε hV

end HistoryTests

/-! ### The factor of the central bonds -/

section CentralFactor

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-- **The factor of the central bonds is continuous** (Core, `eq:step-constant`,
`def:step-weights`(iii)): `V ↦ z(V) = ∏_{c ∈ s} |det(L q_c)|⁻¹` is continuous at a configuration
`V₀` whose loops of the bonds of `s` lie strictly inside the ball of radius `r ≤ 1` and whose
determinants `det(L q_c)` on `𝔤`, `c ∈ s`, do not vanish (`continuousAt_det_unitQcLie`). -/
theorem continuousAt_centralFactor (hL : Odd L) (hr : r ≤ 1) {V₀ : Config N (L * m)}
    {s : Finset (Fin 4 × Site m)} (hloops : ∀ c ∈ s, V₀.AvgLoopsLtAt r L c.1 c.2)
    (hdet : ∀ c ∈ s, LinearMap.det (unitQcLie hG r L V₀ c) ≠ 0) :
    ContinuousAt (fun V ↦ centralFactor hG r L V s) V₀ :=
  tendsto_finsetProd s fun c hc ↦
    ((continuousAt_det_unitQcLie hG hL hr (hloops c hc)).abs).inv₀ (abs_ne_zero.2 (hdet c hc))

/-- **The factor of the central bonds is continuous at a real invertible average** whose loops of
the bonds of `s` lie strictly inside the ball (`continuousAt_centralFactor`,
`IsRealUnitAverage.det_unitQcLie_ne_zero`). -/
theorem IsRealUnitAverage.continuousAt_centralFactor {V₀ : Config N (L * m)}
    {s : Finset (Fin 4 × Site m)} (hV : IsRealUnitAverage G r L V₀ s) (hL : Odd L) (hr : r ≤ 1)
    (hloops : ∀ c ∈ s, V₀.AvgLoopsLtAt r L c.1 c.2) :
    ContinuousAt (fun V ↦ centralFactor hG r L V s) V₀ :=
  WilsonLoop.continuousAt_centralFactor hG hL hr hloops fun _ hc ↦ hV.det_unitQcLie_ne_zero hG hc

/-- **The factor of the central bonds is continuous at a real setting of the coordinates** (Core,
`def:coordinate-setting`, `prop:unit-linearising`(i)): its loops of the bonds of `𝖼'` lie strictly
inside the ball (`IsCoordinateSetting.avgLoopsLtAt`), and its average is real and invertible there
(`IsRealCoordinateSetting.isRealUnitAverage`). -/
theorem IsRealCoordinateSetting.continuousAt_centralFactor (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {S : CoordinateSets L m} {F V₀ : Config N (L * m)}
    (hS : IsRealCoordinateSetting G r S F V₀) :
    ContinuousAt (fun V ↦ centralFactor hG r L V S.coarse) V₀ :=
  (hS.isRealUnitAverage hG hr hL hm).continuousAt_centralFactor hG hL hr.lt_one.le
    fun _ hc ↦ hS.toIsCoordinateSetting.avgLoopsLtAt hr hL hm hc

/-- **The factor of the central bonds at the reference field is continuous on `𝒲`** (Core,
`thm:fluctuation-coordinates`, `eq:step-constant`): for a reference family, `W ↦ z(V^{ref}_W)` is
continuous on `𝒲`, since `V^{ref}_W` is (`IsReferenceFamily.continuousOn`) and, a gauge field,
forms a real setting of the coordinates (`IsRealCoordinateSetting.of_gField`,
`IsRealCoordinateSetting.continuousAt_centralFactor`). -/
theorem IsReferenceFamily.continuousOn_centralFactor [CompactSpace G.carrier]
    {hr : G.IsLogRadius r} (hL : Odd L) (hm : 2 ≤ m) {S : CoordinateSets L m}
    {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
    {Vref : (S.coarse → G.carrier) → GField G (L * m)} (h : IsReferenceFamily hr S F 𝒲 Vref) :
    ContinuousOn (fun W ↦ centralFactor hG r L (Vref W).toConfig S.coarse) 𝒲 := fun W hW ↦
  ContinuousAt.comp_continuousWithinAt (f := fun W ↦ (Vref W).toConfig)
    ((IsRealCoordinateSetting.of_gField (h.isCoordinateSetting W hW)).continuousAt_centralFactor
      hG hr hL hm)
    (GField.continuous_toConfig.comp_continuousOn h.continuousOn W hW)

end CentralFactor

/-! ### The outer weight of a step -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales} {ε : ℝ}
  {Vo : GField G (C.cellNum n)}

/-- **The factor `z^{(n)}` of a step is continuous on `𝒲`** (Core, `eq:step-constant`,
`thm:fluctuation-coordinates`, the case of a step): where the case of a step holds
(`IsStepReferenceFamily`), `W ↦ z(V^{ref}_W)` is continuous on `𝒲`
(`IsReferenceFamily.continuousOn_centralFactor`). -/
theorem continuousOn_centralFactor_stepReference
    (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo) :
    ContinuousOn (fun w ↦ centralFactor H.cubeTest.hG H.cubeTest.r C.L
      (H.stepReference ℓ hLR Ω W V w Vo).toConfig (ℓ.stepCoordinateSets hLR Ω).coarse)
      (H.stepRegularSet ℓ hLR Ω W V ε Vo) :=
  hfam.continuousOn_centralFactor H.cubeTest.hG C.odd_L
    (by have := C.three_le_cellNum_succ hk; omega)

/-- **The outer weight of a step is continuous on `𝒲` where the test function is** (Core,
`def:step-weights`(iii), `eq:step-constant`, the proof of `lem:step-term`): where the case of a step
holds, `W ↦ χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` is continuous on `𝒲` if
`W ↦ χ_{n+1}(Ω_{n+1})(W, M(V^{out}_n))` is: the constant `e^{E₀}` does not depend on `W`, and
`z^{(n)}` is continuous on `𝒲` (`continuousOn_centralFactor_stepReference`). -/
theorem continuousOn_stepOuterWeight (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo) (g : ℝ)
    (htest : ContinuousOn (fun w ↦ H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ hLR Ω w Vo)) (H.stepRegularSet ℓ hLR Ω W V ε Vo)) :
    ContinuousOn (fun w ↦ H.stepOuterWeight ℓ hLR Ω W V g w Vo)
      (H.stepRegularSet ℓ hLR Ω W V ε Vo) :=
  (htest.mul continuousOn_const).mul (H.continuousOn_centralFactor_stepReference hfam)

end HistoryTests

end CoreLean.WilsonLoop
