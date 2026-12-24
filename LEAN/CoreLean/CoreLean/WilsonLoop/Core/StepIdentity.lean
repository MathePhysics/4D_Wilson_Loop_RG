module

public import CoreLean.WilsonLoop.Core.PairMeanTransports
public import CoreLean.WilsonLoop.Core.StepFieldMeasurability
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The identity of the step — `thm:step-identity`, `eq:step-identity`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:step-identity`) states what the step to
the order `n + 1` does to the integrand of a term of the order `n`: for a bounded Borel function
`Φ` of the gauge fields `V_n`, invariant under the gauge transformations in the blocks of the
points of `T^{(n+1)}` off `Z'^{∼5}_n`, and a bounded Borel function `f` of the gauge fields of
`T^{(n+1)}`,

`∫ f(M(V_n)) χ_n(Ω_n) Φ(V_n) dV_n
  = Σ_{Ω_{n+1}} Σ_𝖱 ∫∫ f χ_{n+1}(Ω_{n+1}) ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{E₀} z^{(n)}
      ∫ χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}
        (𝒥 / 𝒥|_{A=0}) Φ(V_n) dA dW dV^{out}_n`,

where on the right `V_n` is the field `eq:step-field` (`Core/StepField.lean`).  This file defines
the factors and the terms of the right side, the hypotheses, and states the theorem; its proof is
the subject of the files which follow.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.stepOuterWeight`, `stepOuterFactor`, `stepFieldWeight`,
  `stepFluctWeight`, `stepJacobianRatio`, `stepFluctFactor`: the factors on the right of
  `eq:step-identity`; `stepFluctIntegrand`,
  `stepIntegrand`, `stepTerm`: the integrands and the term of `(Ω_{n+1}, 𝖱)`.
* `CoreLean.WilsonLoop.HistoryTests.StepIdentityHyp`: the hypotheses of the theorem on the
  parameters, which extend those of the scale of the fluctuation (`FluctuationScaleHyp`).
* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting`: the setting of the theorem: the setting
  of `thm:minimiser` and the numbers of `lem:old-tests`, the parameters, the supports of the new
  sequences, the data of the label and the fixed field, with the case of a step of
  `thm:fluctuation-coordinates`; `StepIdentitySetting.support`: the support of the sequence of a
  choice, that of its region.

## Main statements

* `HistoryTests.stepFluctWeight_mem_Icc`, `stepFieldWeight_nonneg`, `stepOuterWeight_nonneg`:
  bounds of the weights.
* `HistoryTests.measurable_stepFieldWeight`, `measurable_stepFluctWeight`: the weights are Borel;
  `measurable_stepOuterWeight_domRestrict`, `measurable_stepOuterFactor_domRestrict`,
  `measurable_stepJacobianRatio_domRestrict`: the
  factors `χ_{n+1} e^{E₀} z^{(n)}` and `𝒥 / 𝒥|_{A=0}` are Borel on the domains `T₂` and `T₃` of
  the integrals; `aestronglyMeasurable_stepFluctIntegrand_comp`,
  `aestronglyMeasurable_stepIntegrand_comp`: so are the integrands over `A` and over `W`, along
  any Borel map into `T₃` and `T₂`;
  `aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp`: the same with a Borel
  weight of `A` in the integral over `A`.
* `HistoryTests.StepIdentitySetting.aestronglyMeasurable_fluctIntegrand_comp`,
  `.aestronglyMeasurable_integrand_comp`: the same in the setting, on its domains `outerDomain`
  and `domain`.
* `HistoryTests.StepIdentitySetting.aestronglyMeasurable_stepFluctIntegrand`,
  `.aestronglyMeasurable_stepIntegrand`, `.aestronglyMeasurable_stepIntegrand_prod`: the
  integrands are measurable on the domains of the integrals.
* `HistoryTests.integral_labelTest_eq_sum_step`: **`thm:step-identity`** (`sorry`).

## Implementation notes

* **The factors under the integral over `A`.**  The field `V_n` on the right is `eq:step-field`,
  which depends on `A`, and `ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})` are functions of `V_n`; so
  they are factors of `stepFieldWeight`, under the integral over `A`, although the Core writes them
  before it.  `χ_n(Ω_n \ Ω^∼_{n+1})` is a function of `V^{out}_n`, and `ζ(Ω^c_{n+1})` does not
  depend on the inner fluctuation `A^in` of `def:step-operation` for `Λ ⊆ Ω^{∼-1}_{n+1}`; the
  weight of the gauge fixing stays under the integral over `A^in`
  (`HistoryTests.stepFieldWeight_stepField_innerOuterFluct`, `Core/StepFieldLocality.lean`).  The
  integral over `W` is over `𝒲`, as in the Core's proof (and in `integral_eq_integral_fluctCoord`);
  the field `V^{(n)}_W` of the Core is defined there only.
* **The test functions of the order `n`.**  `χ_n(Ω_n)` and `χ_n(Ω_n \ Ω^∼_{n+1})` are those of
  `def:density`: they omit the cubes of `𝗌_n` in the sets `Y^{∼-6}` of the relic regions `(Y, n)`
  of the label (`labelTest`, `Label.densityTestRegion`).  These cubes lie in `Ω_n \ Ω^∼_{n+1}`
  (`Label.densityTestRegion_inter_unionSites_enlarge_newΩ`), as the Core's proof uses ("every
  cube of `𝗌_n` in `Λ_n`, which lies in no relic region"), so that the Core's split
  `χ_n(Ω_n) = χ_n(Ω_n \ Ω^∼_{n+1}) χ_n(Ω^∼_{n+1})` holds
  (`HistoryTests.labelTest_eq_regionTest_sdiff_mul_regionTest`).
* **The setting of `thm:minimiser`.**  The deviation tests (in `ζ` and `χ'_n`) and the field
  `V^{(n)}_W` read minimisers, which are chosen; they are Borel functions of the fields in the
  setting of `thm:minimiser` (`MinimiserSetting`), in which the Core states `lem:old-tests` and
  the theorem.  Without it the integrals on the right could be junk.  The numbers of
  `lem:old-tests` are those of `MinimiserConstants.IsOldTestsConstants`, whose conclusion holds in
  the setting (`MinimiserSetting.holds`).
* **Measurability.**  The Core leaves the measurability of the integrands implicit; here it is
  proved on the domains of the integrals, `T₂ = {(V^{out}_n, W) | W ∈ 𝒲(V^{out}_n)}`
  (`stepOuterDomain`) and `T₃ = T₂ × {g_n ‖A‖_∞ ≤ a}` (`stepDomain`), from the setting
  alone.  The deviation
  tests, `ζ` and `V^{(n)}_W` are Borel in the setting of `thm:minimiser`
  (`MinimiserSetting.measurable_deviationTestProduct`, `measurable_stepEvaluationFieldAt`), hence
  so is `V^{ref}_W` in `(V^{out}_n, W)`.  The coordinates `Ψ` and the Jacobian `𝒥` are continuous
  jointly in the reference field and `B̃` on their domain (`continuousOn_fluctCoord_prod`,
  `continuousOn_fluctJacobian`): `𝒥` is read through the chart,
  `𝒥 = ∏ σ(B̃) / ∏ |det L q_c(Ψ)|` (`IsCoordinateSetting.fluctJacobian_eq_div`), so no
  derivative of `B ↦ h_W D̃_W(B)` has to be measured.  Composed with the Borel map
  `((V^{out}_n, W), A) ↦ (V^{ref}_W, g_n A)`, which sends `T₃` into that domain, they are Borel on
  `T₃` (`Core/StepFieldMeasurability.lean`), and so are the integrands.  Off the domains the
  integrands read the coordinates at junk values; the statements restrict the measures to the
  domains, or carry the indicator of `𝒲`.
* **The hypotheses.**  `StepIdentityHyp` carries the conditions on the numbers.  The condition
  `(1 + κ_s) ε_n ≤ min {c₂, ϱ_G/(800 √N L²)}` is
  `2 (1 + κ_s) ε_n ≤ min {2 c₂, (2^{12} √N L²)⁻¹}` (`meanTransportConst`), the number with which
  `prop:regular-averages`(ii) and `lem:moved-transports`(iii) are proved here; the Core's
  condition implies it, since `ϱ_G ≤ 1/32`.  The theorem asks the hypotheses of `lem:old-tests`
  "for the parameters".  The where-clause of the lemma on `ε̂` and the support `W`
  (`Ω^∼_{n+1} ⊆ W`, `ε_n ≤ ε̂ ≤ c₈`, `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`) is read as on the
  parameters, as the Core's proof ("by the hypothesis on the parameters"), `prop:boundary-change`
  and `lem:step-term` read it; with the rule `𝔱 = m`, a sentence of its own in the lemma, these are
  `OldTestsParams`, a field of the setting at every choice of the step (`oldTestsParams`).  The
  reading which attaches the where-clause to the hypothesis on the regularity differs from this
  one only if `χ_n(Ω_n) Φ` vanishes at every field (ledger #646).  The hypothesis on the regularity
  of the data is the Core's, at the fields where `χ_n(Ω_n) Φ ≠ 0`.  At
  the passage to `χ'_n(S_{n+1})` the Core applies `lem:old-tests`(iii) where that regularity may
  fail; its proof uses only the regularity of the layers below `n` and of the layer `n` of the new
  sequence, which the step's `W ∈ 𝒲` gives (the Core says so in the proof of `lem:step-term`), so
  the passage is expected to hold as written.

## References

* Core, `thm:step-identity` and its proof, `def:step-weights`, `def:step-regions`,
  `def:step-setting`, `thm:fluctuation-coordinates`, `lem:old-tests`, `thm:minimiser`,
  `def:density`(iv).
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Terms

variable (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) (W : Finset (Site C.size))
  (V : Data G C.toScales)

/-! ### The factors of the right side -/

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀^{(n)}(Ω_{n+1})} z^{(n)}`** of `eq:step-identity` (Core,
`def:step-weights`(iii), `eq:step-constant`): the test function of the order `n + 1` of
`Ω_{n+1}` (`regionTest`) at the field `(W, M(V^{out}_n))`, the exponential of the constant of the
step (`stepConstant`, with `z_n = z(g_n, ε_n)`) and the factor of the central bonds
(`centralFactor`) at the reference field `V^{ref}_W` (`stepReference`). -/
def stepOuterWeight (g : ℝ) (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : ℝ :=
  H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (H.stepNewField ℓ hLR Ω w Vo) *
    Real.exp (stepConstant H.cubeTest.hG C.toScales n hk g (H.ε n).toReal
      ((C.r (n + 1) hk).unionSites Ω)) *
    centralFactor H.cubeTest.hG H.cubeTest.r C.L (H.stepReference ℓ hLR Ω W V w Vo).toConfig
      (ℓ.stepCoordinateSets hLR Ω).coarse

/-- **The factor `𝒥 / 𝒥|_{A=0}`** of `eq:step-identity`: the Jacobian `𝒥(W, g_n A)` of the
coordinates of the fluctuation (`fluctJacobian`, `eq:jacobian`) at the reference field
`V^{ref}_W` (`stepReference`), divided by its value at `A = 0`. -/
def stepJacobianRatio (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : ℝ :=
  fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
      (H.stepReference ℓ hLR Ω W V w Vo).toConfig (H.stepScaledFluct ℓ hLR Ω g A) /
    fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
      (H.stepReference ℓ hLR Ω W V w Vo).toConfig 0

/-- **The factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}`** of
`eq:step-identity` (Core, `def:step-weights`(i), `eq:gauge-fixing-function`), for a set `Ω` of
cubes of `𝗋_{n+1}`, at a gauge field `V_n` of `T^{(n)}` and a gauge field `V_{n+1}` of
`T^{(n+1)}`: the weight `stepZeta`, the test function of the order `n` of the cubes of `𝗌_n` in
`Ω_n \ Ω^∼_{n+1}` which lie in none of the sets `Y^{∼-6}` of the relic regions `(Y, n)` of the label
(`regionTest` on `Label.densityTestRegion \ Ω^∼_{n+1}`; `χ_n` with the convention of
`def:density`, as in `labelTest`), and the weight of the gauge fixing at the points `Γ_{n+1}` of
`T^{(n+1)}` in `Ω_{n+1}`.  For a region `Ω_{n+1}` of the step the cubes of the sets `Y^{∼-6}` lie
in `Ω_n \ Ω^∼_{n+1}` (`Label.densityTestRegion_inter_unionSites_enlarge_newΩ`), and `χ_n(Ω_n)`
is the product of the factor `χ_n(Ω_n \ Ω^∼_{n+1})` of this weight and of the test function
`χ_n(Ω^∼_{n+1})` of the cubes of `𝗌_n` in `Ω^∼_{n+1}`
(`HistoryTests.labelTest_eq_regionTest_sdiff_mul_regionTest`). -/
def stepFieldWeight (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) (Vn : GField G (C.cellNum n))
    (Vn' : GField G (C.cellNum (n + 1))) : ℝ :=
  H.stepZeta ℓ hk g Ω Vn Vn' *
    H.regionTest n hk.le (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge Ω)) Vn *
    Real.exp (-(1 / g ^ 2) * H.𝔱.gaugeFixingFunction n hk
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) Vn)

variable {ℓ} in
/-- **The factors `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1})`** of `eq:step-identity`
(Core, `def:step-weights`(ii), `eq:new-s`), for a set `Ω` of cubes of `𝗋_{n+1}`, a set `𝖱` of
cubes of `𝗌_{n+1}`, the magnitudes `a(b) = g_n ‖A(b)‖` of the fluctuation and a gauge field `V_n`
of `T^{(n)}`: `fluctPassProduct`, `fluctFailProduct` with the threshold `ϑ_n`, and the tests of
the deviation (`deviationTestProduct`) on `S_{n+1} = (Ω_{n+1} \ Ω^{∼-1}_{n+1}) ∪ 𝖱`, the set
`Label.StepChoice.newS` of a choice with the region and the set `𝖱`
(`Label.StepChoice.newS_setR`).  These are the factors of the left side of
`eq:boundary-change-identity` (`BoundaryChangeConstants.Holds.integral_eq`). -/
def stepFluctWeight (Ω : Finset (C.r (n + 1) hk).Idx) (R : Finset (C.s (n + 1) hk).Idx)
    (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞) (Vn : GField G (C.cellNum n)) : ℝ :=
  fluctPassProduct hk (H.ϑ n) a (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (shrink 1 Ω) \ R) *
    fluctFailProduct hk (H.ϑ n) a R *
    H.deviationTestProduct n hk
      ((C.r (n + 1) hk).unionSites (Ω \ shrink 1 Ω) ∪ (C.s (n + 1) hk).unionSites R) Vn

/-! ### Bounds of the weights -/

variable {H ℓ} in
/-- The factors `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1})` take their values in
`[0, 1]`. -/
theorem stepFluctWeight_mem_Icc (Ω : Finset (C.r (n + 1) hk).Idx)
    (R : Finset (C.s (n + 1) hk).Idx) (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞)
    (Vn : GField G (C.cellNum n)) : H.stepFluctWeight Ω R a Vn ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := fluctPassProduct_mem_Icc (H.ϑ n) a
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (shrink 1 Ω) \ R)
  have h₂ := fluctFailProduct_mem_Icc (H.ϑ n) a R
  have h₃ := H.deviationTestProduct_mem_Icc n hk
    ((C.r (n + 1) hk).unionSites (Ω \ shrink 1 Ω) ∪ (C.s (n + 1) hk).unionSites R) Vn
  exact unitInterval.mul_mem (unitInterval.mul_mem h₁ h₂) h₃

variable {H} in
/-- The factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}` are
nonnegative. -/
theorem stepFieldWeight_nonneg (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ)
    (Vn : GField G (C.cellNum n)) (Vn' : GField G (C.cellNum (n + 1))) :
    0 ≤ H.stepFieldWeight ℓ Ω g Vn Vn' :=
  mul_nonneg (mul_nonneg (H.stepZeta_nonneg ℓ hk g Ω Vn Vn') (H.regionTest_mem_Icc ..).1)
    (Real.exp_pos _).le

variable {H} in
/-- The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are nonnegative: the test lies in `[0, 1]` and
`z^{(n)} ≥ 0` (`centralFactor_nonneg`). -/
theorem stepOuterWeight_nonneg (g : ℝ) (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : 0 ≤ H.stepOuterWeight ℓ hLR Ω W V g w Vo :=
  mul_nonneg (mul_nonneg (H.regionTest_mem_Icc ..).1 (Real.exp_pos _).le)
    (centralFactor_nonneg _ _)

/-! ### The integrands and the terms -/

/-- **The factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} (𝒥 / 𝒥|_{A=0})
Φ(V_n)`** of the integrand over `A` on the right of `eq:step-identity`: `stepFieldWeight`,
`stepJacobianRatio` and `Φ` at the field `eq:step-field` (`stepField`) and the field
`(W, M(V^{out}_n))` (`stepNewField`).  These are the factors other than the tests of the
fluctuation and of the deviation: the function `F` of `eq:boundary-change-identity`. -/
def stepFluctFactor (g : ℝ) (Φ : GField G (C.cellNum n) → E)
    (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : E :=
  (H.stepFieldWeight ℓ Ω g (H.stepField ℓ hLR Ω W V g A w Vo) (H.stepNewField ℓ hLR Ω w Vo) *
      H.stepJacobianRatio ℓ hLR Ω W V g A w Vo) •
    Φ (H.stepField ℓ hLR Ω W V g A w Vo)

/-- **The integrand of the integral over `A`** on the right of `eq:step-identity`, at a
fluctuation `A` on `𝖻^*(Ω_{n+1})`, a field `w = W` on `𝖼(Ω_{n+1})` and a field `V^{out}_n`:
`stepFluctWeight` (at the magnitudes `g_n ‖A‖` of the fluctuation read on the bonds of `T^{(n)}`
and the field `eq:step-field`) times `stepFluctFactor`. -/
def stepFluctIntegrand (g : ℝ) (R : Finset (C.s (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → E) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : E :=
  H.stepFluctWeight Ω R (fluctMagnitude g (ℓ.regionFluct Ω A))
      (H.stepField ℓ hLR Ω W V g A w Vo) •
    H.stepFluctFactor ℓ hLR Ω W V g Φ A w Vo

/-- **The outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`** of the integrand of the integrals
over `W` and `V^{out}_n` on the right of `eq:step-identity` (Core, `thm:step-identity`,
`lem:step-term`): `f` at the field `(W, M(V^{out}_n))` of `T^{(n+1)}` (`stepNewField`) times
`χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` (`stepOuterWeight`). -/
def stepOuterFactor (g : ℝ) (f : GField G (C.cellNum (n + 1)) → ℝ)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : ℝ :=
  f (H.stepNewField ℓ hLR Ω w Vo) * H.stepOuterWeight ℓ hLR Ω W V g w Vo

/-- **The integrand of the integrals over `W` and `V^{out}_n`** on the right of
`eq:step-identity`: `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` (`stepOuterFactor`) times the integral of
`stepFluctIntegrand` over the fluctuations `A` on `𝖻^*(Ω_{n+1})` with `g_n ‖A‖_∞ ≤ a`
(`fluctDomain`; the Core: `a = (π/2) C₁₂ ε_n`), with the product Lebesgue measure. -/
def stepIntegrand (g a : ℝ) (R : Finset (C.s (n + 1) hk).Idx)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : E :=
  H.stepOuterFactor ℓ hLR Ω W V g f w Vo •
    ∫ A in fluctDomain H.cubeTest.hG g a, H.stepFluctIntegrand ℓ hLR Ω W V g R Φ A w Vo

/-- **The term of `(Ω_{n+1}, 𝖱)` on the right of `eq:step-identity`** (Core,
`thm:step-identity`), for a region `Ω_{n+1}` and a set `𝖱` of cubes of `𝗌_{n+1}`: the integral of
`stepIntegrand` over the fields `V^{out}_n` on the Haar distributed bonds of the label with no end
in `Ω_{n+1}` (`Label.stepOutBonds`), continued by the fixed field `F`, and over the fields
`W ∈ 𝒲` on `𝖼(Ω_{n+1})` (`stepRegularSet`), with the products of the Haar measures. -/
def stepTerm (F : GField G (C.cellNum n)) (ε g a : ℝ) (R : Finset (C.s (n + 1) hk).Idx)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Φ : GField G (C.cellNum n) → E) : E :=
  ∫ Vout : ℓ.stepOutBonds Ω → G.carrier,
    ∫ w in H.stepRegularSet ℓ hLR Ω W V ε (GField.glue (ℓ.stepOutBonds Ω) Vout F),
      H.stepIntegrand ℓ hLR Ω W V g a R f Φ w (GField.glue (ℓ.stepOutBonds Ω) Vout F)
      ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G)

end Terms

/-! ### The measurability of the factors and of the integrand over `A` -/

section Measurability

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- **The factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}` are a Borel
function of `(V_n, V_{n+1})`** (Core, `def:step-weights`(i) for `ζ`, `def:density` for `χ_n`,
`eq:gauge-fixing-function` for `𝐆`), in the setting of `thm:minimiser`:
`MinimiserSetting.measurable_stepZeta`, `measurable_regionTest`,
`TransportRule.measurable_gaugeFixingFunction`. -/
theorem measurable_stepFieldWeight (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) :
    Measurable fun p : GField G (C.cellNum n) × GField G (C.cellNum (n + 1)) ↦
      H.stepFieldWeight ℓ Ω g p.1 p.2 :=
  ((hS.measurable_stepZeta ℓ hk g Ω).mul
    ((H.measurable_regionTest n hk.le _).comp measurable_fst)).mul
    (measurable_const.mul ((H.𝔱.measurable_gaugeFixingFunction n hk _).comp measurable_fst)).exp

/-- **The factors `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1})` are a Borel function of
the magnitudes and of `V_n`** (Core, `def:step-weights`(ii)), in the setting of `thm:minimiser`:
`measurable_fluctPassProduct`, `measurable_fluctFailProduct`,
`MinimiserSetting.measurable_deviationTestProduct`. -/
theorem measurable_stepFluctWeight (Ω : Finset (C.r (n + 1) hk).Idx)
    (R : Finset (C.s (n + 1) hk).Idx) :
    Measurable fun p : (Fin 4 × Site (C.cellNum n) → ℝ≥0∞) × GField G (C.cellNum n) ↦
      H.stepFluctWeight Ω R p.1 p.2 :=
  ((measurable_fluctPassProduct (fun b ↦ (measurable_pi_apply b).comp measurable_fst) _ _).mul
    (measurable_fluctFailProduct (fun b ↦ (measurable_pi_apply b).comp measurable_fst) _ _)).mul
    ((hS.measurable_deviationTestProduct hk _).comp measurable_snd)

variable {ℓ} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk} {V : Data G C.toScales}
  (F : GField G (C.cellNum n)) {heM₁ : K.eM₁ ≤ C.mT + C.k}
  (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) {ε : ℝ}
  (hfam : ∀ Vout : ℓ.stepOutBonds Ω → G.carrier,
    H.IsStepReferenceFamily ℓ hLR Ω W.sites V ε (GField.glue (ℓ.stepOutBonds Ω) Vout F))
include hfam

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are Borel on `T₂`** (Core,
`def:step-weights`(iii), `eq:step-constant`): on the pairs `(V^{out}_n, W)` with `W ∈ 𝒲(V^{out}_n)`
(`stepOuterDomain`), `regionTest` at `(W, M(V^{out}_n))` (`measurable_stepNewField`) and the factor
`z(V^{ref}_W)` of the central bonds (`measurable_centralFactor_stepReference_domRestrict`).  The
Core leaves this measurability implicit. -/
theorem measurable_stepOuterWeight_domRestrict (g : ℝ) :
    Measurable ((H.stepOuterDomain ℓ hLR Ω W.sites V F ε).domRestrict fun p ↦
      H.stepOuterWeight ℓ hLR Ω W.sites V g p.2 (GField.glue (ℓ.stepOutBonds Ω) p.1 F)) := by
  refine Measurable.mul ?_ (measurable_centralFactor_stepReference_domRestrict F hS W hfam)
  exact (((H.measurable_regionTest (n + 1) hk _).comp
    (measurable_stepNewField_glue (H := H) (hLR := hLR) (Ω := Ω) F)).mul measurable_const).comp
      measurable_subtype_coe

/-- **The outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are Borel on `T₂`**, for a Borel
function `f` (Core, `thm:step-identity`; implicit there): `f` at `(W, M(V^{out}_n))`
(`measurable_stepNewField_glue`) and `measurable_stepOuterWeight_domRestrict`. -/
theorem measurable_stepOuterFactor_domRestrict (g : ℝ) {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hf : Measurable f) :
    Measurable ((H.stepOuterDomain ℓ hLR Ω W.sites V F ε).domRestrict fun p ↦
      H.stepOuterFactor ℓ hLR Ω W.sites V g f p.2 (GField.glue (ℓ.stepOutBonds Ω) p.1 F)) :=
  ((hf.comp (measurable_stepNewField_glue (H := H) (hLR := hLR) (Ω := Ω) F)).comp
    measurable_subtype_coe).mul (H.measurable_stepOuterWeight_domRestrict hS F W hfam g)

variable {a₈ : ℝ} (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
    unitFixedRadius H.cubeTest.r C.L) {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈)
include ha₈ hg ha haa₈

/-- **The factor `𝒥 / 𝒥|_{A=0}` of `eq:step-identity` is Borel on `T₃`** (Core, `eq:step-identity`,
`eq:jacobian`): on the triples `((V^{out}_n, W), A)` with `W ∈ 𝒲(V^{out}_n)` and `g_n ‖A‖_∞ ≤ a`
(`stepDomain`), for `0 ≤ a ≤ a_8` with `(2 + 4 L³ C_ul) a_8 ≤ a_7` (the first condition of
`eq:coordinates-constant`), the Jacobian at `(V^{ref}_W, g_n A)` and at `(V^{ref}_W, 0)`
(`measurable_fluctJacobian_stepReference_domRestrict`).  The Core leaves this measurability
implicit. -/
theorem measurable_stepJacobianRatio_domRestrict :
    Measurable ((H.stepDomain ℓ hLR Ω W.sites V F ε g a).domRestrict fun q ↦
      H.stepJacobianRatio ℓ hLR Ω W.sites V g q.2 q.1.2
        (GField.glue (ℓ.stepOutBonds Ω) q.1.1 F)) := by
  have hJ := measurable_fluctJacobian_stepReference_domRestrict F hS W hfam ha₈
  have hκnum : Measurable fun q : ((ℓ.stepOutBonds Ω → G.carrier) ×
      ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦ (q.1, H.stepScaledFluct ℓ hLR Ω g q.2) :=
    measurable_fst.prodMk ((H.continuous_stepScaledFluct ℓ hLR Ω g).measurable.comp measurable_snd)
  have hκden : Measurable fun q : ((ℓ.stepOutBonds Ω → G.carrier) ×
      ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦
          (q.1, (0 : (ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG)) :=
    measurable_fst.prodMk measurable_const
  have hnum := hJ.domRestrict_comp
    (Set.measurable_restrict_apply (H.stepDomain ℓ hLR Ω W.sites V F ε g a) hκnum) fun q hq ↦
    ⟨(mem_stepDomain.1 hq).1,
      (H.norm_lieForm_stepScaledFluct_le ℓ hLR Ω hg ha (mem_stepDomain.1 hq).2).trans haa₈⟩
  have hden := hJ.domRestrict_comp
    (Set.measurable_restrict_apply (H.stepDomain ℓ hLR Ω W.sites V F ε g a) hκden) fun q hq ↦
    ⟨(mem_stepDomain.1 hq).1, by simpa using ha.trans haa₈⟩
  exact (hnum.div hden :)

/-- **The integrand over `A` is a.e.-strongly measurable along any Borel map into `T₃`** (Core,
`thm:step-identity`), for a Borel function `Φ` (with values in any real normed space), in the
setting of `thm:minimiser`, the case of a step of `thm:fluctuation-coordinates` at every
`V^{out}_n`, `0 ≤ g_n` and `0 ≤ a ≤ a_8`, where `a_8` is any number with
`(2 + 4 L³ C_ul) a_8 ≤ a_7` (the first condition of `eq:coordinates-constant`): for a Borel map `φ`
which sends a Borel set `t` into `T₃ = T₂ × {g_n ‖A‖_∞ ≤ a}` (`stepDomain`), the integrand at `φ`
is a.e.-strongly measurable for any measure restricted to `t`.  Its factors are Borel on `T₃`
(`measurable_stepField_domRestrict`,
`measurable_stepFluctWeight`, `measurable_stepFieldWeight`,
`measurable_stepJacobianRatio_domRestrict`).  The inclusion `t = T₃` gives the measurability on
`T₃`, and the slices `(W, A) ↦ ((V^{out}_n, W), A)` and `A ↦ ((V^{out}_n, W), A)` that at a fixed
`V^{out}_n`, or at fixed `V^{out}_n` and `W ∈ 𝒲`.  The Core leaves this measurability
implicit. -/
theorem aestronglyMeasurable_stepFluctIntegrand_comp (R : Finset (C.s (n + 1) hk).Idx)
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {t : Set α} (ht : MeasurableSet t)
    {φ : α → ((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)} (hφ : Measurable φ)
    (hφt : Set.MapsTo φ t (H.stepDomain ℓ hLR Ω W.sites V F ε g a)) :
    AEStronglyMeasurable (fun x ↦ H.stepFluctIntegrand ℓ hLR Ω W.sites V g R Φ (φ x).2 (φ x).1.2
      (GField.glue (ℓ.stepOutBonds Ω) (φ x).1.1 F)) (μ.restrict t) := by
  have hφ' : Measurable (t.domRestrict φ) := Set.measurable_restrict_apply t hφ
  have hval : Measurable (Subtype.val : H.stepDomain ℓ hLR Ω W.sites V F ε g a → _) :=
    measurable_subtype_coe
  have hfield := measurable_stepField_domRestrict F hS W hfam ha₈ hg ha haa₈
  have hnew := (measurable_stepNewField_glue (H := H) (hLR := hLR) (Ω := Ω) F).comp
    (measurable_fst.comp hval)
  have hmag : Measurable fun q : H.stepDomain ℓ hLR Ω W.sites V F ε g a ↦
      fluctMagnitude g (ℓ.regionFluct Ω q.1.2) :=
    measurable_pi_iff.2 fun b ↦ (measurable_fluctMagnitude_fluctOnBonds g b).comp
      (measurable_snd.comp hval)
  -- the real factors, Borel on `T₃`
  have h₁ : Measurable ((H.stepDomain ℓ hLR Ω W.sites V F ε g a).domRestrict fun q ↦
      H.stepFluctWeight Ω R (fluctMagnitude g (ℓ.regionFluct Ω q.2))
        (H.stepField ℓ hLR Ω W.sites V g q.2 q.1.2 (GField.glue (ℓ.stepOutBonds Ω) q.1.1 F))) := by
    exact ((H.measurable_stepFluctWeight hS Ω R).comp (hmag.prodMk hfield) :)
  have h₂ : Measurable ((H.stepDomain ℓ hLR Ω W.sites V F ε g a).domRestrict fun q ↦
      H.stepFieldWeight ℓ Ω g
        (H.stepField ℓ hLR Ω W.sites V g q.2 q.1.2 (GField.glue (ℓ.stepOutBonds Ω) q.1.1 F))
        (H.stepNewField ℓ hLR Ω q.1.2 (GField.glue (ℓ.stepOutBonds Ω) q.1.1 F)) *
      H.stepJacobianRatio ℓ hLR Ω W.sites V g q.2 q.1.2
        (GField.glue (ℓ.stepOutBonds Ω) q.1.1 F)) := by
    exact (((H.measurable_stepFieldWeight ℓ hS Ω g).comp (hfield.prodMk hnew)).mul
      (H.measurable_stepJacobianRatio_domRestrict hS F W hfam ha₈ hg ha haa₈) :)
  -- pulled back along `φ`
  exact ((h₁.aemeasurable_restrict_comp (μ := μ) ht hφ' hφt).aestronglyMeasurable.smul
    ((h₂.aemeasurable_restrict_comp ht hφ' hφt).aestronglyMeasurable.smul
      (hΦ.aestronglyMeasurable.comp_aemeasurable (hfield.aemeasurable_restrict_comp ht hφ' hφt))) :)

/-- **The integrand over `W`, with a Borel weight of the fluctuation in the integral over `A`, is
a.e.-strongly measurable along any Borel map into `T₂`** (Core, `thm:step-identity`), for Borel
functions `f`, `Φ` and `ρ`, under the hypotheses of `aestronglyMeasurable_stepFluctIntegrand_comp`:
for a Borel map `ψ` which sends a Borel set `t` into
`T₂ = {(V^{out}_n, W) | W ∈ 𝒲(V^{out}_n)}` (`stepOuterDomain`),

`x ↦ f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · ∫ ρ(A) · (integrand over A) dA`

at `ψ x` is a.e.-strongly measurable for any s-finite measure restricted to `t`.  The integral over
`A` is that of a function measurable on `t × {g_n ‖A‖_∞ ≤ a}`
(`aestronglyMeasurable_stepFluctIntegrand_comp` along `(x, A) ↦ (ψ x, A)`, times `ρ`;
`AEStronglyMeasurable.setIntegral_prod_right'`), and the factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`
are Borel on `T₂` (`measurable_stepOuterFactor_domRestrict`).  The
weight `ρ = 1` is the integrand of the term (`aestronglyMeasurable_stepIntegrand_comp`); the
indicator `𝟏_Λ` of a region `Λ_{n+1}` gives the term of `Λ_{n+1}` before the change of variables.
The Core leaves this measurability implicit. -/
theorem aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (R : Finset (C.s (n + 1) hk).Idx)
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    {ρ : (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) → ℝ} (hρ : Measurable ρ) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] {t : Set α} (ht : MeasurableSet t)
    {ψ : α → (ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)}
    (hψ : Measurable ψ) (hψt : Set.MapsTo ψ t (H.stepOuterDomain ℓ hLR Ω W.sites V F ε)) :
    AEStronglyMeasurable (fun x ↦
      H.stepOuterFactor ℓ hLR Ω W.sites V g f (ψ x).2 (GField.glue (ℓ.stepOutBonds Ω) (ψ x).1 F) •
        ∫ A in fluctDomain H.cubeTest.hG g a, ρ A •
          H.stepFluctIntegrand ℓ hLR Ω W.sites V g R Φ A (ψ x).2
            (GField.glue (ℓ.stepOutBonds Ω) (ψ x).1 F)) (μ.restrict t) := by
  -- the integral over `A`, along `(x, A) ↦ (ψ x, A)` on `t × {g_n ‖A‖_∞ ≤ a}`
  have hin := AEStronglyMeasurable.setIntegral_prod_right'
    (f := fun p ↦ ρ p.2 • H.stepFluctIntegrand ℓ hLR Ω W.sites V g R Φ p.2 (ψ p.1).2
      (GField.glue (ℓ.stepOutBonds Ω) (ψ p.1).1 F))
    (((hρ.comp measurable_snd).aestronglyMeasurable).smul
      (H.aestronglyMeasurable_stepFluctIntegrand_comp hS F W hfam ha₈ hg ha haa₈ R hΦ
        (μ := μ.prod volume) (ht.prod (measurableSet_fluctDomain _ _))
        (φ := fun p ↦ (ψ p.1, p.2)) ((hψ.comp measurable_fst).prodMk measurable_snd)
        fun _ hp ↦ mem_stepDomain.2 ⟨hψt hp.1, hp.2⟩))
  -- the factors outside it
  have hout := (H.measurable_stepOuterFactor_domRestrict hS F W hfam g
    hf).aemeasurable_restrict_comp (μ := μ) ht (Set.measurable_restrict_apply t hψ) hψt
  exact (hout.aestronglyMeasurable.smul hin :)

/-- **The integrand over `W` is a.e.-strongly measurable along any Borel map into `T₂`** (Core,
`thm:step-identity`), for Borel functions `f` and `Φ`, under the hypotheses of
`aestronglyMeasurable_stepFluctIntegrand_comp`: for a Borel map `ψ` which sends a Borel set `t`
into `T₂ = {(V^{out}_n, W) | W ∈ 𝒲(V^{out}_n)}` (`stepOuterDomain`), the integrand at `ψ` is
a.e.-strongly measurable for any s-finite measure restricted to `t`: the weight `ρ = 1` of
`aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp`.  The slice
`W ↦ (V^{out}_n, W)` on `𝒲(V^{out}_n)` gives the measurability in `W` at a fixed `V^{out}_n`, and
the inclusion of `T₂` the joint measurability.  The Core leaves this measurability implicit. -/
theorem aestronglyMeasurable_stepIntegrand_comp {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hf : Measurable f) (R : Finset (C.s (n + 1) hk).Idx) {Φ : GField G (C.cellNum n) → E}
    (hΦ : StronglyMeasurable Φ) {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {t : Set α} (ht : MeasurableSet t)
    {ψ : α → (ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)}
    (hψ : Measurable ψ) (hψt : Set.MapsTo ψ t (H.stepOuterDomain ℓ hLR Ω W.sites V F ε)) :
    AEStronglyMeasurable (fun x ↦ H.stepIntegrand ℓ hLR Ω W.sites V g a R f Φ (ψ x).2
      (GField.glue (ℓ.stepOutBonds Ω) (ψ x).1 F)) (μ.restrict t) := by
  simpa only [stepIntegrand, one_smul] using
    H.aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp hS F W hfam ha₈ hg ha
      haa₈ hf R hΦ (ρ := fun _ ↦ 1) measurable_const (μ := μ) ht hψ hψt

end Measurability

/-! ### The hypotheses and the setting -/

/-- **The hypotheses of `thm:step-identity` on the parameters** (Core), for the numbers `O` of
`lem:old-tests`, the step to the order `n + 1`, the coupling `g = g_n` and the number `a_8` of
`thm:fluctuation-coordinates`: those on the scale of the fluctuation (`FluctuationScaleHyp`:
`OldTestsNumbers`, `g_n > 0`, `C₁₂ ε_n ≤ a_8/8` and `(2 + 4 L³ C_ul) a_8 ≤ a_7`), `C₁₂ ε_n ≤ r_G`,
and `(1 + κ_s) ε_n ≤ min {c₂, ϱ_G/(800 √N L²)}` in the form
`2 (1 + κ_s) ε_n ≤ min {2 c₂, (2^{12} √N L²)⁻¹}` (`meanTransportConst`), which the Core's
condition implies (see the module docstring). -/
structure StepIdentityHyp [NeZero N] (O : OldTestsConstants) (n : ℕ) (g a₈ : ℝ) : Prop
    extends H.FluctuationScaleHyp O n g a₈ where
  /-- `C₁₂ ε_n ≤ r_G`. -/
  C₁₂_mul_ε_le_radius : ENNReal.ofReal O.C₁₂ * H.ε n ≤ ENNReal.ofReal H.cubeTest.r
  /-- `2 (1 + κ_s) ε_n ≤ min {2 c₂, (2^{12} √N L²)⁻¹}`, the Lean form of
  `(1 + κ_s) ε_n ≤ min {c₂, ϱ_G/(800 √N L²)}`. -/
  two_mul_ε_le : ENNReal.ofReal (2 * (1 + H.κs)) * H.ε n ≤
    ENNReal.ofReal (meanTransportConst G H.cubeTest.r C.L)

variable {r : ℝ} {L : ℕ}

/-- **The setting of `thm:step-identity`** (Core) at a label `ℓ` of the order `n`, for the numbers
`O` of `lem:old-tests` and `K` of `thm:minimiser` with the block size `M_c = L^{eMc}` of the cubes:
the setting of `thm:minimiser` for the tests (`MinimiserSetting`), `O` numbers of `lem:old-tests`
for `K` and `M_c` (`MinimiserConstants.IsOldTestsConstants`), the coupling `g = g_n`, the number
`a_8` of `thm:fluctuation-coordinates` and the hypotheses on them (`StepIdentityHyp`, which give
the separation `27 < 8 L R_{n+1}` of the step, `StepIdentitySetting.hLR`), a support `W Ω_{n+1}`
of the sequence of each region (for the numbers `M₁`, `R₂` of `K`), the data `V` of the label on
the other layers, a field `F` of `T^{(n)}` which carries the fixed fields (`V_n` is `F` off the
Haar distributed bonds), the number `ε̂` with the hypotheses
of `lem:old-tests` on the parameters at every choice of the step (`OldTestsParams`:
`Ω^∼_{n+1} ⊆ W(Ω_{n+1})`, `ε_n ≤ ε̂ ≤ c₈`, `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`, the mean
transports), and the case of a step of `thm:fluctuation-coordinates` (`IsStepReferenceFamily`) at
each region and each field `V^{out}_n`.

The Core's `thm:step-identity` asks the hypotheses of `lem:old-tests` "for the parameters".  The
where-clause of the lemma on `ε̂` and the support is read as on the parameters, as the Core's proof
("by the hypothesis on the parameters", at every term), `prop:boundary-change` ("with the number
`ε̂` of `lem:old-tests` and with its support") and `lem:step-term` read it; the rule `𝔱 = m` is a
sentence of its own in the lemma.  The setting takes them so, at every choice
(`oldTestsParams`), and the theorem keeps the conditional regularity of the data.  The reading
which attaches the where-clause to the hypothesis on the regularity differs from this one only if
`χ_n(Ω_n) Φ` vanishes at every field (ledger #646). -/
structure StepIdentitySetting [NeZero N] (O : OldTestsConstants) (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (ℓ : Label C n) (hk : n < C.k) where
  /-- The setting of `thm:minimiser`. -/
  minimiserSetting : H.MinimiserSetting K hr hG eMc
  /-- `O` are numbers of `lem:old-tests` for `K` and `M_c`. -/
  isOldTestsConstants : K.IsOldTestsConstants hr hG eMc O
  /-- The coupling `g = g_n`. -/
  g : ℝ
  /-- The number `a_8` of `thm:fluctuation-coordinates`. -/
  a₈ : ℝ
  /-- The hypotheses on the parameters. -/
  hyp : H.StepIdentityHyp O n g a₈
  /-- A support of the sequence of each region. -/
  W : ∀ Ω : ℓ.newRegions hk,
    (ℓ.stepSeq hyp.numbers.lt_eight_mul_L_mul_R Ω).Support K.eM₁ minimiserSetting.eM₁_le K.R₂
  /-- The data of the label on the other layers. -/
  V : Data G C.toScales
  /-- The fixed field. -/
  F : GField G (C.cellNum n)
  /-- The number `ε̂`. -/
  ε : ℝ
  /-- The hypotheses of `lem:old-tests` on the parameters at every choice of the step, on the
  support of its region: `Ω^∼_{n+1} ⊆ W`, `ε_n ≤ ε̂ ≤ c₈`, `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`
  and the mean transports. -/
  oldTestsParams : ∀ σ : ℓ.StepChoice hk,
    H.OldTestsParams O ℓ σ hyp.numbers.lt_eight_mul_L_mul_R
      ((W σ.region).congr (ℓ.toDomainSeq_step σ).symm) ε
  /-- The case of a step of `thm:fluctuation-coordinates` at each region and each `V^{out}_n`. -/
  isStepReferenceFamily : ∀ (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
    H.IsStepReferenceFamily ℓ hyp.numbers.lt_eight_mul_L_mul_R Ω (W Ω).sites V ε
      (GField.glue (ℓ.stepOutBonds Ω) Vout F)

namespace StepIdentitySetting

variable {H} [NeZero N] {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {ℓ} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

include T in
/-- **The separation `27 < 8 L R_{n+1}` of the step** in the setting, from `R_{n+1} ≥ 50`
(`OldTestsNumbers.lt_eight_mul_L_mul_R`). -/
theorem hLR : 27 < 8 * C.L * C.R (n + 1) :=
  T.hyp.numbers.lt_eight_mul_L_mul_R

include T in
/-- The conclusion of `lem:old-tests` holds in the setting. -/
theorem holds : O.Holds H K.eM₁ K.R₂ K.B₃ :=
  T.minimiserSetting.holds T.isOldTestsConstants

/-- **The support of the new sequence of a choice**: that of its region, `W(Ω_{n+1})`. -/
def support (σ : ℓ.StepChoice hk) :
    (ℓ.step σ T.hLR).toDomainSeq.Support K.eM₁ T.minimiserSetting.eM₁_le K.R₂ :=
  (T.W σ.region).congr (ℓ.toDomainSeq_step σ).symm

@[simp]
theorem support_sites (σ : ℓ.StepChoice hk) : (T.support σ).sites = (T.W σ.region).sites :=
  rfl

/-- **The hypothesis of `lem:old-tests` on the regularity** at a choice `σ` and a field `V_n`: the
hypotheses on the parameters of the setting (`oldTestsParams`) and the regularity of the data of
the label with `V_n` on the support of the region of `σ`. -/
theorem oldTestsRegular (σ : ℓ.StepChoice hk) {Vn : GField G (C.cellNum n)}
    (h : IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites (Function.update T.V n Vn)
      (H.newDataConstant T.ε)) :
    H.OldTestsRegular O ℓ σ T.hLR Vn T.V (T.support σ) T.ε :=
  ⟨T.oldTestsParams σ, h⟩

/-- The field `V^{out}_n` of a region, continued by the fixed field. -/
abbrev outField (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    GField G (C.cellNum n) :=
  GField.glue (ℓ.stepOutBonds Ω) Vout T.F

/-- The set `𝒲` of a region at a field `V^{out}_n`. -/
abbrev regularSet (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    Set ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) :=
  H.stepRegularSet ℓ T.hLR Ω (T.W Ω).sites T.V T.ε (T.outField Ω Vout)

/-- The integrand of the integral over `A` of the term of `(Ω_{n+1}, 𝖱)`. -/
abbrev fluctIntegrand (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → E) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : E :=
  H.stepFluctIntegrand ℓ T.hLR Ω (T.W Ω).sites T.V T.g R Φ A w Vo

/-- The integrand of the integrals over `W` and `V^{out}_n` of the term of `(Ω_{n+1}, 𝖱)`. -/
abbrev integrand (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) : E :=
  H.stepIntegrand ℓ T.hLR Ω (T.W Ω).sites T.V T.g (H.stepRadius O n) R f Φ w Vo

/-- The outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` of a region at a field `W` and a field
`V^{out}_n` (`stepOuterFactor`). -/
abbrev outerFactor (Ω : ℓ.newRegions hk) (f : GField G (C.cellNum (n + 1)) → ℝ)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) : ℝ :=
  H.stepOuterFactor ℓ T.hLR Ω (T.W Ω).sites T.V T.g f w (T.outField Ω Vout)

/-- The integrand of the integrals over `W` and `V^{out}_n` is the outer factors times the integral
over `A`. -/
theorem integrand_outField (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    T.integrand Ω R f Φ w (T.outField Ω Vout) =
      T.outerFactor Ω f w Vout • ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) :=
  rfl

/-- **The term of `(Ω_{n+1}, 𝖱)`** of `eq:step-identity` in the setting (`stepTerm`, at the radius
`(π/2) C₁₂ ε_n`). -/
abbrev term (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Φ : GField G (C.cellNum n) → E) : E :=
  H.stepTerm ℓ T.hLR Ω (T.W Ω).sites T.V T.F T.ε T.g (H.stepRadius O n) R f Φ

/-! ### The measurability of the integrands -/

/-- The domain `T₂ = {(V^{out}_n, W) | W ∈ 𝒲(V^{out}_n)}` of the integrals over `V^{out}_n` and
`W` of a region (`stepOuterDomain`). -/
abbrev outerDomain (Ω : ℓ.newRegions hk) :
    Set ((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)) :=
  H.stepOuterDomain ℓ T.hLR Ω (T.W Ω).sites T.V T.F T.ε

/-- `T₂` is the set of the pairs `(V^{out}_n, W)` with `W ∈ 𝒲(V^{out}_n)`. -/
theorem mem_outerDomain {Ω : ℓ.newRegions hk}
    {p : (ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)} :
    p ∈ T.outerDomain Ω ↔ p.2 ∈ T.regularSet Ω p.1 :=
  Iff.rfl

/-- `T₂` is a Borel set (`measurableSet_stepOuterDomain`). -/
theorem measurableSet_outerDomain (Ω : ℓ.newRegions hk) : MeasurableSet (T.outerDomain Ω) :=
  H.measurableSet_stepOuterDomain ..

/-- The domain `T₃ = T₂ × {g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n}` of the three integrals of a region
(`stepDomain`). -/
abbrev domain (Ω : ℓ.newRegions hk) :
    Set (((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)) :=
  H.stepDomain ℓ T.hLR Ω (T.W Ω).sites T.V T.F T.ε T.g (H.stepRadius O n)

/-- **The integrand over `A` is a.e.-strongly measurable along any Borel map into `T₃`** in the
setting (`HistoryTests.aestronglyMeasurable_stepFluctIntegrand_comp`, with the hypotheses of the
setting). -/
theorem aestronglyMeasurable_fluctIntegrand_comp {Φ : GField G (C.cellNum n) → E}
    (hΦ : StronglyMeasurable Φ) (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {t : Set α} (ht : MeasurableSet t)
    {φ : α → ((ℓ.stepOutBonds Ω → G.carrier) ×
      ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)}
    (hφ : Measurable φ) (hφt : Set.MapsTo φ t (T.domain Ω)) :
    AEStronglyMeasurable (fun x ↦ T.fluctIntegrand Ω R Φ (φ x).2 (φ x).1.2 (T.outField Ω (φ x).1.1))
      (μ.restrict t) :=
  H.aestronglyMeasurable_stepFluctIntegrand_comp T.minimiserSetting T.F
    (T.W Ω) (T.isStepReferenceFamily Ω) T.hyp.mul_stepRadius_le T.hyp.g_pos.le
    (H.stepRadius_nonneg O n) le_rfl R hΦ ht hφ hφt

/-- **The integrand over `W` is a.e.-strongly measurable along any Borel map into `T₂`** in the
setting (`HistoryTests.aestronglyMeasurable_stepIntegrand_comp`, with the hypotheses of the
setting). -/
theorem aestronglyMeasurable_integrand_comp {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hf : Measurable f) {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {t : Set α} (ht : MeasurableSet t)
    {ψ : α → (ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)}
    (hψ : Measurable ψ) (hψt : Set.MapsTo ψ t (T.outerDomain Ω)) :
    AEStronglyMeasurable (fun x ↦ T.integrand Ω R f Φ (ψ x).2 (T.outField Ω (ψ x).1))
      (μ.restrict t) :=
  H.aestronglyMeasurable_stepIntegrand_comp T.minimiserSetting T.F (T.W Ω)
    (T.isStepReferenceFamily Ω) T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n)
    le_rfl hf R hΦ ht hψ hψt

/-- **The outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are Borel on `T₂`** in the setting, for
a Borel function `f` (`HistoryTests.measurable_stepOuterFactor_domRestrict`). -/
theorem measurable_outerFactor_domRestrict {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hf : Measurable f) (Ω : ℓ.newRegions hk) :
    Measurable ((T.outerDomain Ω).domRestrict fun p ↦ T.outerFactor Ω f p.2 p.1) :=
  H.measurable_stepOuterFactor_domRestrict T.minimiserSetting T.F (T.W Ω)
    (T.isStepReferenceFamily Ω) T.g hf

/-- **The integrand of the integral over `A` is measurable on its domain** (Core, implicit in
`thm:step-identity`), at a field `W ∈ 𝒲` and a field `V^{out}_n`, for a Borel function `Φ`: the
slice `A ↦ ((V^{out}_n, W), A)` of `aestronglyMeasurable_fluctIntegrand_comp`.  The field
`eq:step-field` and the Jacobians are Borel on the domain through the chart
(`measurable_stepField_domRestrict`, `measurable_stepJacobianRatio_domRestrict`), and the weights
are Borel functions of the field (`measurable_stepFluctWeight`, `measurable_stepFieldWeight`). -/
theorem aestronglyMeasurable_stepFluctIntegrand {Φ : GField G (C.cellNum n) → E}
    (hΦ : StronglyMeasurable Φ) (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    AEStronglyMeasurable (fun A ↦ T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout))
      (volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))) :=
  T.aestronglyMeasurable_fluctIntegrand_comp hΦ Ω R (measurableSet_fluctDomain _ _)
    (φ := fun A ↦ ((Vout, w), A)) (measurable_const.prodMk measurable_id)
    fun _ hA ↦ mem_stepDomain.2 ⟨T.mem_outerDomain.2 hw, hA⟩

/-- **The integrand of the integral over `W` is measurable on `𝒲`**, at a field `V^{out}_n`, for
Borel functions `f` and `Φ`: the slice `W ↦ (V^{out}_n, W)` of
`aestronglyMeasurable_integrand_comp`, on `𝒲(V^{out}_n)`. -/
theorem aestronglyMeasurable_stepIntegrand {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hf : Measurable f) {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    AEStronglyMeasurable (fun w ↦ T.integrand Ω R f Φ w (T.outField Ω Vout))
      ((Measure.pi fun _ ↦ haar G).restrict (T.regularSet Ω Vout)) :=
  T.aestronglyMeasurable_integrand_comp hf hΦ Ω R
    (IsReferenceFamily.measurableSet (T.isStepReferenceFamily Ω Vout))
    (ψ := fun w ↦ (Vout, w)) (measurable_const.prodMk measurable_id)
    fun _ hw ↦ T.mem_outerDomain.2 hw

/-- **The integrand of the term of `(Ω_{n+1}, 𝖱)` is jointly measurable in `(V^{out}_n, W)`** on
the pairs with `W ∈ 𝒲(V^{out}_n)` (`measurableSet_stepRegularSet`), for Borel functions `f` and
`Φ`: the measurability which takes the sum over the sets `𝖱` out of the integrals over `V^{out}_n`
and `W` in the proof of the Core.  The indicator of `𝒲(V^{out}_n)` is that of the Borel set `T₂`
(`outerDomain`), on which the integrand is measurable (`aestronglyMeasurable_integrand_comp`); this
rests on the measurability of `V^{(n)}_W` in `(W, V^{out}_n)` (`measurable_stepReference`, in the
setting of `thm:minimiser`). -/
theorem aestronglyMeasurable_stepIntegrand_prod {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hf : Measurable f) {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) :
    AEStronglyMeasurable
      (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
          ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ↦
        (T.regularSet Ω p.1).indicator (fun w ↦ T.integrand Ω R f Φ w (T.outField Ω p.1)) p.2)
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) := by
  -- the indicator of `𝒲(V^{out}_n)` at `W` is that of `T₂` at `(V^{out}_n, W)`
  have heq : (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
      ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ↦
        (T.regularSet Ω p.1).indicator (fun w ↦ T.integrand Ω R f Φ w (T.outField Ω p.1)) p.2) =
      (T.outerDomain Ω).indicator fun p ↦ T.integrand Ω R f Φ p.2 (T.outField Ω p.1) := by
    ext p
    by_cases hp : p ∈ T.outerDomain Ω
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (T.mem_outerDomain.1 hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt T.mem_outerDomain.2 hp)]
  rw [heq, aestronglyMeasurable_indicator_iff (T.measurableSet_outerDomain Ω)]
  exact T.aestronglyMeasurable_integrand_comp hf hΦ Ω R (T.measurableSet_outerDomain Ω)
    (ψ := fun p ↦ p) measurable_id' fun _ hp ↦ hp

end StepIdentitySetting

/-! ### The theorem -/

variable {H} in
/-- **The identity of the step** (Core, `thm:step-identity`, `eq:step-identity`).  In the setting
of the theorem (`StepIdentitySetting`: the setting of `thm:minimiser`, the numbers of
`lem:old-tests`, the hypotheses on the parameters, the supports of the new sequences, the data of
the label, the fixed field `F`, and the case of a step of `thm:fluctuation-coordinates`), let `Φ`
be a bounded Borel function of the gauge fields of `T^{(n)}`, with values in a real normed space,
invariant under the gauge transformations of `Label.IsStepGaugeInvariant` on the extensions of `F`
into the Haar distributed bonds, such that at every field `V_n` at which `χ_n(Ω_n) Φ(V_n) ≠ 0` the
data of the label with `V_n` satisfy the hypothesis of `lem:old-tests` on their regularity (they
are regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` on the support of the region of every
choice of the step; with the hypotheses on the parameters of the setting, this is
`OldTestsRegular`, `StepIdentitySetting.oldTestsRegular`), and `f` a bounded Borel function of the
gauge fields of `T^{(n+1)}`.  Then

`∫ f(M(V_n)) χ_n(Ω_n) Φ(V_n) dV_n = Σ_{Ω_{n+1}} Σ_𝖱 stepTerm`,

with `χ_n(Ω_n)` and the factor `χ_n(Ω_n \ Ω^∼_{n+1})` below both with the convention of
`def:density` (`Label.densityTestRegion`: the cubes of `𝗌_n` in the sets `Y^{∼-6}` of the relic
regions `(Y, n)` are omitted),

the sums over the regions `Label.newRegions` and over the sets `𝖱` of cubes of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}`, the term (`StepIdentitySetting.term`) being the integral over `V^{out}_n`,
`W ∈ 𝒲` and the fluctuations `A` on `𝖻^*(Ω_{n+1})` with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of

`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) ·
  ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} · (𝒥 / 𝒥|_{A=0}) Φ(V_n)`

at the field `V_n` of `eq:step-field` (`stepField`).

The proof (Core) inserts the decompositions of unity of the plaquette tests, the gauge fixing and
the decomposition of the deviation tests, groups the terms by the region, removes the old test
functions by `lem:old-tests`(i), changes the variables on `𝖻(Ω_{n+1})`
(`integral_eq_integral_fluctCoord`), and inserts the decomposition of the tests of the
fluctuation with `lem:old-tests`(iii). -/
theorem integral_labelTest_eq_sum_step [NeZero N] {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hΦu : ℓ.IsStepGaugeInvariant hk T.F Φ)
    (hreg : ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
      H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
        IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
          (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε))
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        (f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
          H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∑ Ω : ℓ.newRegions hk,
        ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
          T.term Ω R f Φ := by
  sorry

end HistoryTests

end WilsonLoop

end CoreLean
