module

public import CoreLean.WilsonLoop.Core.GridIsometries
public import CoreLean.WilsonLoop.Core.StepDensitySplit
public import CoreLean.WilsonLoop.Core.StepTermIdentity
public import CoreLean.WilsonLoop.Core.TrivialStepWeight
public import CoreLean.WilsonLoop.Core.TrivialTerm

@[expose] public section

/-!
# The new term without large-field regions

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii). The term of `eq:step-identity` with `Ω_{n+1} = Λ_{n+1} = 𝕋`, `𝖱 = ∅` over a term without
large-field regions is the image under the average `M` of the measure of that term, multiplied by a function of `V_n`
(`CoreTerm.IsDensityTerm.complexIntegral_stepTerm_univ`), the weight `HistoryTests.torusWeight`.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-- **The weight of the step to the region `Ω_{n+1} = 𝕋`** as a function of `V_n`: the factors `groupedWeight` at `V_{n+1} = M(V_n)`, and the product of all
tests of the fluctuation. -/
def HistoryTests.torusWeight (H : HistoryTests C G) (ℓ : Label C n) (hk : n < C.k) (g : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  H.groupedWeight ℓ hk g univ V (stepAverage C.toScales H.cubeTest.hr n hk V) * H.torusPass hk V

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {S : DensitySpaces N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {B : BoundaryChangeConstants}
  {Ω : t.label.newRegions hk} {t' : ℝ≥0∞}

/-- **The new term without large-field regions is the image of the old one** (Core, `eq:step-identity`, for `Ω_{n+1} = Λ_{n+1} = 𝕋`, `𝖱 = ∅`): its integral
against `F` is the integral of `F(M(V_n))` times the weight `torusWeight` against the old term. -/
theorem IsDensityTerm.complexIntegral_stepTerm_univ (ht : t.IsDensityTerm c D S) (h0 : t.label.NoLargeFields) (hint : Integrable t.integrand t.measure)
    (hf : f.StateLocal) (hs : StepFrame.IsSplitSetting c D f T B t') (hΩ : Ω.1 = univ)
    (hm : Measurable (t.stepTermIntegrand c f T hs.reference Ω ∅ t' univ))
    (hint' : Integrable (t.stepTermIntegrand c f T hs.reference Ω ∅ t' univ)
        (t.stepTermMeasure c f T Ω ∅ univ))
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    (t.stepTerm c f T hs.reference Ω ∅ t' univ hm).complexIntegral (fun V ↦ (F V : ℂ)) =
      t.complexIntegral fun V => ((F (stepAverage C.toScales c.historyTests.cubeTest.hr n hk V) * c.historyTests.torusWeight t.label hk T.g V : ℝ) : ℂ) := by
  rw [complexIntegral_stepTerm (hs.bounded_reducedIntegrand ht) hs.isBoundaryChange hs.numbers
      (hs.containsBoundaryHull Ω)
    (empty_subset _) hs.threshold hm hint' hF hFb]
  obtain ⟨cF, hcF⟩ := hFb
  obtain ⟨cW, hcW⟩ := c.historyTests.exists_groupedWeight_le t.label hk T.g
  have hcW' : ∀ V W, |c.historyTests.groupedWeight t.label hk T.g univ V W| ≤ cW := fun V W => by
    rw [abs_of_nonneg (c.historyTests.groupedWeight_nonneg t.label hk T.g _ V W), ← hΩ]
    exact hcW Ω V W
  have hWm : Measurable (c.historyTests.torusWeight t.label hk T.g) :=
    ((c.historyTests.measurable_groupedWeight t.label hk T.minimiserSetting T.g univ).comp
      (measurable_id.prodMk (measurable_stepAverage C.toScales c.historyTests.cubeTest.hr n hk))).mul (c.historyTests.measurable_torusPass T.minimiserSetting (heM₁ := T.minimiserSetting.eM₁_le))
  have hFW : Measurable fun V ↦ ((F (stepAverage C.toScales c.historyTests.cubeTest.hr n hk V) * c.historyTests.torusWeight t.label hk T.g V : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hF.comp (measurable_stepAverage C.toScales c.historyTests.cubeTest.hr n hk)).mul hWm)
  rw [ht.hasHistorySupport.complexIntegral_eq_integral_fibre f (t.integrable_smul_comp_toBlock hint
      hFW.stronglyMeasurable (c := cF * (cW * 1)) fun V ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, HistoryTests.torusWeight, abs_mul]
    have h1 := hcF (stepAverage C.toScales c.historyTests.cubeTest.hr n hk V)
    have h2 := hcW' V (stepAverage C.toScales c.historyTests.cubeTest.hr n hk V)
    exact mul_le_mul h1 (mul_le_mul h2 (c.historyTests.abs_torusPass_le V) (abs_nonneg _) ((abs_nonneg _).trans h2))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans h1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  have h1 := (T.componentFibre hs.reference f φ).term_univ_eq_integral h0 hΩ (ht.measurable_fibreExpExponent_right f φ).stronglyMeasurable
    (f.exists_norm_fibreExpExponent_le hs.bounded φ) (fun σ Vj hne hP ↦
      hs.regular.isRegularData_fibre ht.hasHistorySupport hf φ Vj
          (by rwa [ht.fibreReducedIntegrand_eq f]) σ hP) hF ⟨cF, hcF⟩ t'
  refine Eq.trans ?_ (h1.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun Vout => setIntegral_congr_fun
      (IsReferenceFamily.measurableSet ((T.componentFibre hs.reference f φ).isStepReferenceFamily Ω Vout)) fun w hw => ?_)
    rw [ht.fibreReducedIntegrand_eq f]
    exact ((T.componentFibre hs.reference f φ).outerFactor_smul_regionFluctIntegral_eq
        hs.isBoundaryChange hs.numbers Ω
      (((T.componentFibre hs.reference f φ).containsBoundaryHull_iff_stepOuter_subset _).2
          (hs.outer Ω))
      (empty_subset _) hs.threshold_le
      univ (f.fibreExpExponent c D φ) F Vout hw).symm
  · refine integral_congr_ae (Filter.Eventually.of_forall fun Vj ↦ ?_)
    simp only [StepIdentitySetting.withData_F, HistoryTests.torusWeight, hΩ, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [show (T.componentFibre hs.reference f φ).g = T.g from rfl, ht.fibreReducedIntegrand_eq f]
    ring

end CoreTerm

end WilsonLoop

end CoreLean
