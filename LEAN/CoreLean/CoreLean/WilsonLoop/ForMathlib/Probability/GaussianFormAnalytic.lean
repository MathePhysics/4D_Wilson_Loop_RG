module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.ParametricIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.QuadraticFormFamily
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Integrals against the Gaussian measures of an analytic family of forms

For quadratic forms `Q_t` on a finite-dimensional space, analytic in a parameter `t` and positive
definite at `t₀`, the integral against the Gaussian measure `μ_{Q_t}` (`gaussianOfForm`) of a
function `w(y) F(t, y)`, with `F` jointly analytic and the weight `w` integrable and supported in a
compact set `K`, is analytic in `t` at `t₀`.  By `integral_gaussianOfForm` it is the quotient

`∫ w(y) e^{-Q_t(y)/2} F(t, y) dy / ∫ e^{-Q_t(y)/2} dy`,

whose numerator is an integral of a jointly analytic function against a weight supported in `K`
(`analyticAt_integral_smul_of_isCompact`), the form `(t, y) ↦ Q_t(y)` being jointly analytic
(`QuadraticForm.analyticAt_uncurry_of_forall`), and whose denominator is analytic in the form and
positive (`analyticAt_integral_exp_neg_div_two`).

## Main statements

* `analyticAt_integral_smul_gaussianOfForm`: **the integral of a compactly supported weight times
  a jointly analytic function against `μ_{Q_t}` is analytic in `t`.**
-/

@[expose] public section

open MeasureTheory Filter Set Function ProbabilityTheory

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [MeasureSpace V]
  [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- **The integral against the Gaussian measures of an analytic family of forms is analytic**:
for quadratic forms `Q_t` with `t ↦ Q_t(x)` analytic at `t₀` for every `x` and `Q_{t₀}` positive
definite, a function `F` jointly analytic at every point of `{t₀} × K`, `K` compact, and an
integrable weight `w` vanishing off `K`, `t ↦ ∫ w(y) F(t, y) dμ_{Q_t}(y)` is analytic at `t₀`.
By `integral_gaussianOfForm` the integral is `Z_t⁻¹ ∫ w(y) e^{-Q_t(y)/2} F(t, y) dy`, the
numerator analytic by `analyticAt_integral_smul_of_isCompact` and `Z_t = ∫ e^{-Q_t/2}` analytic
and positive at `t₀` (`analyticAt_integral_exp_neg_div_two`). -/
theorem analyticAt_integral_smul_gaussianOfForm {Q : E → QuadraticForm ℝ V} {t₀ : E}
    (hQ : ∀ x, AnalyticAt ℝ (fun t ↦ Q t x) t₀) (hQ₀ : (Q t₀).PosDef) {F : E → V → W}
    {K : Set V} (hK : IsCompact K) (hF : ∀ y ∈ K, AnalyticAt ℝ (uncurry F) (t₀, y))
    {w : V → ℝ} (hw : Integrable w) (hwK : support w ⊆ K) :
    AnalyticAt ℝ (fun t ↦ ∫ y, w y • F t y ∂gaussianOfForm (Q t)) t₀ := by
  have hZ := analyticAt_integral_exp_neg_div_two hQ hQ₀ volume
  have hZ₀ := hQ₀.integral_exp_neg_half_pos volume
  have hN : AnalyticAt ℝ (fun t ↦ ∫ y, w y • (Real.exp (-Q t y / 2) • F t y)) t₀ := by
    refine analyticAt_integral_smul_of_isCompact (F := fun t y ↦ Real.exp (-Q t y / 2) • F t y)
      hK (fun y hy ↦ ?_) hw hwK
    have he : AnalyticAt ℝ (fun p : E × V ↦ Real.exp (-Q p.1 p.2 / 2)) (t₀, y) := by
      apply AnalyticAt.rexp
      exact (QuadraticForm.analyticAt_uncurry_of_forall hQ y).neg.div_const
    exact he.smul (hF y hy)
  refine ((hZ.inv hZ₀.ne').smul hN).congr (Eventually.of_forall fun t ↦ ?_)
  change (∫ x, Real.exp (-Q t x / 2))⁻¹ • ∫ y, w y • (Real.exp (-Q t y / 2) • F t y) =
    ∫ y, w y • F t y ∂gaussianOfForm (Q t)
  rw [integral_gaussianOfForm, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring
