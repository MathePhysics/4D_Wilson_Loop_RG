module

public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Integrals against the Gaussian measures of a family of forms

The Gaussian measure `μ_Q` of a quadratic form (`gaussianOfForm`) is a probability measure when
`Q` is positive definite and the zero measure when `e^{-Q/2}` is not integrable; in all cases it
is a finite measure (`isZeroOrProbabilityMeasure_gaussianOfForm`).  For a family `x ↦ Q_x` of
forms, measurable jointly in the parameter and the point, and a function `f` measurable jointly,
the integral `x ↦ ∫ f(x, y) dμ_{Q_x}(y)` is measurable in the parameter
(`StronglyMeasurable.integral_gaussianOfForm`): it is the quotient of two integrals of jointly
measurable functions against the Lebesgue measure (`integral_gaussianOfForm`), each measurable by
Fubini's theorem (`StronglyMeasurable.integral_prod_right`).

This is the measurability of the integrals of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:small-field-step`, `thm:fluctuation-integral`) against the measures `μ_{C^{(n)}}` of the
steps, whose forms `Γ = C^* Δ^{(n)} C` depend on the background of the step.

## Main statements

* `ProbabilityTheory.isZeroOrProbabilityMeasure_gaussianOfForm`: `μ_Q` is a probability measure or
  zero, hence finite.
* `MeasureTheory.StronglyMeasurable.integral_gaussianOfForm`,
  `Measurable.integral_gaussianOfForm`: the integral against the Gaussian measures of a measurable
  family of forms is measurable in the parameter.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]

/-- **The Gaussian measure of a form is a probability measure or zero** (`gaussianOfForm`, a
tilted measure), so it is finite.

TODO: move next to `isProbabilityMeasure_gaussianOfForm` (`GaussianForm.lean`) the next time that
file is edited; it is kept here because that file has some four hundred downstream modules. -/
instance isZeroOrProbabilityMeasure_gaussianOfForm (Q : QuadraticForm ℝ E) :
    IsZeroOrProbabilityMeasure (gaussianOfForm Q) := by
  rw [gaussianOfForm_def]
  infer_instance

end ProbabilityTheory

open ProbabilityTheory

variable {X E F : Type*} [MeasurableSpace X] [AddCommGroup E] [Module ℝ E] [MeasureSpace E]
  [SFinite (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The integral against the Gaussian measures of a measurable family of forms is measurable**:
for forms `Q_x` with `(x, y) ↦ Q_x(y)` measurable and `f` strongly measurable jointly,
`x ↦ ∫ f(x, y) dμ_{Q_x}(y)` is strongly measurable.  By `integral_gaussianOfForm` the integral is
`∫ (e^{-Q_x(y)/2} / Z_x) f(x, y) dy`, `Z_x = ∫ e^{-Q_x/2}`, an integral of a jointly measurable
function against the Lebesgue measure (`StronglyMeasurable.integral_prod_right`). -/
theorem MeasureTheory.StronglyMeasurable.integral_gaussianOfForm {Q : X → QuadraticForm ℝ E}
    (hQ : Measurable fun p : X × E ↦ Q p.1 p.2) {f : X → E → F}
    (hf : StronglyMeasurable (Function.uncurry f)) :
    StronglyMeasurable fun x ↦ ∫ y, f x y ∂gaussianOfForm (Q x) := by
  simp_rw [ProbabilityTheory.integral_gaussianOfForm]
  have he : StronglyMeasurable fun p : X × E ↦ Real.exp (-Q p.1 p.2 / 2) :=
    (Real.measurable_exp.comp (hQ.neg.div_const 2)).stronglyMeasurable
  have hZ : StronglyMeasurable fun x ↦ ∫ y, Real.exp (-Q x y / 2) :=
    StronglyMeasurable.integral_prod_right (f := fun x y ↦ Real.exp (-Q x y / 2)) he
  exact StronglyMeasurable.integral_prod_right
    (f := fun x y ↦ (Real.exp (-Q x y / 2) / ∫ z, Real.exp (-Q x z / 2)) • f x y)
    ((he.div (hZ.comp_measurable measurable_fst)).smul hf)

/-- **The integral against the Gaussian measures of a measurable family of forms is measurable**,
for a real function measurable jointly (`StronglyMeasurable.integral_gaussianOfForm`). -/
theorem Measurable.integral_gaussianOfForm {Q : X → QuadraticForm ℝ E}
    (hQ : Measurable fun p : X × E ↦ Q p.1 p.2) {f : X → E → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun x ↦ ∫ y, f x y ∂gaussianOfForm (Q x) :=
  (hf.stronglyMeasurable.integral_gaussianOfForm hQ).measurable
