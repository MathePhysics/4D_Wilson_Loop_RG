module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.Jacobian
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariables

/-!
# The change of variables formula as a change of variables of measures

Mathlib's change of variables formula (`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`)
says that a map `f`, injective and differentiable on a set `s` of a finite-dimensional real normed
space with derivative `f'`, carries the measure `|det f'| μ` on `s` to `μ` on `f '' s`, for an
additive Haar measure `μ`.  In the language of `MeasureTheory.Measure.IsChangeOfVariables` this is
the change of variables `f` from `μ` on `s`, with the density `|det f'|`, to `μ` on `f '' s`; the
formulas `IsChangeOfVariables.lintegral_comp`, `integral_comp`, the composition and the products
then apply to it.

## Main statements

* `MeasureTheory.Measure.isChangeOfVariables_of_hasFDerivWithinAt`: Mathlib's formula as a change
  of variables.
* `IsDiffeomorphOn.isChangeOfVariables`: the same for a diffeomorphism of open sets.

Mathlib candidate, for `Mathlib/MeasureTheory/Function/Jacobian.lean`.  It is general API, kept for
the changes of variables of the stages and of the fluctuation coordinates, and not attached to a
`sorry` of the proof.
-/

@[expose] public section

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → E} {f' : E → E →L[ℝ] E} {s t : Set E}

namespace MeasureTheory.Measure

/-- **The change of variables formula as a change of variables of measures**: a map `f` which is
injective and has the derivative `f'` on a null measurable set `s` is a change of variables from
the additive Haar measure `μ` on `s`, with the density `|det f'|`, to `μ` on `f '' s`
(`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`). -/
theorem isChangeOfVariables_of_hasFDerivWithinAt (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : NullMeasurableSet s μ) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf : InjOn f s) :
    IsChangeOfVariables f (μ.restrict s) (fun x ↦ ENNReal.ofReal |(f' x).det|)
      (μ.restrict (f '' s)) where
  aemeasurable := ((ContinuousOn.aemeasurable₀ (fun x hx ↦ (hf' x hx).continuousWithinAt)
    hs).mono_ac (withDensity_absolutelyContinuous _ _))
  map_withDensity := map_withDensity_abs_det_fderiv_eq_addHaar μ hs hf' hf

end MeasureTheory.Measure

namespace IsDiffeomorphOn

variable {n : WithTop ℕ∞}

/-- **A diffeomorphism of open sets is a change of variables** from the additive Haar measure `μ`
on `s`, with the density `|det Df|`, to `μ` on `t`. -/
theorem isChangeOfVariables (h : IsDiffeomorphOn ℝ n f s t) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    Measure.IsChangeOfVariables f (μ.restrict s) (fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|)
      (μ.restrict t) := by
  rw [← h.image_eq]
  exact Measure.isChangeOfVariables_of_hasFDerivWithinAt μ
    h.isOpen.measurableSet.nullMeasurableSet (fun _ hx ↦ h.hasFDerivWithinAt hx) h.injOn

end IsDiffeomorphOn
