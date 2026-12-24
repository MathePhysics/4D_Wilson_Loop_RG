module

public import Mathlib.MeasureTheory.Function.Jacobian
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.DiffeomorphOn

@[expose] public section

/-!
# The change of variables under a diffeomorphism of open sets

For a `C^n` diffeomorphism `f` (`n ≠ 0`) of an open set `s` onto `t` in a finite-dimensional real
normed space (`IsDiffeomorphOn`), and an additive Haar measure `μ`,

`∫_t g dμ = ∫_s |det Df(x)| g(f(x)) dμ(x)`,

for every function `g` (Mathlib's `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
on the open set `s`).  If `g` vanishes off `t`, the left side is the integral over the whole
space.  A Mathlib candidate, for `Mathlib/MeasureTheory/Function/Jacobian.lean`.

## Main statements

* `IsDiffeomorphOn.integral_image`: `∫_t g = ∫_s |det Df| g ∘ f`;
  `IsDiffeomorphOn.integrableOn_iff_abs_det_fderiv_smul`: one side is integrable if and only if
  the other is.
* `IsDiffeomorphOn.integral_eq_setIntegral`: the same for the integral over the whole space of a
  function which vanishes off `t`.
* `IsDiffeomorphOn.integral_smul_eq_setIntegral`: the same with weights `w` on `t` and `w'` on `s`
  which correspond under `f`, `w ∘ f = w'` where `g ∘ f ≠ 0` on `s`.
-/

open MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : WithTop ℕ∞} {f : E → E} {s t : Set E}

namespace IsDiffeomorphOn

/-- **The change of variables under a diffeomorphism of open sets**:
`∫_t g dμ = ∫_s |det Df(x)| g(f(x)) dμ(x)` for an additive Haar measure `μ` and any `g`. -/
theorem integral_image (h : IsDiffeomorphOn ℝ n f s t) (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] (g : E → F) :
    ∫ x in t, g x ∂μ = ∫ x in s, |(fderiv ℝ f x).det| • g (f x) ∂μ := by
  rw [← h.image_eq]
  exact integral_image_eq_integral_abs_det_fderiv_smul μ h.isOpen.measurableSet
    (fun _ hx ↦ h.hasFDerivWithinAt hn hx) h.injOn g

/-- **Integrability under a diffeomorphism of open sets**: `g` is integrable on `t` if and only if
`|det Df(x)| g(f(x))` is integrable on `s`, for an additive Haar measure `μ` and any `g`. -/
theorem integrableOn_iff_abs_det_fderiv_smul (h : IsDiffeomorphOn ℝ n f s t) (hn : n ≠ 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] (g : E → F) :
    IntegrableOn g t μ ↔ IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) s μ := by
  rw [← h.image_eq]
  exact integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ h.isOpen.measurableSet
    (fun _ hx ↦ h.hasFDerivWithinAt hn hx) h.injOn g

/-- **The change of variables for a function which vanishes off the target**:
`∫ g dμ = ∫_s |det Df(x)| g(f(x)) dμ(x)` if `g = 0` off `t`. -/
theorem integral_eq_setIntegral (h : IsDiffeomorphOn ℝ n f s t) (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → F} (hg : ∀ x ∉ t, g x = 0) :
    ∫ x, g x ∂μ = ∫ x in s, |(fderiv ℝ f x).det| • g (f x) ∂μ := by
  rw [← h.integral_image hn μ g, setIntegral_eq_integral_of_forall_compl_eq_zero hg]

/-- **The change of variables with weights which correspond under `f`**:
`∫ w g dμ = ∫_s |det Df(x)| w'(x) g(f(x)) dμ(x)` if `g = 0` off `t` and `w(f(x)) = w'(x)` at the
points `x` of `s` with `g(f(x)) ≠ 0`. -/
theorem integral_smul_eq_setIntegral (h : IsDiffeomorphOn ℝ n f s t) (hn : n ≠ 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] {w w' : E → ℝ} {g : E → F} (hg : ∀ x ∉ t, g x = 0)
    (hw : ∀ x ∈ s, g (f x) ≠ 0 → w (f x) = w' x) :
    ∫ x, w x • g x ∂μ = ∫ x in s, |(fderiv ℝ f x).det| • w' x • g (f x) ∂μ := by
  rw [h.integral_eq_setIntegral hn μ (g := fun x ↦ w x • g x) fun x hx ↦ by simp [hg x hx]]
  refine setIntegral_congr_fun h.isOpen.measurableSet fun x hx ↦ ?_
  by_cases hgx : g (f x) = 0
  · simp [hgx]
  · simp only [hw x hx hgx]

end IsDiffeomorphOn
