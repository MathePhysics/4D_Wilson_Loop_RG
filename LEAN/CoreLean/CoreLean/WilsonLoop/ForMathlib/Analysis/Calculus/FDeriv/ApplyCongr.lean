module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The directions which a derivative distinguishes

If a map `f` takes the same values on two lines through `x`, its derivative at `x` is the same in
the two directions (`fderiv_apply_congr_of_line`).  If `f` reads its argument through a continuous
linear map `L`, that is `f ∘ L = f`, then its derivative reads the direction through `L`
(`fderiv_apply_of_comp_eq`).  The maps on a product which depend on some of the coordinates only
are treated in `ForMathlib/Analysis/Calculus/FDeriv/DependsOn.lean`.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/LineDeriv/Basic.lean`.

## Main statements

* `fderiv_apply_congr_of_line`: no differentiability is assumed.
* `fderiv_apply_of_comp_eq`: for `f` differentiable at `L x`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}

/-- **A derivative is the same in two directions if the map is the same on the two lines.** -/
theorem fderiv_apply_congr_of_line {v w : E} (h : ∀ t : 𝕜, f (x + t • v) = f (x + t • w)) :
    fderiv 𝕜 f x v = fderiv 𝕜 f x w := by
  by_cases hd : DifferentiableAt 𝕜 f x
  · rw [← hd.lineDeriv_eq_fderiv, ← hd.lineDeriv_eq_fderiv]
    exact congrArg (fun g : 𝕜 → F ↦ deriv g 0) (funext h)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- **The derivative of a map which reads its argument through a linear map `L`** reads the
direction through `L`. -/
theorem fderiv_apply_of_comp_eq (L : E →L[𝕜] E) (hf : ∀ y, f (L y) = f y)
    (hd : DifferentiableAt 𝕜 f (L x)) (v : E) : fderiv 𝕜 f x v = fderiv 𝕜 f (L x) (L v) := by
  have h : HasFDerivAt (fun y ↦ f (L y)) ((fderiv 𝕜 f (L x)).comp L) x :=
    hd.hasFDerivAt.comp x L.hasFDerivAt
  rw [funext hf] at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
