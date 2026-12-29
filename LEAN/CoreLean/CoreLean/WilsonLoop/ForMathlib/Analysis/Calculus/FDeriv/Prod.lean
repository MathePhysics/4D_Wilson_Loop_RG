module

public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Partial derivatives of a map of two variables

The partial derivative in the second variable of a map `f : E × F → G` differentiable at `(x, y)`
is its derivative restricted to the second factor: `∂_y f (x, y) = D f (x, y) ∘ inr`.

## Main statements

* `DifferentiableAt.fderiv_comp_prodMk_right`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The partial derivative in the second variable**: if `f` is differentiable at `(x, y)`, the
derivative of `f (x, ·)` at `y` is `D f (x, y) ∘ inr`. -/
theorem DifferentiableAt.fderiv_comp_prodMk_right {f : E × F → G} {x : E} {y : F}
    (hf : DifferentiableAt 𝕜 f (x, y)) :
    fderiv 𝕜 (fun z ↦ f (x, z)) y = (fderiv 𝕜 f (x, y)).comp (ContinuousLinearMap.inr 𝕜 E F) :=
  (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv
