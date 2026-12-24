module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

/-!
# The gradient along a linear isometry equivalence

For a linear isometry equivalence `A : E ≃ₗᵢ[𝕜] F` of inner product spaces and `f : F → 𝕜`, the
gradient of `f ∘ A` is `∇ (f ∘ A) x = A⁻¹ (∇ f (A x))` (`LinearIsometryEquiv.gradient_comp`).  So
the gradient of a function invariant under an isometry `A` at a point fixed by `A` is fixed by `A`
(`LinearIsometryEquiv.map_gradient_of_comp_eq`); this is how a symmetry of a function passes to its
gradient at a symmetric point.

## Main statements

* `LinearIsometryEquiv.gradient_comp`: `∇ (f ∘ A) x = A.symm (∇ f (A x))`.
* `LinearIsometryEquiv.map_gradient_of_comp_eq`: if `f ∘ A = f` and `A x = x`, then
  `A (∇ f x) = ∇ f x`.
-/

open scoped InnerProductSpace Gradient

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The gradient along a linear isometry equivalence**: `∇ (f ∘ A) x = A⁻¹ (∇ f (A x))`.  No
differentiability is needed: both sides vanish where `f` is not differentiable at `A x`. -/
theorem gradient_comp (A : E ≃ₗᵢ[𝕜] F) (f : F → 𝕜) (x : E) :
    ∇ (f ∘ A) x = A.symm (∇ f (A x)) := by
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [inner_gradient_left, ← A.inner_map_map, apply_symm_apply, inner_gradient_left,
    ← coe_toContinuousLinearEquiv, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- **The gradient of an invariant function at a fixed point is fixed**: if `f ∘ A = f` and
`A x = x` for a linear isometry equivalence `A` of `E`, then `A (∇ f x) = ∇ f x`. -/
theorem map_gradient_of_comp_eq (A : E ≃ₗᵢ[𝕜] E) {f : E → 𝕜} (hf : f ∘ A = f) {x : E}
    (hx : A x = x) : A (∇ f x) = ∇ f x := by
  have h := gradient_comp A f x
  rw [hf, hx] at h
  conv_lhs => rw [h, apply_symm_apply]

end LinearIsometryEquiv
