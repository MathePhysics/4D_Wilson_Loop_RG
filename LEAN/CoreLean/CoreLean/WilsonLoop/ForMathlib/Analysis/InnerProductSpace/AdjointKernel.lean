module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The kernel of `T` on the kernel of `Q`, from the normal equations

Let `T : E → F` be a linear map of finite-dimensional inner product spaces and `Q` any linear map
on `E`.  A vector `x ∈ ker Q` with `T^*T x ∈ (ker Q)ᗮ` (the normal equations of the problem
"minimise `‖Tx‖` on `ker Q`" at the value `0`) has `Tx = 0`: `‖Tx‖² = ⟪x, T^*T x⟫` vanishes since
`x ∈ ker Q` (`LinearMap.apply_eq_zero_of_adjoint_comp_self_apply_mem_orthogonal`).  This is the
real form of `RealForm.eq_zero_of_adjoint_comp_self_apply_mem_range_adjoint`, where `(ker Q)ᗮ` is
the range of `Q^*`.

## Main statements

* `LinearMap.apply_eq_zero_of_adjoint_comp_self_apply_mem_orthogonal`: `Qx = 0` and
  `T^*T x ∈ (ker Q)ᗮ` give `Tx = 0`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Adjoint.lean`, next to
`ContinuousLinearMap.ker_adjoint_comp_self`.
-/

@[expose] public section

namespace LinearMap

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G]

/-- **A vector of `ker Q` with `T^*T x ∈ (ker Q)ᗮ` is in `ker T`**: `‖Tx‖² = ⟪x, T^*T x⟫ = 0`, `x`
being in `ker Q` (`Submodule.inner_right_of_mem_orthogonal`). -/
theorem apply_eq_zero_of_adjoint_comp_self_apply_mem_orthogonal {Q : E →ₗ[𝕜] G}
    {T : E →ₗ[𝕜] F} {x : E} (hx : Q x = 0) (hT : adjoint T (T x) ∈ (ker Q)ᗮ) : T x = 0 := by
  have h := Submodule.inner_right_of_mem_orthogonal (mem_ker.2 hx) hT
  rwa [adjoint_inner_right, inner_self_eq_zero] at h

end LinearMap
