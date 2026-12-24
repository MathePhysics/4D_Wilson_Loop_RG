module

public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

/-!
# The norm of right multiplication

In a normed algebra, right multiplication by `a`, `(ContinuousLinearMap.mul 𝕜 R).flip a`, has
operator norm at most `‖a‖`: the right-hand companion of Mathlib's
`ContinuousLinearMap.opNorm_mul_apply_le`.  A Mathlib candidate, for
`Mathlib/Analysis/Normed/Operator/Mul.lean`.

## Main statements

* `ContinuousLinearMap.opNorm_mul_flip_apply_le`: `‖x ↦ x * a‖ ≤ ‖a‖`.
-/

namespace ContinuousLinearMap

variable (𝕜 : Type*) {R : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing R]
  [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

/-- **Right multiplication by `a` has operator norm at most `‖a‖`.** -/
theorem opNorm_mul_flip_apply_le (a : R) : ‖(mul 𝕜 R).flip a‖ ≤ ‖a‖ :=
  opNorm_le_bound _ (norm_nonneg a) fun x ↦ (norm_mul_le x a).trans_eq (mul_comm _ _)

end ContinuousLinearMap
