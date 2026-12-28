module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The quadratic form `‖x‖²` of a real inner product space

`LinearMap.BilinMap.toQuadraticMap (innerₗ V)` is the quadratic form `x ↦ ⟨x, x⟩ = ‖x‖²` of a real
inner product space `V`.  It is positive definite and its polar form is the inner product.

## Main statements

* `InnerProductSpace.toQuadraticMap_innerₗ_apply`,
  `InnerProductSpace.posDef_toQuadraticMap_innerₗ`,
  `InnerProductSpace.associated_toQuadraticMap_innerₗ`.
-/

@[expose] public section

namespace InnerProductSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {V} in
/-- The values of the quadratic form `‖x‖²`. -/
@[simp]
theorem toQuadraticMap_innerₗ_apply (x : V) :
    LinearMap.BilinMap.toQuadraticMap (innerₗ V) x = ‖x‖ ^ 2 := by
  rw [LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq]

/-- The quadratic form `‖x‖²` of a real inner product space is positive definite. -/
theorem posDef_toQuadraticMap_innerₗ :
    (LinearMap.BilinMap.toQuadraticMap (innerₗ V)).PosDef := fun x hx ↦ by
  rw [toQuadraticMap_innerₗ_apply]
  exact pow_pos (norm_pos_iff.2 hx) 2

/-- The polar form of `‖x‖²` is the inner product. -/
@[simp]
theorem associated_toQuadraticMap_innerₗ :
    QuadraticMap.associated (LinearMap.BilinMap.toQuadraticMap (innerₗ V)) = innerₗ V :=
  QuadraticMap.associated_left_inverse _ fun x y ↦ by simp [real_inner_comm]

end InnerProductSpace
