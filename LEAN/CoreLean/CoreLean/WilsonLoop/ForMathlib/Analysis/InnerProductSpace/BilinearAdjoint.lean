module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The pairing of a bilinear map with a vector, as an operator

For a bilinear map `B : E × F → G` between finite-dimensional real inner product spaces and `w ∈ G`,
the bilinear form `(x, y) ↦ ⟨w, B(x, y)⟩` is that of an operator `B.pairingOperator w : F → E`,
linear in `w`: `⟨B.pairingOperator w y, x⟩ = ⟨w, B(x, y)⟩`.

## Main definitions

* `LinearMap.pairingOperator`.

## Main statements

* `LinearMap.inner_pairingOperator_left`, `LinearMap.inner_pairingOperator_right`: the operator
  paired with a vector.

## Implementation notes

For a scalar form on one space the operator is `InnerProductSpace.continuousLinearMapOfBilin`.  Here
`B` takes values in a space and may be defined on two different spaces, and the operator depends
linearly on `w`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- **The operator of the form `(x, y) ↦ ⟨w, B(x, y)⟩`**, linear in `w`: it acts on the second
argument of `B`, and `⟪B.pairingOperator w y, x⟫ = ⟪w, B x y⟫` (`inner_pairingOperator_left`). -/
def pairingOperator (B : E →ₗ[ℝ] F →ₗ[ℝ] G) : G →ₗ[ℝ] F →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (fun w y ↦ (B.flip y).adjoint w)
    (fun w w' y ↦ ((B.flip y).adjoint).map_add w w')
    (fun r w y ↦ ((B.flip y).adjoint).map_smul r w)
    (fun w y y' ↦ by rw [map_add, map_add]; rfl)
    (fun r w y ↦ by rw [map_smul, map_smulₛₗ]; rfl)

theorem pairingOperator_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (w : G) (y : F) :
    B.pairingOperator w y = (B.flip y).adjoint w :=
  rfl

@[simp]
theorem inner_pairingOperator_left (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (w : G) (y : F) (x : E) :
    ⟪B.pairingOperator w y, x⟫ = ⟪w, B x y⟫ := by
  rw [pairingOperator_apply, LinearMap.adjoint_inner_left, LinearMap.flip_apply]

@[simp]
theorem inner_pairingOperator_right (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (w : G) (y : F) (x : E) :
    ⟪x, B.pairingOperator w y⟫ = ⟪w, B x y⟫ := by
  rw [real_inner_comm, inner_pairingOperator_left]

end LinearMap
