module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inverse of the image of a matrix under a ring homomorphism

For a ring homomorphism `f : α →+* β` of commutative rings and a square matrix `A` over `α` whose
determinant is a unit, the inverse of `A.map f` is `A⁻¹.map f`.

## Main statements

* `Matrix.map_nonsing_inv`: `A⁻¹.map f = (A.map f)⁻¹` where `det A` is a unit.
* `Matrix.map_nonsing_inv₀`: the same for every matrix, for a homomorphism of fields.
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {α β : Type*} [CommRing α] [CommRing β]

/-- **The inverse commutes with a ring homomorphism** at a matrix whose determinant is a unit. -/
theorem map_nonsing_inv (f : α →+* β) {A : Matrix n n α} (h : IsUnit A.det) :
    A⁻¹.map f = (A.map f)⁻¹ :=
  (inv_eq_left_inv (by
    rw [← Matrix.map_mul, nonsing_inv_mul A h, Matrix.map_one _ f.map_zero f.map_one])).symm

/-- **The inverse commutes with a homomorphism of fields**, at every matrix: where `det A = 0`
both inverses are `0`. -/
theorem map_nonsing_inv₀ {K L : Type*} [Field K] [Field L] (f : K →+* L) (A : Matrix n n K) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  by_cases h : IsUnit A.det
  · exact map_nonsing_inv f h
  · have h' : ¬IsUnit (A.map f).det := by
      rw [isUnit_iff_ne_zero, not_not] at h ⊢
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
    rw [nonsing_inv_apply_not_isUnit A h, nonsing_inv_apply_not_isUnit _ h',
      Matrix.map_zero _ f.map_zero]

end Matrix
