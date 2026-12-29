module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Self-adjoint projections of a bilinear form

A projection `T` which is self-adjoint for a nondegenerate bilinear form `B`, that is
`B (T x) y = B x (T y)`, is determined by its range.  For an inner product this is Mathlib's
`LinearMap.IsSymmetricProjection.ext_iff`; here `B` may be any bilinear form over a commutative ring
which separates points on the left, such as the bilinear trace pairings.
-/

@[expose] public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {S T : Module.End R M}

/-- **Two self-adjoint projections with the same range are equal**, for a bilinear form which
separates points on the left. -/
theorem eq_of_isIdempotentElem_of_range_eq (hB : B.SeparatingLeft) (hS : IsIdempotentElem S)
    (hT : IsIdempotentElem T) (hS' : ∀ x y, B (S x) y = B x (S y))
    (hT' : ∀ x y, B (T x) y = B x (T y)) (h : Set.range S = Set.range T) : S = T := by
  have fix {S T : Module.End R M} (hS : IsIdempotentElem S) (h : Set.range T ⊆ Set.range S)
      (x : M) : S (T x) = T x := by
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    rw [← hy]
    exact LinearMap.congr_fun hS y
  ext x
  refine sub_eq_zero.1 (hB _ fun y ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc B (S x) y = B x (S y) := hS' x y
    _ = B x (T (S y)) := by rw [fix hT h.le]
    _ = B (T x) (S y) := (hT' x _).symm
    _ = B (S (T x)) y := (hS' _ y).symm
    _ = B (T x) y := by rw [fix hS h.ge]

end LinearMap.BilinForm
