import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The operator of a bilinear form relative to a nondegenerate one is invertible

For bilinear forms `B₁, B₂` on a finite-dimensional vector space with `B₂` nondegenerate,
Mathlib's `LinearMap.BilinForm.symmCompOfNondegenerate B₁ B₂ b₂` is the operator `A` with
`B₂ (A v) w = B₁ v w`.  When `B₁` is nondegenerate too, the operator of `B₂` relative to `B₁` is
its inverse, and `A` is a unit of `Module.End`:

* `LinearMap.BilinForm.symmCompOfNondegenerate_comp_symmCompOfNondegenerate`;
* `LinearMap.BilinForm.isUnit_symmCompOfNondegenerate`.

These are the covariance `C = A⁻¹` of a nondegenerate form relative to a Euclidean structure,
over any field (real forms, or the complex bilinear forms of the Core's Landau operators).

A Mathlib candidate, for `Mathlib/LinearAlgebra/BilinearForm/Properties.lean`.
-/

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B₁ B₂ : BilinForm K V}

/-- **The operator of `B₂` relative to `B₁` inverts that of `B₁` relative to `B₂`**:
`B₁ (A' (A v)) w = B₂ (A v) w = B₁ v w`. -/
theorem symmCompOfNondegenerate_comp_symmCompOfNondegenerate (b₁ : B₁.Nondegenerate)
    (b₂ : B₂.Nondegenerate) :
    symmCompOfNondegenerate B₂ B₁ b₁ ∘ₗ symmCompOfNondegenerate B₁ B₂ b₂ = LinearMap.id := by
  ext v
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← sub_eq_zero]
  refine b₁.1 _ fun w ↦ ?_
  rw [map_sub, LinearMap.sub_apply, symmCompOfNondegenerate_left_apply,
    symmCompOfNondegenerate_left_apply, sub_self]

/-- **The operator of a nondegenerate bilinear form relative to another is invertible.** -/
theorem isUnit_symmCompOfNondegenerate (b₁ : B₁.Nondegenerate) (b₂ : B₂.Nondegenerate) :
    IsUnit (symmCompOfNondegenerate B₁ B₂ b₂) :=
  ⟨⟨_, symmCompOfNondegenerate B₂ B₁ b₁,
    symmCompOfNondegenerate_comp_symmCompOfNondegenerate b₂ b₁,
    symmCompOfNondegenerate_comp_symmCompOfNondegenerate b₁ b₂⟩, rfl⟩

/-- The inverse of the operator of `B₁` relative to `B₂` is the operator of `B₂` relative to
`B₁`. -/
theorem ringInverse_symmCompOfNondegenerate (b₁ : B₁.Nondegenerate) (b₂ : B₂.Nondegenerate) :
    Ring.inverse (symmCompOfNondegenerate B₁ B₂ b₂) = symmCompOfNondegenerate B₂ B₁ b₁ :=
  Ring.inverse_unit ⟨_, symmCompOfNondegenerate B₂ B₁ b₁,
    symmCompOfNondegenerate_comp_symmCompOfNondegenerate b₂ b₁,
    symmCompOfNondegenerate_comp_symmCompOfNondegenerate b₁ b₂⟩

end LinearMap.BilinForm
