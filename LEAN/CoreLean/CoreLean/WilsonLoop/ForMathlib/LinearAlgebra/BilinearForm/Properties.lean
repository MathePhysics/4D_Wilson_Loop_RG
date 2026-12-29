module

public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The operator of a bilinear form relative to a nondegenerate one is invertible

For bilinear forms `B₁, B₂` on a finite-dimensional vector space with `B₂` nondegenerate,
Mathlib's `LinearMap.BilinForm.symmCompOfNondegenerate B₁ B₂ b₂` is the operator `A` with
`B₂ (A v) w = B₁ v w`.  When `B₁` is nondegenerate too, the operator of `B₂` relative to `B₁` is
its inverse, and `A` is a unit of `Module.End`:

* `LinearMap.BilinForm.symmCompOfNondegenerate_comp_symmCompOfNondegenerate`;
* `LinearMap.BilinForm.isUnit_symmCompOfNondegenerate`.

The operator is equivariant: a linear equivalence which preserves `B₂` and carries `B₁` to `B₁'`
intertwines the operators of `B₁` and `B₁'` (`LinearMap.BilinForm.symmCompOfNondegenerate_map`).

These are the covariance `C = A⁻¹` of a nondegenerate form relative to a Euclidean structure,
over any field (real forms, or the complex bilinear forms of the Core's Landau operators).

A Mathlib candidate, for `Mathlib/LinearAlgebra/BilinearForm/Properties.lean`.
-/

@[expose] public section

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

/-- **The operator of a bilinear form is equivariant under the isometries of the reference
form**: if a linear equivalence `e` preserves `B₂` and carries `B₁` to `B₁'`
(`B₁' (e v) (e w) = B₁ v w`), then the operator `A'` of `B₁'` relative to `B₂` is the conjugate of
that of `B₁` by `e`: `A' (e v) = e (A v)`. -/
theorem symmCompOfNondegenerate_map (b₂ : B₂.Nondegenerate) {B₁' : BilinForm K V}
    (e : V ≃ₗ[K] V) (he₂ : ∀ v w, B₂ (e v) (e w) = B₂ v w)
    (he₁ : ∀ v w, B₁' (e v) (e w) = B₁ v w) (v : V) :
    symmCompOfNondegenerate B₁' B₂ b₂ (e v) = e (symmCompOfNondegenerate B₁ B₂ b₂ v) := by
  rw [← sub_eq_zero]
  refine b₂.1 _ fun w ↦ ?_
  obtain ⟨w, rfl⟩ := e.surjective w
  rw [map_sub, LinearMap.sub_apply, symmCompOfNondegenerate_left_apply, he₁, he₂,
    symmCompOfNondegenerate_left_apply, sub_self]

end LinearMap.BilinForm
