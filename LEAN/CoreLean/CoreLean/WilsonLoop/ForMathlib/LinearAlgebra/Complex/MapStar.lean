module

public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Complex-linear maps which preserve the self-adjoint elements

## Main statements

* `LinearMap.map_star_of_isSelfAdjoint`: such a map commutes with `star`.
-/

@[expose] public section

/-- A complex-linear map which maps the self-adjoint elements to such elements commutes with
`star`. The converse is `LinearMap.isSelfAdjoint_apply_of_map_star`. -/
theorem LinearMap.map_star_of_isSelfAdjoint {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [StarAddMonoid V] [StarModule ℂ V] [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]
    [StarModule ℂ W] (T : V →ₗ[ℂ] W) (hT : ∀ v, IsSelfAdjoint v → IsSelfAdjoint (T v)) (v : V) :
    T (star v) = star (T v) := by
  have h₁ : star (T (realPart v : V)) = T (realPart v : V) := hT _ (realPart v).2
  have h₂ : star (T (imaginaryPart v : V)) = T (imaginaryPart v : V) := hT _ (imaginaryPart v).2
  have e₁ : star (realPart v : V) = realPart v := (realPart v).2
  have e₂ : star (imaginaryPart v : V) = imaginaryPart v := (imaginaryPart v).2
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart v]
  conv_rhs => rw [← realPart_add_I_smul_imaginaryPart v]
  simp only [star_add, star_smul, map_add, map_smul, h₁, h₂, e₁, e₂]
