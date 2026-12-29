module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

/-!
# Maps of functions commuting with the pointwise linear maps preserve the subspaces

A map `S : (ι → M) → (κ → M)` of functions with values in a vector space `M` which commutes with
every linear map `f : M → M` applied value by value, `S (f ∘ A) = f ∘ S A`, maps the functions
with values in any subspace `s` to functions with values in `s`: with a projection `f` onto `s`
along a complement, `S A = S (f ∘ A) = f ∘ S A` for `A` with values in `s`.

This is the form in which the linear operators with scalar coefficients (difference operators,
averages, stencils) are seen to preserve the functions with values in a subspace.

## Main statements

* `Submodule.mapsTo_univ_pi_of_comp_comm`: a map commuting with the pointwise linear maps
  preserves the functions with values in a subspace.

## Implementation notes

A Mathlib candidate, for `Mathlib/LinearAlgebra/Pi.lean`.
-/

@[expose] public section

namespace Submodule

variable {K M ι κ : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]

/-- **A map commuting with the pointwise linear maps preserves the functions with values in a
subspace**: for a projection `f` onto `s` along a complement, `S A = S (f ∘ A) = f ∘ S A`. -/
theorem mapsTo_univ_pi_of_comp_comm (s : Submodule K M) {S : (ι → M) → (κ → M)}
    (hS : ∀ (f : M →ₗ[K] M) A, S (f ∘ A) = f ∘ S A) :
    Set.MapsTo S (Set.univ.pi fun _ ↦ (s : Set M)) (Set.univ.pi fun _ ↦ (s : Set M)) := by
  obtain ⟨t, ht⟩ := s.exists_isCompl
  intro A hA
  have hfA : s.projection t ht ∘ A = A :=
    funext fun i ↦ projection_apply_of_mem_left ht (hA i trivial)
  rw [← hfA, hS]
  exact fun k _ ↦ projection_apply_mem ht _

end Submodule
