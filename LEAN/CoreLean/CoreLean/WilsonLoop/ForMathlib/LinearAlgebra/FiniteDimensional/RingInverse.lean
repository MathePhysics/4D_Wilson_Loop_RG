module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subspaces preserved by the inverse of an endomorphism

If an invertible endomorphism `f` of a vector space maps a finite-dimensional subspace `p` into
itself, so does its inverse.  Here the inverse is `Ring.inverse f` in the ring of endomorphisms.

## Main statements

* `Module.End.ringInverse_apply_mem`.
-/

@[expose] public section

namespace Module.End

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **The inverse of an invertible endomorphism preserves the finite-dimensional subspaces which the
endomorphism preserves.** -/
theorem ringInverse_apply_mem {f : Module.End K V} (hf : IsUnit f) {p : Submodule K V}
    [FiniteDimensional K p] (hp : ∀ x ∈ p, f x ∈ p) {x : V} (hx : x ∈ p) :
    Ring.inverse f x ∈ p := by
  have hinv (z : V) : Ring.inverse f (f z) = z :=
    congrFun (congrArg DFunLike.coe (Ring.inverse_mul_cancel f hf)) z
  have hinj : Function.Injective (f.restrict hp) := fun a b hab ↦
    Subtype.ext ((hinv a).symm.trans ((congrArg _ (congrArg Subtype.val hab)).trans (hinv b)))
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj ⟨x, hx⟩
  rw [← show f z = x from congrArg Subtype.val hz, hinv]
  exact z.2

end Module.End
