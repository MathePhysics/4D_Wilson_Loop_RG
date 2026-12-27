module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subspaces preserved by the inverse of an endomorphism

If an invertible endomorphism `f` of a vector space maps a finite-dimensional subspace `p` into
itself, so does its inverse.  Here the inverse is `Ring.inverse f` in the ring of endomorphisms.

## Main statements

* `Module.End.ringInverse_apply_mem`, and `Module.End.mem_invtSubmodule_ringInverse` in the terms of
  `Module.End.invtSubmodule`.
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

/-- A finite-dimensional invariant subspace of an invertible endomorphism is one of its inverse. -/
theorem mem_invtSubmodule_ringInverse {f : Module.End K V} (hf : IsUnit f) {p : Submodule K V}
    [FiniteDimensional K p] (hp : p ∈ f.invtSubmodule) : p ∈ (Ring.inverse f).invtSubmodule :=
  fun _ hx ↦ ringInverse_apply_mem hf hp hx

end Module.End
