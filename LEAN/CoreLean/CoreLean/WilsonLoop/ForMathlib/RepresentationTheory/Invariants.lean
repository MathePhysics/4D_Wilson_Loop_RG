module

public import Mathlib.RepresentationTheory.Invariants

/-!
# Intertwining maps preserve the invariant vectors

An intertwining map `f` of representations `ρ → σ` maps the vectors fixed by `ρ` to vectors fixed
by `σ`: `σ g (f v) = f (ρ g v) = f v`.

## Main statements

* `Representation.IsIntertwiningMap.map_mem_invariants`.

## Implementation notes

A Mathlib candidate, for `Mathlib/RepresentationTheory/Invariants.lean`, next to
`Representation.mem_linHom_invariants_iff_isIntertwining`.
-/

@[expose] public section

namespace Representation

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  {f : V →ₗ[k] W}

/-- **An intertwining map preserves the invariant vectors**: if `ρ g v = v` for all `g`, then
`σ g (f v) = f (ρ g v) = f v`. -/
theorem IsIntertwiningMap.map_mem_invariants (hf : ρ.IsIntertwiningMap σ f) {v : V}
    (hv : v ∈ ρ.invariants) : f v ∈ σ.invariants := fun g ↦ by
  rw [← hf.isIntertwining, hv g]

end Representation
