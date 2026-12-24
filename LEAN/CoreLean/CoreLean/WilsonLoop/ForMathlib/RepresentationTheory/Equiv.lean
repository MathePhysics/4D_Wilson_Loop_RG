module

public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

/-!
# Equivalences of representations: invariants and existence

Complements to `Representation.Equiv` (`Mathlib/RepresentationTheory/Intertwining.lean`).  An
equivalence of representations maps the invariants of one onto those of the other
(`Representation.Equiv.invariantsEquiv`).  Being equivalent is symmetric
(`Representation.Equiv.nonempty_comm`) and is unchanged when either side is replaced by an
equivalent representation (`Representation.Equiv.nonempty_congr`).

## Main statements

* `Representation.Equiv.map_invariants`, `Representation.Equiv.invariantsEquiv`: equivalent
  representations have isomorphic invariants.
* `Representation.Equiv.nonempty_comm`, `Representation.Equiv.nonempty_congr`.

## Implementation notes

Mathlib candidates, next to `Representation.Equiv` and `Representation.invariants`.  Mathlib
phrases (in)equivalence as `Nonempty (ρ.Equiv σ)` and `IsEmpty (ρ.Equiv σ)`, for instance in
`Representation.char_orthonormal` and in its Schur instance `Subsingleton (IntertwiningMap ρ σ)`.
-/

namespace Representation

namespace Equiv

section Monoid

variable {k G V W V' W' : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid V'] [Module k V'] [AddCommMonoid W']
  [Module k W'] {ρ : Representation k G V} {σ : Representation k G W}
  {ρ' : Representation k G V'} {σ' : Representation k G W'}

/-- Being equivalent is symmetric. -/
theorem nonempty_comm : Nonempty (ρ.Equiv σ) ↔ Nonempty (σ.Equiv ρ) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- Being equivalent does not change when both representations are replaced by equivalent ones. -/
theorem nonempty_congr (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv σ') :
    Nonempty (ρ.Equiv σ) ↔ Nonempty (ρ'.Equiv σ') :=
  ⟨fun ⟨e⟩ ↦ ⟨e₁.symm.trans (e.trans e₂)⟩, fun ⟨e⟩ ↦ ⟨e₁.trans (e.trans e₂.symm)⟩⟩

end Monoid

section Group

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- An equivalence of representations maps the invariants onto the invariants. -/
theorem map_invariants (φ : ρ.Equiv σ) :
    ρ.invariants.map φ.toLinearEquiv.toLinearMap = σ.invariants := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨φ.symm w, fun g ↦ ?_, φ.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩ g
    simpa [hv g] using (IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v).symm
  · simpa [hw g] using (IntertwiningMap.isIntertwining _ _ φ.symm.toIntertwiningMap g w).symm

/-- **Equivalent representations have isomorphic invariants.** -/
noncomputable def invariantsEquiv (φ : ρ.Equiv σ) : ρ.invariants ≃ₗ[k] σ.invariants :=
  φ.toLinearEquiv.ofSubmodules _ _ φ.map_invariants

@[simp]
theorem coe_invariantsEquiv_apply (φ : ρ.Equiv σ) (v : ρ.invariants) :
    (φ.invariantsEquiv v : W) = φ v :=
  rfl

end Group

end Equiv

end Representation
