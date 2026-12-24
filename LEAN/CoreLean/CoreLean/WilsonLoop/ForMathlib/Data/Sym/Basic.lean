module

public import Mathlib.Data.Sym.Basic

@[expose] public section

/-!
# The multisets of a type, graded by their cardinality

The multisets of a type `α` are the disjoint union over `n` of the symmetric powers `Sym α n`
(`Multiset.sigmaSymEquiv`), the fibres of `Multiset.card`.

A Mathlib candidate, for `Mathlib/Data/Sym/Basic.lean`.
-/

namespace Multiset

variable {α : Type*}

/-- The multisets of `α`, graded by their cardinality: `(Σ n, Sym α n) ≃ Multiset α`. -/
def sigmaSymEquiv : (Σ n, Sym α n) ≃ Multiset α :=
  Equiv.sigmaFiberEquiv card

@[simp] lemma sigmaSymEquiv_apply (p : Σ n, Sym α n) : sigmaSymEquiv p = (p.2 : Multiset α) :=
  rfl

end Multiset
