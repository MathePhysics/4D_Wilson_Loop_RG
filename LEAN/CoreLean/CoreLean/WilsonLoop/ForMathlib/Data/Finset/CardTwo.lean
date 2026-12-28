module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Basic

/-!
# A finite set with two elements, in a linear order

A finite set of a linear order has two elements exactly when it is `{a, b}` with `a < b`
(`Finset.card_eq_two_iff_exists_lt`), the ordered form of `Finset.card_eq_two`.  Used for the
plaquettes `{μ, ν}`, `μ < ν`, of a periodic lattice.  Mathlib candidate for
`Mathlib/Data/Finset/Card.lean`, next to `Finset.card_eq_two`.
-/

@[expose] public section

namespace Finset

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- **A finite set of a linear order with two elements is `{a, b}` with `a < b`.** -/
theorem card_eq_two_iff_exists_lt : #s = 2 ↔ ∃ a b, a < b ∧ s = {a, b} := by
  refine ⟨fun hs ↦ ?_, fun ⟨a, b, hab, hs⟩ ↦ card_eq_two.2 ⟨a, b, hab.ne, hs⟩⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs
  rcases hab.lt_or_gt with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, pair_comm a b⟩

end Finset
