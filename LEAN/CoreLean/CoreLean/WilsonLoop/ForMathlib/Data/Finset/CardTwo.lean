module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Basic

/-!
# Finite sets with two or three elements, in a linear order

A finite set of a linear order has two elements exactly when it is `{a, b}` with `a < b`
(`Finset.card_eq_two_iff_exists_lt`), the ordered form of `Finset.card_eq_two`, and then `a` and
`b` are determined by the set (`Finset.eq_and_eq_of_pair_eq_pair`); it has three elements exactly
when it is `{a, b, c}` with `a < b < c` (`Finset.card_eq_three_iff_exists_lt`).  Used for the
plaquettes `{μ, ν}`, `μ < ν`, and the three-cells of a periodic lattice.  Mathlib candidates for
`Mathlib/Data/Finset/Card.lean`, next to `Finset.card_eq_two` and `Finset.card_eq_three`.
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

/-- **An ordered pair is determined by its set**: `{a, b} = {c, d}` with `a < b`, `c < d` forces
`a = c` and `b = d`. -/
theorem eq_and_eq_of_pair_eq_pair {a b c d : α} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset α) = {c, d}) : a = c ∧ b = d := by
  have hle {x y z : α} (hxy : x ≤ y) (hz : z ∈ ({x, y} : Finset α)) : x ≤ z ∧ z ≤ y := by
    rcases mem_insert.1 hz with rfl | hz
    · exact ⟨le_rfl, hxy⟩
    · rw [mem_singleton.1 hz]
      exact ⟨hxy, le_rfl⟩
  have ha := hle hcd.le (h ▸ mem_insert_self a {b})
  have hb := hle hcd.le (h ▸ mem_insert_of_mem (mem_singleton_self b))
  have hc := hle hab.le (h.symm ▸ mem_insert_self c {d})
  have hd := hle hab.le (h.symm ▸ mem_insert_of_mem (mem_singleton_self d))
  exact ⟨le_antisymm hc.1 ha.1, le_antisymm hb.2 hd.2⟩

/-- **A finite set of a linear order with three elements is `{a, b, c}` with `a < b < c`.** -/
theorem card_eq_three_iff_exists_lt : #s = 3 ↔ ∃ a b c, a < b ∧ b < c ∧ s = {a, b, c} := by
  refine ⟨fun hs ↦ ?_, fun ⟨a, b, c, hab, hbc, hs⟩ ↦
    card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, hs⟩⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hs
  rcases hab.lt_or_gt with h₁ | h₁ <;> rcases hac.lt_or_gt with h₂ | h₂ <;>
    rcases hbc.lt_or_gt with h₃ | h₃
  · exact ⟨a, b, c, h₁, h₃, rfl⟩
  · exact ⟨a, c, b, h₂, h₃, by ext; simp; tauto⟩
  · exact absurd (h₂.trans h₁) h₃.not_gt
  · exact ⟨c, a, b, h₂, h₁, by ext; simp; tauto⟩
  · exact ⟨b, a, c, h₁, h₂, by ext; simp; tauto⟩
  · exact absurd (h₁.trans h₂) h₃.not_gt
  · exact ⟨b, c, a, h₃, h₂, by ext; simp; tauto⟩
  · exact ⟨c, b, a, h₃, h₁, by ext; simp; tauto⟩

end Finset
