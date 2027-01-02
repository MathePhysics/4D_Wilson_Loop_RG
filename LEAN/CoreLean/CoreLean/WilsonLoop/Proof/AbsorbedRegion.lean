module

public import Mathlib.Data.Finset.Basic

/-!
# Regions absorbed by later regions — [WL] `sec:old-regions`

When an operation forms a component `X` of the second class, the older relic regions inside `X`
are no relic regions of the new label, but their pending variables remain among those of `X` ([WL]
`sec:old-regions`, Core `thm:r-operation`(v)). `IsAbsorbedIn S r` says that `r` lies in a region of
`S` of a later order. Regions are pairs of an order and a set of sites, as in `Label.relics`.

The predicate needs only the regions `S` of the current label, not the history of the absorptions. A
region absorbed twice, by `X` and then with `X` by a later component, is absorbed in the last one
(`IsAbsorbedIn.trans`).

## References

* [WL] `sec:old-regions`.
* Core `def:label`, `thm:r-operation`(v).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {α : Type*} {S T : Finset (ℕ × Finset α)} {r : ℕ × Finset α}

/-- The region `r = (m, Y)` is absorbed in the set `S` of regions: `Y` lies in a region of `S` of an
order above `m` ([WL] `sec:old-regions`, Core `thm:r-operation`(v)). -/
def IsAbsorbedIn (S : Finset (ℕ × Finset α)) (r : ℕ × Finset α) : Prop :=
  ∃ q ∈ S, r.1 < q.1 ∧ r.2 ⊆ q.2

instance [DecidableEq α] : Decidable (IsAbsorbedIn S r) :=
  inferInstanceAs (Decidable (∃ q ∈ S, r.1 < q.1 ∧ r.2 ⊆ q.2))

/-- Nothing is absorbed if there are no regions. -/
@[simp]
theorem not_isAbsorbedIn_empty : ¬ IsAbsorbedIn ∅ r := by
  simp [IsAbsorbedIn]

/-- A region absorbed in `S` is absorbed in `T` if every region of `S` containing it belongs to `T`
or is absorbed in `T` ([WL] `sec:old-regions`). -/
theorem IsAbsorbedIn.trans (h : IsAbsorbedIn S r)
    (hT : ∀ q ∈ S, r.2 ⊆ q.2 → q ∈ T ∨ IsAbsorbedIn T q) : IsAbsorbedIn T r := by
  obtain ⟨q, hq, hlt, hrq⟩ := h
  rcases hT q hq hrq with hq | ⟨q', hq', hlt', hqq'⟩
  exacts [⟨q, hq, hlt, hrq⟩, ⟨q', hq', hlt.trans hlt', hrq.trans hqq'⟩]

end CoreLean.WilsonLoop
