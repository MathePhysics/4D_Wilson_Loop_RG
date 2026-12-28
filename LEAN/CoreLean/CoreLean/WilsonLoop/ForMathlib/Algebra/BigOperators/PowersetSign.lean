module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-!
# The alternating sum over the subsets with at least two elements

`Σ_{t ⊆ s} (-1)^{#t}` vanishes for a nonempty `s` (`Finset.sum_powerset_neg_one_pow_card`), so
removing the empty set and the singletons gives
`Σ_{t ⊆ s, #t ≥ 2} (-1)^{#t} = #s - 1` for `#s ≥ 2`, and `0` otherwise
(`Finset.sum_powerset_filter_two_le_neg_one_pow_card`).  This is the inclusion–exclusion of
one cluster in the expansion of a soft interaction of polymers (Balaban Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:marked-expansion`; [WL]
`eq:vacuum-occurrences`): a cluster incompatible with `s(𝒞)` polymers enters with the weight
`s(𝒞) - 1`.

A Mathlib candidate, next to `Finset.sum_powerset_neg_one_pow_card`.

## Main statements

* `Finset.sum_powerset_filter_two_le_neg_one_pow_card`.
-/

@[expose] public section

namespace Finset

/-- **The alternating sum over the subsets with at least two elements**:
`Σ_{t ⊆ s, #t ≥ 2} (-1)^{#t} = #s - 1` if `#s ≥ 2`, and `0` otherwise. -/
theorem sum_powerset_filter_two_le_neg_one_pow_card {α R : Type*} [CommRing R]
    (s : Finset α) :
    ∑ t ∈ s.powerset with 2 ≤ #t, (-1 : R) ^ #t = if 2 ≤ #s then (#s : R) - 1 else 0 := by
  classical
  have hs := sum_filter_add_sum_filter_not s.powerset (fun t ↦ 2 ≤ #t) fun t ↦ (-1 : ℤ) ^ #t
  have hsmall : ∑ t ∈ s.powerset with ¬ 2 ≤ #t, (-1 : ℤ) ^ #t = 1 - #s := by
    have : {t ∈ s.powerset | ¬ 2 ≤ #t} = s.powersetCard 0 ∪ s.powersetCard 1 := by
      ext t
      simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard, not_le]
      constructor
      · rintro ⟨h, h'⟩
        obtain h0 | h1 : #t = 0 ∨ #t = 1 := by omega
        exacts [.inl ⟨h, h0⟩, .inr ⟨h, h1⟩]
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact ⟨h, by omega⟩
    rw [this, sum_union (disjoint_left.2 fun t h₀ h₁ ↦ by
      rw [mem_powersetCard] at h₀ h₁; omega)]
    simp [powersetCard_one]
    ring
  rw [hsmall, sum_powerset_neg_one_pow_card] at hs
  have := congrArg (Int.cast : ℤ → R) (eq_sub_of_add_eq hs)
  push_cast at this
  rw [this]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp only [hne.ne_empty, ↓reduceIte]
    split_ifs with h2
    · ring
    · have : #s = 1 := by have := hne.card_pos; omega
      simp [this]

end Finset
