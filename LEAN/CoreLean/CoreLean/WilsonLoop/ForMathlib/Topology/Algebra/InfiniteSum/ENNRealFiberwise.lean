module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A finite sum of a function of an index, by the fibres of the index

`Σ_{x ∈ s} φ (g x) ≤ Σ'_t N t φ t` in `ℝ≥0∞` if at most `N t` points of `s` have the index
`g x = t` (`Finset.sum_comp_le_tsum`): `Finset.sum_comp` groups the sum by the values of `g`.
Counts by shells (`g x` the shell of `x`) take this form.

Mathlib candidate, for `Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean`.
-/

@[expose] public section

open Finset

open scoped ENNReal

/-- **A finite sum of a function of an index, by the fibres of the index**: if at most `N t`
points of `s` have the index `g x = t`, then `Σ_{x ∈ s} φ (g x) ≤ Σ'_t N t φ t`. -/
theorem Finset.sum_comp_le_tsum {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (φ N : β → ℝ≥0∞) (h : ∀ t, (#{x ∈ s | g x = t} : ℝ≥0∞) ≤ N t) :
    ∑ x ∈ s, φ (g x) ≤ ∑' t, N t * φ t := by
  rw [Finset.sum_comp]
  refine le_trans (sum_le_sum fun t _ ↦ ?_) (_root_.sum_le_tsum (s.image g))
  rw [nsmul_eq_mul]
  exact mul_le_mul_left (h t) _
