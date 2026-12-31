module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exchanging the order of a sum over a triangle

`Finset.sum_mul_sum_filter_le`: for weights `a` and numbers `N` on a finite type with a relation
`≤`, `∑ⱼ aⱼ ∑_{i ≥ j} Nᵢ = ∑ᵢ (∑_{j ≤ i} aⱼ) Nᵢ`.

A Mathlib candidate, for `Mathlib/Algebra/BigOperators/Ring/Finset.lean`.
-/

@[expose] public section

open Finset

namespace Finset

/-- **Exchanging the order of a sum over a triangle**:
`∑ⱼ aⱼ ∑_{i ≥ j} Nᵢ = ∑ᵢ (∑_{j ≤ i} aⱼ) Nᵢ`. -/
theorem sum_mul_sum_filter_le {ι R : Type*} [Fintype ι] [LE ι] [DecidableLE ι]
    [NonUnitalNonAssocSemiring R] (a N : ι → R) :
    ∑ j, a j * ∑ i with j ≤ i, N i = ∑ i, (∑ j with j ≤ i, a j) * N i := by
  simp_rw [mul_sum, sum_mul]
  exact sum_comm' fun _ _ ↦ by simp

end Finset
