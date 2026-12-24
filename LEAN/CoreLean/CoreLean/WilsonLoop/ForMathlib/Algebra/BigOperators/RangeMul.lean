module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Products over `range (m * n)` as double products

The integers `t < m n` are the `n t₁ + t₂` with `t₁ < m` and `t₂ < n` (`finProdFinEquiv`), so a
product over `range (m * n)` is a double product.  The straight averages of the lattice gauge
theory use it to cut a straight path of `m n` bonds into `m` paths of `n` bonds.

## Main statements

* `Finset.prod_range_mul_eq_prod_prod`, `Finset.sum_range_mul_eq_sum_sum`:
  `∏_{t < m n} f t = ∏_{t₁ < m} ∏_{t₂ < n} f (n t₁ + t₂)`.
-/

namespace Finset

/-- **A product over `range (m * n)` is a double product**: `t = n t₁ + t₂` with `t₁ < m` and
`t₂ < n`. -/
@[to_additive sum_range_mul_eq_sum_sum /-- **A sum over `range (m * n)` is a double sum**:
`t = n t₁ + t₂` with `t₁ < m` and `t₂ < n`. -/]
theorem prod_range_mul_eq_prod_prod {M : Type*} [CommMonoid M] (m n : ℕ) (f : ℕ → M) :
    ∏ t ∈ range (m * n), f t = ∏ t₁ ∈ range m, ∏ t₂ ∈ range n, f (n * t₁ + t₂) := by
  rw [prod_range, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type, prod_range]
  refine Fintype.prod_congr _ _ fun t₁ ↦ ?_
  rw [prod_range]
  refine Fintype.prod_congr _ _ fun t₂ ↦ ?_
  rw [finProdFinEquiv_apply_val, add_comm]

end Finset
