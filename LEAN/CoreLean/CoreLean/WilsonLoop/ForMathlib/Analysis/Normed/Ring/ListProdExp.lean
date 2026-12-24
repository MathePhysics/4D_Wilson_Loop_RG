module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Exponential bounds on the norms of products in a normed ring

If `‖f i‖ ≤ e^{g i}` for the factors of an ordered product in a seminormed ring with `‖1‖ ≤ 1`,
then `‖∏ f i‖ ≤ e^{∑ g i}`.  This is the form in which bounds on transports along paths are
multiplied: no factor needs a norm at least `1`, and the ring need not satisfy `‖1‖ = 1` (the
matrices of size `0`).

## Main statements

* `List.norm_prod_map_le_exp_sum`: `‖(l.map f).prod‖ ≤ exp (l.map g).sum`.
-/

namespace List

variable {ι R : Type*} [SeminormedRing R]

/-- **The norm of an ordered product is at most the exponential of the sum of the exponents**:
`‖f i₁ ⋯ f iₘ‖ ≤ e^{g i₁ + ⋯ + g iₘ}` if `‖f i‖ ≤ e^{g i}` for each factor, in a seminormed ring
with `‖1‖ ≤ 1`. -/
theorem norm_prod_map_le_exp_sum (h1 : ‖(1 : R)‖ ≤ 1) {f : ι → R} {g : ι → ℝ} :
    ∀ {l : List ι}, (∀ i ∈ l, ‖f i‖ ≤ Real.exp (g i)) →
      ‖(l.map f).prod‖ ≤ Real.exp (l.map g).sum
  | [], _ => by simpa using h1
  | i :: l, h => by
    rw [map_cons, prod_cons, map_cons, sum_cons, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (h i mem_cons_self)
      (norm_prod_map_le_exp_sum h1 fun j hj ↦ h j (mem_cons_of_mem _ hj)) (norm_nonneg _)
      (Real.exp_pos _).le)

end List
