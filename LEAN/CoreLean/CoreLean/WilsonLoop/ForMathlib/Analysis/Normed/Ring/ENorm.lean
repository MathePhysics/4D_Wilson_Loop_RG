module

public import Mathlib.Analysis.RCLike.Basic

/-!
# The extended norm of products and of quotients by natural numbers

## Main statements

* `eNorm_prod`: the extended norm of a finite product is the product of the extended norms, as
  Mathlib's `norm_prod` and `nnNorm_prod`.
* `eNorm_div_natCast_le`: division by a natural number does not increase the extended norm.

## Implementation notes

In Mathlib `eNorm_prod` belongs next to `nnNorm_prod` in `Mathlib/Analysis/Normed/Ring/Basic.lean`,
and `eNorm_div_natCast_le` next to `RCLike.norm_natCast` in `Mathlib/Analysis/RCLike/Basic.lean`.
-/

public section

open Finset

/-- The extended norm of a finite product is the product of the extended norms. -/
@[simp]
theorem eNorm_prod {ι R : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R]
    (s : Finset ι) (f : ι → R) : ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  simp only [eNorm, nnNorm_prod, ENNReal.ofNNReal_finsetProd]

/-- Division by a natural number does not increase the extended norm, also for the number zero. -/
theorem eNorm_div_natCast_le {K : Type*} [RCLike K] (z : K) (n : ℕ) : ‖z / n‖ₑ ≤ ‖z‖ₑ := by
  rw [eNorm_le_iff_norm_le, norm_div, RCLike.norm_natCast]
  exact div_nat_le_self_of_nonneg (norm_nonneg z) n
