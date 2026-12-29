module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotics of real powers: the product rule

For a nonnegative function `u`, `u^a u^b ≤ u^(a + b)` pointwise (`Real.le_rpow_add`, with
equality where `u ≠ 0`).  As an `Asymptotics.IsBigO` bound this lets the exponents of a product of
powers of one function be added along any filter.

## Main statements

* `isBigO_rpow_mul_rpow`: `u^a u^b = O(u^(a + b))` for `u ≥ 0`.

Mathlib candidate, for `Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean`.
-/

@[expose] public section

open Asymptotics Filter

/-- **The product rule for the powers of one nonnegative function**, `u^a u^b = O(u^(a + b))`
along every filter (`Real.le_rpow_add`). -/
theorem isBigO_rpow_mul_rpow {α : Type*} {l : Filter α} {u : α → ℝ} (hu : ∀ y, 0 ≤ u y)
    (a b : ℝ) : (fun y ↦ u y ^ a * u y ^ b) =O[l] fun y ↦ u y ^ (a + b) :=
  IsBigO.of_bound 1 <| Eventually.of_forall fun y ↦ by
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hu y) _)
      (Real.rpow_nonneg (hu y) _)), Real.norm_of_nonneg (Real.rpow_nonneg (hu y) _)]
    exact Real.le_rpow_add (hu y) a b
