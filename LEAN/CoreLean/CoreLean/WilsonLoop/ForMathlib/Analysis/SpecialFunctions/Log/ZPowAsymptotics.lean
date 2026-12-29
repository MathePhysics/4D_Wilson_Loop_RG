module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithms of negative powers at zero, and logarithms against powers at infinity

A smallness condition on a coupling `g > 0` is often a condition on `log g⁻²`, which tends to
infinity as `g → 0⁺`.  This file has that limit for every negative integer power, and the
comparison of the logarithm in a base `b` with a positive power for large `x`.

## Main statements

* `Real.tendsto_log_zpow_nhdsGT_zero_atTop`: `log (x ^ n) → ∞` as `x → 0⁺`, for `n < 0`.
* `Real.isLittleO_logb_rpow_atTop`: `log_b x = o(x ^ r)` as `x → ∞`, for `r > 0`.
* `Real.eventually_add_mul_logb_le_rpow`: `a + c log_b x ≤ x ^ r` for all large `x`, if `r > 0`.

Mathlib candidate, for `Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean`.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Real

/-- `log (x ^ n) → ∞` as `x → 0⁺`, for a negative integer `n`. -/
theorem tendsto_log_zpow_nhdsGT_zero_atTop {n : ℤ} (hn : n < 0) :
    Tendsto (fun x : ℝ ↦ log (x ^ n)) (𝓝[>] 0) atTop :=
  tendsto_log_atTop.comp (tendsto_zpow_nhdsGT_zero_atTop hn)

/-- **`log_b x = o(x ^ r)` as `x → ∞`**, for `r > 0` and every base `b`
(`isLittleO_log_rpow_atTop` for the natural logarithm). -/
theorem isLittleO_logb_rpow_atTop (b : ℝ) {r : ℝ} (hr : 0 < r) :
    logb b =o[atTop] fun x ↦ x ^ r :=
  ((isLittleO_log_rpow_atTop hr).const_mul_left (log b)⁻¹).congr_left fun x ↦ by
    rw [logb, div_eq_inv_mul]

/-- **A logarithm is below every positive power**: `a + c log_b x ≤ x ^ r` for all large `x`, if
`r > 0`. -/
theorem eventually_add_mul_logb_le_rpow (a b c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in atTop, a + c * logb b x ≤ x ^ r := by
  have h : (fun _ : ℝ ↦ a) =o[atTop] fun x : ℝ ↦ x ^ r :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hr)))
  filter_upwards [(h.add ((isLittleO_logb_rpow_atTop b hr).const_mul_left c)).bound one_pos,
    eventually_ge_atTop 0] with x hx hx0
  rw [one_mul, norm_of_nonneg (rpow_nonneg hx0 r)] at hx
  exact (le_norm_self _).trans hx

end Real
