import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inverse squares and their logarithms

The couplings `g` of [WL] enter through their inverse squares `g⁻²`, which the statement of
Theorem 1.5 writes with the integer exponent `-2`, and through the logarithms `log g⁻²`.  This
file collects the elementary inequalities about `x ↦ x ^ (-2 : ℤ)` and about powers of
logarithms which the files on the tubes, the stopping index, and the level threshold share.

## Main results

* `zpow_neg_two_le_zpow_neg_two`: `x ↦ x⁻²` is nonincreasing on the positive numbers.
* `one_le_zpow_neg_two`, `one_lt_zpow_neg_two`: `x⁻² ≥ 1` for `0 < x ≤ 1`.
* `inv_sqrt_zpow_neg_two`: `(x^{-1/2})⁻² = x`.
* `Real.sq_div_log_zpow_neg_two_le`: `x ↦ x² / log x⁻²` is nondecreasing on `(0, 1)`.
* `Real.rpow_le_of_le_add_log`: `μ^p ≤ c^e λ^p` if `μ ≤ λ + log c` and `p ≤ e λ`.
* `Nat.add_two_sq_le_four_mul_pow`: `(x + 2)² ≤ 4 L^x` for `L ≥ 3`.
-/

/-- `x⁻² = (x²)⁻¹`, for the integer exponent `-2`. -/
theorem zpow_neg_two_eq_inv_sq {α : Type*} [DivisionRing α] (x : α) :
    x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  rw [zpow_neg]
  norm_cast

section Field

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {x y : α}

/-- `x ↦ x⁻²` is nonincreasing on the positive numbers. -/
theorem zpow_neg_two_le_zpow_neg_two (hx : 0 < x) (hxy : x ≤ y) :
    y ^ (-2 : ℤ) ≤ x ^ (-2 : ℤ) := by
  rw [zpow_neg_two_eq_inv_sq, zpow_neg_two_eq_inv_sq]
  exact inv_anti₀ (pow_pos hx 2) (pow_le_pow_left₀ hx.le hxy 2)

/-- `x⁻² ≥ 1` for `0 < x ≤ 1`. -/
theorem one_le_zpow_neg_two (hx : 0 < x) (hx1 : x ≤ 1) : 1 ≤ x ^ (-2 : ℤ) := by
  rw [zpow_neg_two_eq_inv_sq]
  exact (one_le_inv₀ (pow_pos hx 2)).2 (pow_le_one₀ hx.le hx1)

/-- `x⁻² > 1` for `0 < x < 1`. -/
theorem one_lt_zpow_neg_two (hx : 0 < x) (hx1 : x < 1) : 1 < x ^ (-2 : ℤ) := by
  rw [zpow_neg_two_eq_inv_sq]
  exact (one_lt_inv₀ (pow_pos hx 2)).2 (pow_lt_one₀ hx.le hx1 two_ne_zero)

end Field

/-- `(x^{-1/2})⁻² = x` for `x ≥ 0`. -/
theorem inv_sqrt_zpow_neg_two {x : ℝ} (hx : 0 ≤ x) : ((√x)⁻¹) ^ (-2 : ℤ) = x := by
  rw [zpow_neg_two_eq_inv_sq, inv_pow, inv_inv, Real.sq_sqrt hx]

/-- `(x⁻²)^{-1/2} = x` for `x ≥ 0`. -/
theorem inv_sqrt_zpow_neg_two_self {x : ℝ} (hx : 0 ≤ x) : (√(x ^ (-2 : ℤ)))⁻¹ = x := by
  rw [zpow_neg_two_eq_inv_sq, ← inv_pow, Real.sqrt_sq (inv_nonneg.2 hx), inv_inv]

namespace Real

/-- `log ((g²)⁻¹) = log x` for `g = x^{-1/2}`. -/
theorem log_inv_sq_inv_sqrt {x : ℝ} (hx : 0 < x) : log (((√x)⁻¹) ^ 2)⁻¹ = log x := by
  rw [inv_pow, sq_sqrt hx.le, inv_inv]

/-- `x ↦ x² / log x⁻²` is nondecreasing on `(0, 1)`. -/
theorem sq_div_log_zpow_neg_two_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    x ^ 2 / log (x ^ (-2 : ℤ)) ≤ y ^ 2 / log (y ^ (-2 : ℤ)) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hlogy : 0 < log (y ^ (-2 : ℤ)) := log_pos (one_lt_zpow_neg_two hy0 hy)
  have hlog : log (y ^ (-2 : ℤ)) ≤ log (x ^ (-2 : ℤ)) :=
    log_le_log (zpow_pos hy0 _) (zpow_neg_two_le_zpow_neg_two hx hxy)
  exact div_le_div₀ (sq_nonneg y) (pow_le_pow_left₀ hx.le hxy 2) hlogy hlog

/-- If `μ ≤ λ + log c` with `c ≥ 1` and `p ≤ e λ`, then `μ^p ≤ c^e λ^p`: the step
`(1 + log c / λ)^p ≤ c^{p/λ}` of [WL] `eq:tube-log-first`. -/
theorem rpow_le_of_le_add_log {lam mu c p e : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hc : 1 ≤ c)
    (h : mu ≤ lam + log c) (hp : 0 ≤ p) (hpe : p ≤ e * lam) :
    mu ^ p ≤ c ^ e * lam ^ p := by
  have hc0 : 0 < c := by linarith
  have h1 : lam + log c ≤ lam * exp (log c / lam) := by
    have := add_one_le_exp (log c / lam)
    calc lam + log c = lam * (log c / lam + 1) := by field_simp; ring
      _ ≤ lam * exp (log c / lam) := mul_le_mul_of_nonneg_left this hlam.le
  have h2 : (lam * exp (log c / lam)) ^ p = lam ^ p * exp (log c / lam * p) := by
    rw [mul_rpow hlam.le (exp_pos _).le, ← exp_mul]
  have h3 : exp (log c / lam * p) = c ^ (p / lam) := by
    rw [rpow_def_of_pos hc0]
    congr 1
    ring
  have h4 : c ^ (p / lam) ≤ c ^ e := rpow_le_rpow_of_exponent_le hc ((div_le_iff₀ hlam).2 hpe)
  calc mu ^ p ≤ (lam * exp (log c / lam)) ^ p := rpow_le_rpow hmu (h.trans h1) hp
    _ = c ^ (p / lam) * lam ^ p := by rw [h2, h3, mul_comm]
    _ ≤ c ^ e * lam ^ p := mul_le_mul_of_nonneg_right h4 (rpow_nonneg hlam.le _)

end Real

/-- `(x + 2)² ≤ 4 L^x` for `L ≥ 3`: the inequality `x + 2 ≤ 2 L^{x/2}` of
[WL] `eq:depth-n-zero`. -/
theorem Nat.add_two_sq_le_four_mul_pow {L : ℕ} (hL : 3 ≤ L) (x : ℕ) :
    (x + 2) ^ 2 ≤ 4 * L ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : 3 * L ^ x ≤ L ^ (x + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hL
    have h2 : (x + 1 + 2) ^ 2 ≤ 3 * (x + 2) ^ 2 := by
      have e : 3 * (x + 2) ^ 2 = (x + 1 + 2) ^ 2 + (2 * x ^ 2 + 6 * x + 3) := by ring
      omega
    linarith
