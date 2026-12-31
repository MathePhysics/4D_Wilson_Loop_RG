module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.GroupWithZero.Basic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.InvSqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inverse squares and their logarithms

The couplings `g` of [WL] enter through their inverse squares `g⁻²`, which the statement of
Theorem 1.5 writes with the integer exponent `-2`, and through the logarithms `log g⁻²`.  This
file collects the elementary identities and inequalities about `x ↦ x ^ (-2 : ℤ)` and about
powers of logarithms which the files on the tubes, the stopping index, and the level threshold
share.

## Main results

* `CoreLean.WilsonLoop.inv_sqrt_zpow_neg_two`: `(x^{-1/2})⁻² = x`.
* `CoreLean.WilsonLoop.inv_sqrt_le_of_zpow_neg_two_le`: `x^{-1/2} ≤ γ` if `γ⁻² ≤ x`.
* `CoreLean.WilsonLoop.sq_div_log_zpow_neg_two_le`: `x ↦ x² / log x⁻²` is nondecreasing on
  `(0, 1)`.
* `CoreLean.WilsonLoop.rpow_le_of_le_add_log`: `μ^p ≤ c^e λ^p` if `μ ≤ λ + log c` and
  `p ≤ e λ`.

## Implementation notes

The monotonicity of `x ↦ x⁻²` on the positive numbers is the case `n = -2` of
`zpow_le_zpow_left_of_nonpos₀`
(`CoreLean.WilsonLoop.ForMathlib.Algebra.Order.GroupWithZero.Basic`), and `x⁻² ≥ 1`, `x⁻² > 1`
for `0 < x ≤ 1`, resp. `0 < x < 1`, are Mathlib's `one_le_zpow_of_nonpos₀` and
`one_lt_zpow_of_neg₀`.  The lemmas of this file are conveniences
for the couplings of [WL], not Mathlib candidates.
-/

@[expose] public section

open Real

namespace CoreLean

namespace WilsonLoop

/-- `x⁻² = (x²)⁻¹`, for the integer exponent `-2`. -/
theorem zpow_neg_two_eq_inv_sq {α : Type*} [DivisionRing α] (x : α) :
    x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  rw [zpow_neg]
  norm_cast

/-- `(x^{-1/2})⁻² = x` for `x ≥ 0`. -/
theorem inv_sqrt_zpow_neg_two {x : ℝ} (hx : 0 ≤ x) : ((√x)⁻¹) ^ (-2 : ℤ) = x := by
  rw [zpow_neg_two_eq_inv_sq, inv_pow, inv_inv, Real.sq_sqrt hx]

/-- `(x⁻²)^{-1/2} = x` for `x ≥ 0`. -/
theorem inv_sqrt_zpow_neg_two_self {x : ℝ} (hx : 0 ≤ x) : (√(x ^ (-2 : ℤ)))⁻¹ = x := by
  rw [zpow_neg_two_eq_inv_sq, ← inv_pow, Real.sqrt_sq (inv_nonneg.2 hx), inv_inv]

/-- **A coupling is at most `γ` if its inverse square is at least `γ⁻²`**: `x^{-1/2} ≤ γ` for
`γ > 0` and `γ⁻² ≤ x`.  This is the case `z = γ⁻²`, `c = 1` of `Real.inv_sqrt_le_mul_inv_sqrt`. -/
theorem inv_sqrt_le_of_zpow_neg_two_le {x γ : ℝ} (hγ : 0 < γ) (h : γ ^ (-2 : ℤ) ≤ x) :
    (√x)⁻¹ ≤ γ := by
  have := Real.inv_sqrt_le_mul_inv_sqrt ((zpow_pos hγ _).trans_le h) (zpow_pos hγ _) zero_le_one
    (by rwa [one_pow, one_mul])
  rwa [one_mul, inv_sqrt_zpow_neg_two_self hγ.le] at this

/-- `log ((g²)⁻¹) = log x` for `g = x^{-1/2}`. -/
theorem log_inv_sq_inv_sqrt {x : ℝ} (hx : 0 < x) : log (((√x)⁻¹) ^ 2)⁻¹ = log x := by
  rw [inv_pow, Real.sq_sqrt hx.le, inv_inv]

/-- `x ↦ x² / log x⁻²` is nondecreasing on `(0, 1)`. -/
theorem sq_div_log_zpow_neg_two_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    x ^ 2 / log (x ^ (-2 : ℤ)) ≤ y ^ 2 / log (y ^ (-2 : ℤ)) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hlogy : 0 < log (y ^ (-2 : ℤ)) := log_pos (one_lt_zpow_of_neg₀ hy0 hy (by norm_num))
  have hlog : log (y ^ (-2 : ℤ)) ≤ log (x ^ (-2 : ℤ)) :=
    log_le_log (zpow_pos hy0 _) (zpow_le_zpow_left_of_nonpos₀ (by norm_num) hx hxy)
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

end WilsonLoop

end CoreLean
