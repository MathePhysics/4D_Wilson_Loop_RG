module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A factor absorbed by one unit of an exponential rate

`x e^{-κ x} ≤ e^{-(κ - 1) x}` for all real `x` and `κ`: the factor `x` costs one unit of the
rate, since `x ≤ x + 1 ≤ e^x`.  With `d ≤ x`, `x ≥ 0` and `κ' ≥ κ + 1 ≥ 1`, this gives
`x e^{-κ' x} ≤ e^{-κ d}`.  In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`lem:deviation-test-action`) `x = #(Y)` is the number of cubes of a domain, whose number of bonds
is at most `8M⁴#(Y)`, and `d = d_n(Y) ≤ #(Y)` its linear size.

## Main statements

* `Real.mul_exp_neg_mul_le_exp_neg_sub_one_mul`: `x e^{-κ x} ≤ e^{-(κ - 1) x}`.
* `Real.exp_neg_mul_le_exp_neg_mul` compares two rates of exponential decay at the same
  nonnegative distance.
* `Real.mul_exp_neg_mul_le_exp_neg_mul`: `x e^{-κ' x} ≤ e^{-κ d}` for `x ≥ 0`, `κ ≥ 0`,
  `κ' ≥ κ + 1` and `d ≤ x`.
-/

@[expose] public section

namespace Real

/-- **`x e^{-κ x} ≤ e^{-(κ - 1) x}`** for all real `x` and `κ`: the factor `x` costs one unit of
the rate, since `x ≤ x + 1 ≤ e^x`. -/
theorem mul_exp_neg_mul_le_exp_neg_sub_one_mul (κ x : ℝ) :
    x * exp (-(κ * x)) ≤ exp (-((κ - 1) * x)) :=
  calc x * exp (-(κ * x)) ≤ exp x * exp (-(κ * x)) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp x]) (exp_pos _).le
    _ = exp (-((κ - 1) * x)) := by rw [← exp_add]; ring_nf

/-- At a nonnegative distance, increasing the decay rate decreases the exponential. -/
theorem exp_neg_mul_le_exp_neg_mul {δ δ' n : ℝ} (hδ : δ ≤ δ') (hn : 0 ≤ n) :
    exp (-δ' * n) ≤ exp (-δ * n) :=
  exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hδ) hn)

/-- **`x e^{-κ' x} ≤ e^{-κ d}`** for `x ≥ 0`, `κ ≥ 0`, `κ' ≥ κ + 1` and `d ≤ x`: the factor `x` is
absorbed by one unit of the rate (`mul_exp_neg_mul_le_exp_neg_sub_one_mul`). -/
theorem mul_exp_neg_mul_le_exp_neg_mul {κ κ' d x : ℝ} (hx : 0 ≤ x) (hκ : 0 ≤ κ)
    (hκ' : κ + 1 ≤ κ') (hd : d ≤ x) : x * exp (-(κ' * x)) ≤ exp (-(κ * d)) :=
  (mul_exp_neg_mul_le_exp_neg_sub_one_mul κ' x).trans <| exp_le_exp.2 <| neg_le_neg <|
    (mul_le_mul_of_nonneg_left hd hκ).trans <| mul_le_mul_of_nonneg_right (by linarith) hx

end Real
