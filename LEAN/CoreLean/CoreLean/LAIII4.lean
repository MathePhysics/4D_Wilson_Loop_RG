module

public import CoreLean.TacticBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # `prop:localised-action`(iii): the exponents of the constituents of the third kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind": "The set `□̂₀` consists of
at most `12⁴` cubes of `π_n`, and `#(Y) ⩽ 5⁴#(Y₀)`; so `#(Y₀ ∖ □̂₀) ⩾ 5^{−4}#(Y) − 12⁴`, and there are at most
`2^{#(Y)}` unions `Y₀ ⊂ Y`. Since `κ₁ − 1 ⩾ 5⁴(κ + 1 + log 2)`, `eq:constituent-expansion` gives
`Σ_{Y₀}|f_{□,Y₀}| ⩽ e^{12⁴κ₁}e^{−(κ+1)#(Y)}sup_s|f_□(s)|`", and "`#(Y)e^{−(κ+1)#(Y)} ⩽ e^{−κd_n(Y)}`".

* `third_kind_exp_le`: for one union, `e^{−(κ₁−1)#(Y₀∖□̂₀)} ⩽ e^{bκ₁}e^{−(κ+1+log 2)#(Y)}`, with `b ⩾ #(□̂₀)` (the core:
  `b = 12⁴`; `card_hat_cube0_le` gives `14⁴`, which changes only the constant `C(κ)`).
* `third_kind_sum_le`: the sum over a family of at most `2^{#(Y)}` unions, each with the bound of `third_kind_exp_le`,
  is at most `e^{bκ₁}e^{−(κ+1)#(Y)}`.
* `card_mul_exp_le`: `x e^{−(κ+1)x} ⩽ e^{−κd}` for `0 ⩽ d ⩽ x` and `0 ⩽ κ` (`x e^{−x} ⩽ 1`). -/

noncomputable section

namespace CoreLean
namespace RetainedUnit

/-- **The exponent of one union** (see the module documentation). -/
theorem third_kind_exp_le {κ κ₁ y y₀ s b : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hκ₁ : 1 ≤ κ₁)
    (hκκ : 5 ^ 4 * (κ + 1 + Real.log 2) ≤ κ₁ - 1) (hy : y ≤ 5 ^ 4 * y₀) (hs : y₀ - b ≤ s) (hs0 : 0 ≤ s) :
    Real.exp (-(κ₁ - 1) * s) ≤ Real.exp (b * κ₁) * Real.exp (-((κ + 1 + Real.log 2) * y)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc0 : 0 ≤ κ + 1 + Real.log 2 := by linarith only [hκ, hlog]
  -- `(κ + 1 + log 2)y ⩽ 5⁴(κ + 1 + log 2)y₀ ⩽ (κ₁ − 1)y₀ ⩽ (κ₁ − 1)(s + 12⁴)`
  have h1 : (κ + 1 + Real.log 2) * y ≤ (κ + 1 + Real.log 2) * (5 ^ 4 * y₀) := mul_le_mul_of_nonneg_left hy hc0
  have hy₀ : y₀ ≤ s + b := by linarith only [hs]
  have hk1 : 0 ≤ κ₁ - 1 := by linarith only [hκ₁]
  have h2 : (κ + 1 + Real.log 2) * (5 ^ 4 * y₀) = (5 ^ 4 * (κ + 1 + Real.log 2)) * y₀ := by ring
  rcases le_total 0 y₀ with hy0 | hy0
  · have h3 : (5 ^ 4 * (κ + 1 + Real.log 2)) * y₀ ≤ (κ₁ - 1) * y₀ := mul_le_mul_of_nonneg_right hκκ hy0
    have h4 : (κ₁ - 1) * y₀ ≤ (κ₁ - 1) * (s + b) := mul_le_mul_of_nonneg_left hy₀ hk1
    have h5 : (κ₁ - 1) * b ≤ b * κ₁ := by
      have e : (κ₁ - 1) * b = b * κ₁ - b := by ring
      linarith only [e, hb]
    have h6 : (κ₁ - 1) * (s + b) = (κ₁ - 1) * s + (κ₁ - 1) * b := by ring
    have h7 : -(κ₁ - 1) * s = -((κ₁ - 1) * s) := by ring
    rw [h7]
    linarith only [h1, h2, h3, h4, h5, h6]
  · -- `y₀ ⩽ 0`: then `y ⩽ 0` and the left side is at most `0`
    have h3 : (5 ^ 4 * (κ + 1 + Real.log 2)) * y₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hy0
    have h4 : 0 ≤ (κ₁ - 1) * s := mul_nonneg hk1 hs0
    have h5 : 0 ≤ b * κ₁ := mul_nonneg hb (by linarith only [hκ₁])
    have h7 : -(κ₁ - 1) * s = -((κ₁ - 1) * s) := by ring
    rw [h7]
    linarith only [h1, h2, h3, h4, h5]

/-- **The sum over the unions** (see the module documentation). -/
theorem third_kind_sum_le {ι : Type*} (U : Finset ι) {κ κ₁ y b : ℝ} (hU : (U.card : ℝ) ≤ 2 ^ y)
    (f : ι → ℝ) (hf : ∀ u ∈ U, f u ≤ Real.exp (b * κ₁) * Real.exp (-((κ + 1 + Real.log 2) * y))) :
    ∑ u ∈ U, f u ≤ Real.exp (b * κ₁) * Real.exp (-((κ + 1) * y)) := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hE : 0 ≤ Real.exp (b * κ₁) * Real.exp (-((κ + 1 + Real.log 2) * y)) := by positivity
  refine (mul_le_mul_of_nonneg_right hU hE).trans (le_of_eq ?_)
  -- `2^y e^{−(κ+1+log 2)y} = e^{−(κ+1)y}`
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show Real.exp (Real.log 2 * y) * (Real.exp (b * κ₁) * Real.exp (-((κ + 1 + Real.log 2) * y))) =
    Real.exp (b * κ₁) * (Real.exp (Real.log 2 * y) * Real.exp (-((κ + 1 + Real.log 2) * y))) by ring]
  rw [← Real.exp_add]
  congr 2
  ring

/-- **`x e^{−(κ+1)x} ⩽ e^{−κd}`** for `0 ⩽ d ⩽ x` and `0 ⩽ κ`. -/
theorem card_mul_exp_le {x d κ : ℝ} (hd0 : 0 ≤ d) (hdx : d ≤ x) (hκ : 0 ≤ κ) :
    x * Real.exp (-((κ + 1) * x)) ≤ Real.exp (-(κ * d)) := by
  have hx0 : 0 ≤ x := le_trans hd0 hdx
  -- `x ⩽ e^x`
  have hxe : x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith only [this]
  have e : Real.exp (-((κ + 1) * x)) = Real.exp (-(κ * x)) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h1 : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
    exact hxe
  have h2 : Real.exp (-(κ * x)) ≤ Real.exp (-(κ * d)) :=
    Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left hdx hκ])
  calc x * (Real.exp (-(κ * x)) * Real.exp (-x)) = Real.exp (-(κ * x)) * (x * Real.exp (-x)) := by ring
    _ ≤ Real.exp (-(κ * x)) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-(κ * d)) := by rw [mul_one]; exact h2

end RetainedUnit
end CoreLean
