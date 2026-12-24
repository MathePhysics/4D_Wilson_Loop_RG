module

public import CoreLean.TacticBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # `lem:near-data-differences`: the arithmetic of the three bounds

With `x = a_j/a_n ∈ (0, 1]`, `ma₀ = a_j`, `m/L^n = x`, `a₀ ⩽ a_j ⩽ a_n ⩽ a_{n+1}`, `α_* = α + γ ⩽ 1`, `0 ⩽ β ⩽ 2`, and
`G = α/a_n² + γ/a_{n+1}² ⩽ α_*/a_n²`, `H ⩽ (α_*/a_n²)x^β`, the explicit bounds of `near_data_raw` are at most
`2904C·x·α_*`, `2904C·x²·α_*`, `2904C·x^{2+β}·α_*` (`near_data_arith`): `a_j²G ⩽ x²α_*`, `a_j⁴G² ⩽ x⁴α_*² ⩽ x^{2+β}α_*`,
`a_j²H ⩽ x^{2+β}α_*`. -/

noncomputable section

namespace CoreLean
namespace NearDataArith

/-- **The arithmetic of the three bounds** (see the module documentation). -/
theorem near_data_arith {a an an1 a0 m Ln Ln1 C α γ β : ℝ} (ha0 : 0 < a0) (ha0a : a0 ≤ a) (haan : a ≤ an)
    (hann1 : an ≤ an1) (hma : m * a0 = a) (hm0 : 0 ≤ m) (hLn : 0 < Ln) (hLn1 : Ln ≤ Ln1) (hx : m / Ln = a / an)
    (hC : 0 ≤ C) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (h1 : α + γ ≤ 1) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    C * (a * (9 * (α / an) + γ / an1)) ≤ 2904 * C * (a / an) * (α + γ) ∧
    C * (a * (m * (18 * a0 * (α / an ^ 2 + γ / an1 ^ 2)))) ≤ 2904 * C * (a / an) ^ 2 * (α + γ) ∧
    C * (a ^ 2 * ((m * (18 * a0 * (α / an ^ 2 + γ / an1 ^ 2))) * (m * (18 * a0 * (α / an ^ 2 + γ / an1 ^ 2))))) +
      C * (a * (m * (2560 * a0 * (m * (a0 * (α / an ^ 2 + γ / an1 ^ 2))) * (a0 * (α / an ^ 2 + γ / an1 ^ 2)) +
        20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β))))) ≤
      2904 * C * (a / an) ^ (2 + β) * (α + γ) := by
  have ha : 0 < a := ha0.trans_le ha0a
  have han : 0 < an := ha.trans_le haan
  have han1 : 0 < an1 := han.trans_le hann1
  set s := α + γ with hs
  have hs0 : 0 ≤ s := by positivity
  set x := a / an with hxdef
  have hx0 : 0 < x := div_pos ha han
  have hx1 : x ≤ 1 := (div_le_one han).2 haan
  -- `G ⩽ s/a_n²`
  set G := α / an ^ 2 + γ / an1 ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  have hGs : G ≤ s / an ^ 2 := by
    have : γ / an1 ^ 2 ≤ γ / an ^ 2 := div_le_div_of_nonneg_left hγ (by positivity) (pow_le_pow_left₀ han.le hann1 2)
    calc G ≤ α / an ^ 2 + γ / an ^ 2 := by linarith
      _ = s / an ^ 2 := by rw [hs]; ring
  have haG : a ^ 2 * G ≤ x ^ 2 * s := by
    calc a ^ 2 * G ≤ a ^ 2 * (s / an ^ 2) := mul_le_mul_of_nonneg_left hGs (by positivity)
      _ = x ^ 2 * s := by rw [hxdef]; field_simp
  -- `m·a₀G = aG`
  have hmG : m * (18 * a0 * G) = 18 * (a * G) := by rw [← hma]; ring
  -- the powers of `x`
  have hx4 : x ^ 4 ≤ x ^ (2 + β) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by push_cast; linarith)
  have hx2β : x ^ 2 * x ^ β = x ^ (2 + β) := by
    rw [Real.rpow_add hx0, Real.rpow_two]
  have hx2 : x ^ (2 + β) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
  have hxβ0 : 0 ≤ x ^ β := Real.rpow_nonneg hx0.le _
  have hxs : s * s ≤ s := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- `a(9α/a_n + γ/a_{n+1}) ⩽ 9xs`
    have h : a * (9 * (α / an) + γ / an1) ≤ 9 * x * s := by
      have : γ / an1 ≤ γ / an := div_le_div_of_nonneg_left hγ han hann1
      calc a * (9 * (α / an) + γ / an1) ≤ a * (9 * (α / an) + 9 * (γ / an)) := by
            apply mul_le_mul_of_nonneg_left _ ha.le
            have : γ / an ≤ 9 * (γ / an) := by
              have : 0 ≤ γ / an := by positivity
              linarith
            linarith
        _ = 9 * x * s := by rw [hxdef, hs]; field_simp
    have : 9 * x * s ≤ 2904 * x * s := by nlinarith
    calc C * (a * (9 * (α / an) + γ / an1)) ≤ C * (9 * x * s) := mul_le_mul_of_nonneg_left h hC
      _ ≤ C * (2904 * x * s) := mul_le_mul_of_nonneg_left this hC
      _ = 2904 * C * x * s := by ring
  · rw [hmG]
    have : a * (18 * (a * G)) ≤ 2904 * (x ^ 2 * s) := by nlinarith
    calc C * (a * (18 * (a * G))) ≤ C * (2904 * (x ^ 2 * s)) := mul_le_mul_of_nonneg_left this hC
      _ = 2904 * C * x ^ 2 * s := by ring
  · rw [hmG]
    -- the first term: `a²(18aG)² = 324(a²G)² ⩽ 324x⁴s² ⩽ 324x^{2+β}s`
    have t1 : a ^ 2 * (18 * (a * G) * (18 * (a * G))) ≤ 324 * (x ^ (2 + β) * s) := by
      have e : a ^ 2 * (18 * (a * G) * (18 * (a * G))) = 324 * (a ^ 2 * G) ^ 2 := by ring
      rw [e]
      have h2 : (a ^ 2 * G) ^ 2 ≤ (x ^ 2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) haG 2
      have h3 : (x ^ 2 * s) ^ 2 ≤ x ^ (2 + β) * s := by
        have : (x ^ 2 * s) ^ 2 = x ^ 4 * (s * s) := by ring
        rw [this]
        calc x ^ 4 * (s * s) ≤ x ^ (2 + β) * (s * s) := mul_le_mul_of_nonneg_right hx4 (by positivity)
          _ ≤ x ^ (2 + β) * s := mul_le_mul_of_nonneg_left hxs (Real.rpow_nonneg hx0.le _)
      nlinarith
    -- the second term: `m·2560a₀(ma₀G)(a₀G) = 2560a²a₀G²`, times `a`: `⩽ 2560a⁴G² ⩽ 2560x^{2+β}s`
    have t2 : a * (m * (2560 * a0 * (m * (a0 * G)) * (a0 * G))) ≤ 2560 * (x ^ (2 + β) * s) := by
      have e : a * (m * (2560 * a0 * (m * (a0 * G)) * (a0 * G))) = 2560 * (a0 * a) * (a * G) ^ 2 := by
        rw [← hma]; ring
      rw [e]
      have h2 : (a0 * a) * (a * G) ^ 2 ≤ (a ^ 2 * G) ^ 2 := by
        have : (a ^ 2 * G) ^ 2 = (a * a) * (a * G) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha0a ha.le) (by positivity)
      have h3 : (a ^ 2 * G) ^ 2 ≤ x ^ (2 + β) * s := by
        have h4 : (a ^ 2 * G) ^ 2 ≤ (x ^ 2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) haG 2
        have : (x ^ 2 * s) ^ 2 = x ^ 4 * (s * s) := by ring
        rw [this] at h4
        calc (a ^ 2 * G) ^ 2 ≤ x ^ 4 * (s * s) := h4
          _ ≤ x ^ (2 + β) * (s * s) := mul_le_mul_of_nonneg_right hx4 (by positivity)
          _ ≤ x ^ (2 + β) * s := mul_le_mul_of_nonneg_left hxs (Real.rpow_nonneg hx0.le _)
      have := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num : (0 : ℝ) ≤ 2560)
      linarith only [this]
    -- the third term: `m·20a₀H = 20aH`, times `a`: `20a²H ⩽ 20x^{2+β}s`
    have hmLn1 : (m / Ln1) ^ β ≤ (m / Ln) ^ β :=
      Real.rpow_le_rpow (div_nonneg hm0 (hLn.le.trans hLn1)) (div_le_div_of_nonneg_left hm0 hLn hLn1) hβ0
    have hHs : (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β) ≤ s / an ^ 2 * x ^ β := by
      have hx' : (m / Ln) ^ β = x ^ β := by rw [hx]
      have hb : (m / Ln1) ^ β ≤ x ^ β := hmLn1.trans (le_of_eq hx')
      have hg : γ / an1 ^ 2 ≤ γ / an ^ 2 := div_le_div_of_nonneg_left hγ (by positivity) (pow_le_pow_left₀ han.le hann1 2)
      have hm1 : γ / an1 ^ 2 * (m / Ln1) ^ β ≤ γ / an ^ 2 * x ^ β :=
        mul_le_mul hg hb (Real.rpow_nonneg (div_nonneg hm0 (hLn.le.trans hLn1)) _) (by positivity)
      have e : α / an ^ 2 * x ^ β + γ / an ^ 2 * x ^ β = s / an ^ 2 * x ^ β := by rw [hs]; ring
      rw [hx']
      exact (add_le_add le_rfl hm1).trans (le_of_eq e)
    have t3 : a * (m * (20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β)))) ≤ 20 * (x ^ (2 + β) * s) := by
      have e : a * (m * (20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β)))) = 20 * (a ^ 2 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β)) := by rw [← hma]; ring
      rw [e]
      have : a ^ 2 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β) ≤ x ^ (2 + β) * s := by
        calc a ^ 2 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β) ≤ a ^ 2 * (s / an ^ 2 * x ^ β) := mul_le_mul_of_nonneg_left hHs (by positivity)
          _ = x ^ 2 * x ^ β * s := by rw [hxdef]; field_simp
          _ = x ^ (2 + β) * s := by rw [hx2β]
      linarith only [this]
    have hsplit : a * (m * (2560 * a0 * (m * (a0 * G)) * (a0 * G) + 20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β)))) =
        a * (m * (2560 * a0 * (m * (a0 * G)) * (a0 * G))) + a * (m * (20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β)))) := by ring
    rw [hsplit]
    have hsum : a ^ 2 * (18 * (a * G) * (18 * (a * G))) +
        (a * (m * (2560 * a0 * (m * (a0 * G)) * (a0 * G))) + a * (m * (20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β))))) ≤
        2904 * (x ^ (2 + β) * s) :=
      (add_le_add t1 (add_le_add t2 t3)).trans (le_of_eq (by ring))
    calc C * (a ^ 2 * (18 * (a * G) * (18 * (a * G)))) +
          C * (a * (m * (2560 * a0 * (m * (a0 * G)) * (a0 * G))) + a * (m * (20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β)))))
        = C * (a ^ 2 * (18 * (a * G) * (18 * (a * G))) +
          (a * (m * (2560 * a0 * (m * (a0 * G)) * (a0 * G))) + a * (m * (20 * (a0 * (α / an ^ 2 * (m / Ln) ^ β + γ / an1 ^ 2 * (m / Ln1) ^ β)))))) := by ring
      _ ≤ C * (2904 * (x ^ (2 + β) * s)) := mul_le_mul_of_nonneg_left hsum hC
      _ = 2904 * C * x ^ (2 + β) * s := by ring

end NearDataArith
end CoreLean

end
