module

public import Mathlib.Analysis.Complex.Exponential

/-!
# A power times a decaying exponential is bounded

## Main statements

* `Real.one_add_pow_mul_exp_neg_le`: `(1 + s)^p e^{-εs} ≤ p! ε^{-p} e^ε` for `s ≥ 0` and `ε > 0`.
* `Real.pow_add_mul_exp_neg_le`: `x^{m+k} e^{-δx} ≤ k! c^{-k} e^c x^m e^{-δ'x}` for `δ' + c ≤ δ`: a
  part `c` of a rate absorbs a power.
* `Real.exists_mul_pow_mul_exp_neg_le_exp_neg`: `A M^n e^{-aM} ≤ e^{-t}` for `M ≥ K (1 + t)`: the
  threshold beyond which a power times a decaying exponential is below `e^{-t}` is linear in `t`.
-/

@[expose] public section

namespace Real

/-- **`(1 + s)^p e^{-εs} ≤ p! ε^{-p} e^ε`** for `s ≥ 0` and `ε > 0`: one term of the series of
`e^{ε(1 + s)}` (`Real.pow_div_factorial_le_exp`). -/
theorem one_add_pow_mul_exp_neg_le (p : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    (1 + s) ^ p * exp (-(ε * s)) ≤ p.factorial / ε ^ p * exp ε := by
  have h := pow_div_factorial_le_exp (ε * (1 + s)) (by positivity) p
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have h' : (1 + s) ^ p ≤ p.factorial / ε ^ p * exp (ε * (1 + s)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc (1 + s) ^ p * exp (-(ε * s))
      ≤ p.factorial / ε ^ p * exp (ε * (1 + s)) * exp (-(ε * s)) := by gcongr
    _ = p.factorial / ε ^ p * exp ε := by
        rw [mul_assoc, ← exp_add]
        ring_nf

/-- **A part of a rate absorbs a power**: `x^{m+k} e^{-δx} ≤ k! c^{-k} e^c · x^m e^{-δ'x}` for
`x ≥ 0`, `c > 0` and `δ' + c ≤ δ` (`one_add_pow_mul_exp_neg_le`). -/
theorem pow_add_mul_exp_neg_le (m k : ℕ) {c δ δ' x : ℝ} (hc : 0 < c) (hδ : δ' + c ≤ δ)
    (hx : 0 ≤ x) :
    x ^ (m + k) * exp (-(δ * x)) ≤ k.factorial / c ^ k * exp c * (x ^ m * exp (-(δ' * x))) := by
  have h₁ : x ^ k * exp (-(c * x)) ≤ k.factorial / c ^ k * exp c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one) k)
      (exp_pos _).le).trans (one_add_pow_mul_exp_neg_le k hc hx)
  have h₂ : exp (-(δ * x)) ≤ exp (-(δ' * x)) * exp (-(c * x)) := by
    rw [← exp_add, exp_le_exp]
    nlinarith
  calc x ^ (m + k) * exp (-(δ * x)) ≤ x ^ m * exp (-(δ' * x)) * (x ^ k * exp (-(c * x))) := by
        rw [pow_add]
        have := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ x ^ m * x ^ k)
        linarith
    _ ≤ x ^ m * exp (-(δ' * x)) * (k.factorial / c ^ k * exp c) := by gcongr
    _ = _ := mul_comm _ _

/-- **A power times a decaying exponential is below `e^{-t}` beyond a threshold linear in `t`**:
for `a > 0` there is `K > 0` with `A M^n e^{-aM} ≤ e^{-t}` whenever `t ≥ 0` and `M ≥ K (1 + t)`.
It is the quantitative form of `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` which bounds the
least `M` with `A M^n e^{-aM} ≤ x` by `K (1 + log x⁻¹)`. -/
theorem exists_mul_pow_mul_exp_neg_le_exp_neg (A : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃t M : ℝ⦄, 0 ≤ t → K * (1 + t) ≤ M →
      A * M ^ n * exp (-(a * M)) ≤ exp (-t) := by
  set B := max 1 (max A 0 * (n.factorial / (a / 2) ^ n * exp (a / 2))) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨2 / a * B, by positivity, fun t M ht hKM ↦ ?_⟩
  have ha2 : 0 < a / 2 := half_pos ha
  have hM : 0 ≤ M := (by positivity : (0 : ℝ) ≤ 2 / a * B * (1 + t)).trans hKM
  -- `M^n e^{-aM/2} ≤ n! (a/2)^{-n} e^{a/2}`
  have h₁ : M ^ n * exp (-(a / 2 * M)) ≤ n.factorial / (a / 2) ^ n * exp (a / 2) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM (le_add_of_nonneg_left zero_le_one) n)
      (exp_pos _).le).trans (one_add_pow_mul_exp_neg_le n ha2 hM)
  -- `B e^{-aM/2} ≤ e^{-t}`, since `aM/2 - t ≥ B`
  have h₂ : B * exp (-(a / 2 * M)) ≤ exp (-t) := by
    have hM' : t + B ≤ a / 2 * M := by
      have := mul_le_mul_of_nonneg_left hKM ha2.le
      have e : a / 2 * (2 / a * B * (1 + t)) = B * (1 + t) := by field_simp
      nlinarith
    have h := add_one_le_exp (a / 2 * M - t)
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub, show -t - -(a / 2 * M) = a / 2 * M - t by ring]
    linarith
  have e : exp (-(a * M)) = exp (-(a / 2 * M)) * exp (-(a / 2 * M)) := by
    rw [← exp_add]
    ring_nf
  calc A * M ^ n * exp (-(a * M))
      = A * (M ^ n * exp (-(a / 2 * M))) * exp (-(a / 2 * M)) := by rw [e]; ring
    _ ≤ max A 0 * (M ^ n * exp (-(a / 2 * M))) * exp (-(a / 2 * M)) := by
        gcongr
        exact le_max_left _ _
    _ ≤ B * exp (-(a / 2 * M)) := by
        gcongr
        exact (mul_le_mul_of_nonneg_left h₁ (le_max_right _ _)).trans (le_max_right _ _)
    _ ≤ exp (-t) := h₂

end Real
