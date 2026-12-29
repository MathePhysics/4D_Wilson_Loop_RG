module

public import Mathlib.Analysis.MeanInequalities

/-!
# Hölder's inequality against a constant

`Σ_{i ∈ s} x_i^{p-1} ≤ (card s)^{1/p} (Σ_{i ∈ s} x_i^p)^{(p-1)/p}` for `x ≥ 0` and `p > 1`
(`Real.sum_rpow_sub_one_le`): Mathlib's weighted Hölder inequality
`Real.inner_le_weight_mul_Lp_of_nonneg` with the weights `1`, the function `x^{p-1}` and the
exponent `p/(p-1)`.  It bounds the derivative `Re Tr(A^{p-1} Y)` of the Schatten `p`-norm of a
Hermitian matrix (`Matrix.IsHermitian.abs_fderiv_re_trace_pow_rpow_apply_le`).

## Main statements

* `Real.sum_rpow_sub_one_le`: `Σ x_i^{p-1} ≤ (card s)^{1/p} (Σ x_i^p)^{(p-1)/p}`.
-/

@[expose] public section

open Finset

/-- **Hölder's inequality against a constant**: for `x ≥ 0` on `s` and `p > 1`,
`Σ x_i^{p-1} ≤ (card s)^{1/p} (Σ x_i^p)^{(p-1)/p}`; the weighted Hölder inequality
`Real.inner_le_weight_mul_Lp_of_nonneg` with the weights `1` and the exponent `p/(p-1)`. -/
theorem Real.sum_rpow_sub_one_le {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) {p : ℝ} (hp : 1 < p) :
    ∑ i ∈ s, x i ^ (p - 1) ≤ (s.card : ℝ) ^ (1 / p) * (∑ i ∈ s, x i ^ p) ^ ((p - 1) / p) := by
  classical
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq : 1 ≤ p / (p - 1) := by rw [le_div_iff₀ hp1]; linarith
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s hq (fun _ ↦ 1)
    (fun i ↦ if i ∈ s then x i ^ (p - 1) else 0) (fun _ ↦ zero_le_one)
    fun i ↦ by split_ifs with hi; exacts [Real.rpow_nonneg (hx i hi) _, le_rfl]
  have e1 : (1 : ℝ) - (p - 1) / p = 1 / p := by field_simp; ring
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, inv_div, e1] at h
  calc ∑ i ∈ s, x i ^ (p - 1) = ∑ i ∈ s, if i ∈ s then x i ^ (p - 1) else 0 :=
        sum_congr rfl fun i hi ↦ by simp [hi]
    _ ≤ _ := h
    _ = _ := by
        congr 2
        refine sum_congr rfl fun i hi ↦ ?_
        simp only [hi, ite_true, ← Real.rpow_mul (hx i hi), mul_div_cancel₀ _ hp1.ne']
