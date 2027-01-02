module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Convex

/-!
# Differences of products `e^z ∏ a_i`

The integrand of a component measure is an exponential times finitely many insertions.  These
bounds compare two such products factor by factor ("telescoping").

## Main statements

* `Complex.norm_exp_sub_exp_le_of_re_le`: `‖e^z - e^w‖ ≤ e^ρ ‖z - w‖` if `Re z, Re w ≤ ρ`.
* `Real.exp_mul_prod_mul_one_add_le`: `e^{u₀} ∏ (m_i (1 + u_i)) ≤ e ∏ m_i` for `u₀ + ∑ u_i ≤ 1`.
* `Finset.norm_prod_sub_prod_le_prod_mul_sum`: `‖∏ a - ∏ b‖ ≤ (∏ c) ∑ d` if `‖a_i‖, ‖b_i‖ ≤ c_i`
  and `‖a_i - b_i‖ ≤ c_i d_i`; the case `c = 1` is `Finset.norm_prod_sub_prod_le`.
* `Complex.norm_exp_mul_prod_sub_le`: the two together.

## Implementation notes

Mathlib candidates: the first for `Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean`, the second
for `Mathlib/Analysis/Normed/Field/Basic.lean`.

## References

Supplement, `eq:common-integral` and the proof of `eq:integral-distance`.
-/

public section

open Finset

/-- The exponential on a half-plane: `‖e^z - e^w‖ ≤ e^ρ ‖z - w‖` if `Re z, Re w ≤ ρ`. -/
theorem Complex.norm_exp_sub_exp_le_of_re_le {z w : ℂ} {ρ : ℝ} (hz : z.re ≤ ρ) (hw : w.re ≤ ρ) :
    ‖exp z - exp w‖ ≤ Real.exp ρ * ‖z - w‖ := by
  refine (convex_halfSpace_re_le ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := exp)
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) (fun x hx ↦ ?_) hw hz
  rw [norm_exp]
  exact Real.exp_le_exp.2 hx

/-- `e^{u₀} ∏ (m_i (1 + u_i)) ≤ e ∏ m_i` for `u₀ + ∑ u_i ≤ 1`. -/
theorem Real.exp_mul_prod_mul_one_add_le {ι : Type*} [Fintype ι] {u₀ : ℝ} {m u : ι → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, 0 ≤ u i) (h1 : u₀ + ∑ i, u i ≤ 1) :
    Real.exp u₀ * ∏ i, m i * (1 + u i) ≤ Real.exp 1 * ∏ i, m i := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm i
  calc Real.exp u₀ * ∏ i, m i * (1 + u i)
      = Real.exp u₀ * (∏ i, (1 + u i)) * ∏ i, m i := by rw [prod_mul_distrib]; ring
    _ ≤ Real.exp u₀ * Real.exp (∑ i, u i) * ∏ i, m i := by
        gcongr
        exact Real.prod_one_add_le_exp_sum _ hu
    _ ≤ Real.exp 1 * ∏ i, m i := by
        rw [← Real.exp_add]
        gcongr

/-- **Two products of factors of norms at most `c_i`** which differ by at most `c_i d_i` differ by
at most `(∏ c_i) ∑ d_i`. -/
theorem Finset.norm_prod_sub_prod_le_prod_mul_sum {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι)
    {a b : ι → 𝕜} {c d : ι → ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ c i) (hb : ∀ i ∈ s, ‖b i‖ ≤ c i)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ c i * d i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (∏ i ∈ s, c i) * ∑ i ∈ s, d i := by
  by_cases h0 : ∃ i ∈ s, c i = 0
  · obtain ⟨i, hi, h⟩ := h0
    have ha0 : a i = 0 := norm_le_zero_iff.1 (h ▸ ha i hi)
    have hb0 : b i = 0 := norm_le_zero_iff.1 (h ▸ hb i hi)
    simp [prod_eq_zero hi ha0, prod_eq_zero hi hb0, prod_eq_zero hi h]
  push Not at h0
  have hc (i) (hi : i ∈ s) : 0 < c i := ((norm_nonneg _).trans (ha i hi)).lt_of_ne' (h0 i hi)
  have hn (i) (hi : i ∈ s) : ‖(c i : 𝕜)‖ = c i := RCLike.norm_of_nonneg (hc i hi).le
  have hscale (f : ι → 𝕜) : ∏ i ∈ s, f i = (∏ i ∈ s, (c i : 𝕜)) * ∏ i ∈ s, f i / c i := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ (mul_div_cancel₀ _ ?_).symm
    exact RCLike.ofReal_ne_zero.2 (h0 i hi)
  have h1 {x : 𝕜} {y : ℝ} (i) (hi : i ∈ s) (hx : ‖x‖ ≤ c i * y) : ‖x / c i‖ ≤ y := by
    rwa [norm_div, hn i hi, div_le_iff₀' (hc i hi)]
  rw [hscale a, hscale b, ← mul_sub, norm_mul, norm_prod, prod_congr rfl hn]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i hi ↦ (hc i hi).le)
  refine (norm_prod_sub_prod_le s (fun i hi ↦ h1 i hi (by simpa using ha i hi))
    fun i hi ↦ h1 i hi (by simpa using hb i hi)).trans (sum_le_sum fun i hi ↦ ?_)
  rw [← sub_div]
  exact h1 i hi (hab i hi)

/-- **Telescoping for `e^z ∏ a_i`** (Supplement, the proof of `eq:integral-distance`), with a common
bound `H` of the two exponentials. -/
theorem Complex.norm_exp_mul_prod_sub_le {ι : Type*} (s : Finset ι) {z w : ℂ} {a b : ι → ℂ}
    {c d : ι → ℝ} {H δ : ℝ} (hz : Real.exp z.re ≤ H) (hw : Real.exp w.re ≤ H) (hzw : ‖z - w‖ ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ c i) (hb : ∀ i ∈ s, ‖b i‖ ≤ c i)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ c i * d i) :
    ‖exp z * ∏ i ∈ s, a i - exp w * ∏ i ∈ s, b i‖ ≤
      H * (∏ i ∈ s, c i) * (δ + ∑ i ∈ s, d i) := by
  have hH : 0 < H := (Real.exp_pos _).trans_le hz
  have hA : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, c i := by
    rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ha
  have hE : ‖exp z - exp w‖ ≤ H * δ := by
    have h := norm_exp_sub_exp_le_of_re_le ((Real.le_log_iff_exp_le hH).2 hz)
      ((Real.le_log_iff_exp_le hH).2 hw)
    rw [Real.exp_log hH] at h
    exact h.trans (by gcongr)
  calc ‖exp z * ∏ i ∈ s, a i - exp w * ∏ i ∈ s, b i‖
      = ‖(exp z - exp w) * ∏ i ∈ s, a i + exp w * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := by
        congr 1; ring
    _ ≤ H * δ * ∏ i ∈ s, c i + H * ((∏ i ∈ s, c i) * ∑ i ∈ s, d i) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
        · exact mul_le_mul hE hA (norm_nonneg _) ((norm_nonneg _).trans hE)
        · exact mul_le_mul ((norm_exp w).trans_le hw)
            (norm_prod_sub_prod_le_prod_mul_sum s ha hb hab) (norm_nonneg _) hH.le
    _ = _ := by ring
