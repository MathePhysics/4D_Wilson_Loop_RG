module

public import CoreLean.TacticBase
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! # `prop:localised-action`(iii): the sums over the scales

BALABAN_CORE.tex, proof of `prop:localised-action`(iii): "the double sum is at most the product of
`Σ_{m ⩾ −1}L^{4m}ω_M^{max{0, m − 1}} ⩽ 4L⁸`, since `L⁴ω_M ⩽ ½` by Definition `def:block-size`", and, for the constituents
of the third kind, "the last sum is at most `5L^{12}`".

* `scale_sum_le`: for `1 ⩽ L`, `0 ⩽ ω`, `L⁴ω ⩽ ½` and every `r`, `K`, `Σ_{m < K} L^{4m}ω^{m ∸ r} ⩽ (r + 2)L^{4r}`: the
  `r + 1` terms with `m ⩽ r` are at most `L^{4r}` each, and the terms with `m > r` are `L^{4r}(L⁴ω)^{m−r} ⩽ L^{4r}2^{r−m}`,
  of the sum at most `L^{4r}`. With `r = 2` (and the factor `L^{−4}` of the shift `m ↦ m + 1`) this is the first
  bound, `L^{−4}·4L⁸ ⩽ 4L⁸`; with `r = 3` (`m = n − l + 1`) the second, `5L^{12}`. -/

noncomputable section

namespace CoreLean
namespace RetainedUnit

/-- The geometric tail with its remainder: `Σ_{m < K, r < m} 2^{−(m−r)} + 2^{−(K−r−1)} ⩽ 1`. -/
theorem half_tail_rem (r K : ℕ) :
    ∑ m ∈ (Finset.range K).filter (fun m => r < m), ((1 : ℝ) / 2) ^ (m - r) + ((1 : ℝ) / 2) ^ (K - r - 1) ≤ 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp)]
      -- `2^{−(K−r)} + 2^{−(K−r)} = 2^{−(K−r−1)}`
      have e1 : K + 1 - r - 1 = K - r := by omega
      rw [e1]
      have hdbl : ((1 : ℝ) / 2) ^ (K - r) + ((1 : ℝ) / 2) ^ (K - r) = ((1 : ℝ) / 2) ^ (K - r - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, K - r = t + 1 := ⟨K - r - 1, by omega⟩
        have ht' : K - r - 1 = t := by omega
        rw [ht', ht, pow_succ]; ring
      linarith only [ih, hdbl]
    · have e : K + 1 - r - 1 = K - r - 1 := by omega
      rw [e]
      exact ih

/-- The geometric tail: `Σ_{m < K, r < m} 2^{−(m−r)} ⩽ 1`. -/
theorem half_tail_le (r K : ℕ) :
    ∑ m ∈ (Finset.range K).filter (fun m => r < m), ((1 : ℝ) / 2) ^ (m - r) ≤ 1 := by
  have h := half_tail_rem r K
  have hp : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (K - r - 1) := by positivity
  linarith only [h, hp]

/-- **The sums over the scales** (see the module documentation). -/
theorem scale_sum_le {L ω : ℝ} (hL : 1 ≤ L) (hω : 0 ≤ ω) (hLω : L ^ 4 * ω ≤ 1 / 2) (r K : ℕ) :
    ∑ m ∈ Finset.range K, L ^ (4 * m) * ω ^ (m - r) ≤ (r + 2) * L ^ (4 * r) := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hLr : 0 ≤ L ^ (4 * r) := pow_nonneg hL0 _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun m => r < m)]
  -- the terms with `m ⩽ r`
  have hlow : ∑ m ∈ (Finset.range K).filter (fun m => ¬ r < m), L ^ (4 * m) * ω ^ (m - r) ≤
      (r + 1) * L ^ (4 * r) := by
    have hterm : ∀ m ∈ (Finset.range K).filter (fun m => ¬ r < m), L ^ (4 * m) * ω ^ (m - r) ≤ L ^ (4 * r) := by
      intro m hm
      have hmr : m ≤ r := by simp only [Finset.mem_filter] at hm; omega
      rw [Nat.sub_eq_zero_of_le hmr, pow_zero, mul_one]
      exact pow_le_pow_right₀ hL (by omega)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hLr
    have hsub : (Finset.range K).filter (fun m => ¬ r < m) ⊆ Finset.range (r + 1) := by
      intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact_mod_cast this
  -- the terms with `m > r`: `L^{4m}ω^{m−r} = L^{4r}(L⁴ω)^{m−r} ⩽ L^{4r}2^{−(m−r)}`
  have hhigh : ∑ m ∈ (Finset.range K).filter (fun m => r < m), L ^ (4 * m) * ω ^ (m - r) ≤ L ^ (4 * r) := by
    have hterm : ∀ m ∈ (Finset.range K).filter (fun m => r < m), L ^ (4 * m) * ω ^ (m - r) ≤
        L ^ (4 * r) * ((1 : ℝ) / 2) ^ (m - r) := by
      intro m hm
      have hmr : r < m := by simp only [Finset.mem_filter] at hm; exact hm.2
      have e : L ^ (4 * m) * ω ^ (m - r) = L ^ (4 * r) * (L ^ 4 * ω) ^ (m - r) := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        omega
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hL0 4) hω) hLω _) hLr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    calc L ^ (4 * r) * ∑ m ∈ (Finset.range K).filter (fun m => r < m), ((1 : ℝ) / 2) ^ (m - r)
        ≤ L ^ (4 * r) * 1 := mul_le_mul_of_nonneg_left (half_tail_le r K) hLr
      _ = L ^ (4 * r) := mul_one _
  calc _ ≤ L ^ (4 * r) + (r + 1) * L ^ (4 * r) := add_le_add hhigh hlow
    _ = (r + 2) * L ^ (4 * r) := by ring

end RetainedUnit
end CoreLean
