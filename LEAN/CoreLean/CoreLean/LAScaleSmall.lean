module

public import CoreLean.DT2

@[expose] public section

/-! # The smallness of a term of a box at its scale

A term which is treated by its box for a cube at the scale `m` has a scale `j` with `j + N_t ≤ m`, and
`L^{-N_t} ≤ 𝗆`. So `a_j/a_m ≤ 𝗆`, and `C·w ≤ 1` gives `C·(a_j/a_m)·w ≤ 𝗆`: the condition of `lem:cube-terms` on
`h·α_*` contains no condition of the radii of the pair by `𝗆`.

* `box_scale_small`. -/

namespace CoreLean
namespace RetainedSmallField

open SequenceAverages Lattices

theorem box_scale_small (S : SeqDom) {Nt j m : ℕ} (hjm : j + Nt ≤ m) {m₀ C w : ℝ} (hm₀ : 0 < m₀)
    (hNt : 1 ≤ (S.L : ℝ) ^ Nt * m₀) (h1 : C * w ≤ 1) :
    C * (sp S.L S.k j / sp S.L S.k m) * w ≤ m₀ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := lt_of_lt_of_le one_pos hL
  rw [sp_ratio _ _ _ _ S.Lpos]
  set r := (S.L : ℝ) ^ j / (S.L : ℝ) ^ m with hr
  have hr0 : 0 ≤ r := by positivity
  have hrN : r * (S.L : ℝ) ^ Nt ≤ 1 := by
    rw [hr, div_mul_eq_mul_div, div_le_one (pow_pos hL0 _), ← pow_add]
    exact pow_le_pow_right₀ hL hjm
  have e1 : r ≤ m₀ := by
    have h2 := mul_le_mul_of_nonneg_left hNt hr0
    have h3 := mul_le_mul_of_nonneg_right hrN hm₀.le
    linarith only [h2, h3]
  have h4 := mul_le_mul_of_nonneg_left h1 hr0
  linarith only [h4, e1]

end RetainedSmallField
end CoreLean
