module

public import CoreLean.SequencesTorus

@[expose] public section

/-! Uniform geometric size and spacing thresholds for the walk estimates. -/

namespace CoreLean.WalkLocal

open Lattices

/-- Choose independent lower thresholds for the walk size and the
product that governs the comparison of block spacings. -/
theorem exists_vector_walk_size_thresholds (L : ℕ) (hL : 3 ≤ L)
    {d b c : ℝ} (hd : 0 < d) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ S : SeqDom, S.L = L → m₀ ≤ S.mM →
        12 * S.L ^ 2 ≤ S.L ^ S.mM ∧ 6 * S.L + 12 ≤ S.L ^ S.mM ∧
          (b / (S.L : ℝ) ^ S.mM) * S.L * c ≤ 1 / 2) ∧
      ∀ T : SeqDom, T.L = L → R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
        0 ≤ Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
          Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ d / 2 ^ 20 := by
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₁ : (1 : ℝ) < L := by linarith only [hLr]
  let B := max (12 * (L : ℝ) ^ 2) (2 * b * L * c + 1)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hL₁
  let R₀ := max 1 (2 ^ 20 * Real.log L / d)
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 3 m, le_max_left _ _, R₀, hR₀, ?_, ?_⟩
  · intro S hSL hmS
    have hm' := (le_max_right 3 m).trans hmS
    have hPow : B ≤ (L : ℝ) ^ S.mM := hm.le.trans (pow_le_pow_right₀ hL₁.le hm')
    have hA : 12 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ S.mM := (le_max_left _ _).trans hPow
    have hB : 2 * b * L * c + 1 ≤ (L : ℝ) ^ S.mM := (le_max_right _ _).trans hPow
    have hC : 6 * (L : ℝ) + 12 ≤ 12 * (L : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hLr (by positivity : 0 ≤ (L : ℝ))
      nlinarith only [hLr, h]
    rw [hSL]
    refine ⟨by exact_mod_cast hA, by exact_mod_cast hC.trans hA, ?_⟩
    have hp : 0 < (L : ℝ) ^ S.mM := pow_pos (by positivity) _
    calc
      _ = (b * L * c) / (L : ℝ) ^ S.mM := by ring
      _ ≤ _ := (div_le_iff₀ hp).2 (by nlinarith only [hB])
  · intro T hTL hRT
    rw [hTL]
    let R := ((T.R * L ^ T.mM : ℕ) : ℝ)
    have h : R₀ ≤ R := by simpa only [hTL] using hRT
    have hR : 0 < R := hR₀.trans_le h
    have hK : 2 ^ 20 * Real.log L ≤ d * R := by
      have h' := (le_max_right 1 (2 ^ 20 * Real.log L / d)).trans h
      exact ((div_le_iff₀ hd).1 h').trans_eq (mul_comm _ _)
    refine ⟨div_nonneg (Real.log_nonneg hL₁.le) hR.le, ?_⟩
    apply (div_le_iff₀ hR).2
    nlinarith only [hK]

end CoreLean.WalkLocal
