module

public import CoreLean.WalkVectorDirichletSizeThreshold
public import CoreLean.WalkBlockInvSum

@[expose] public section

/-! Common size bounds for the summation rates in the mixed remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom BlockCalc

/-- Once the separation times the block size exceeds a common
threshold, the same summation constant controls every rate above r
and the spacing loss is at most d / 2^20. -/
theorem exists_vector_mixed_summation_threshold (L : ℕ) (hL : 3 ≤ L)
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∃ R c : ℝ, 0 < R ∧ 0 ≤ c ∧ ∀ S : SeqDom, S.L = L →
      R ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
        Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ d / 2 ^ 20) ∧
      ∀ ρ : ℝ, r ≤ ρ → ∀ y : Bp S,
        ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) ≤ c := by
  obtain ⟨_, _, R₀, hR₀, _, hSpacing⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hd
  let R₁ := max 1 ((16 * Real.log L + 4) / r)
  let R := max R₀ R₁
  let c := 2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * r) * r⁻¹ ^ 4
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨R, c, hR₀.trans_le (le_max_left _ _), hc, ?_⟩
  intro S hSL hRM
  have hCont : S.toContSeq.L = S.L := rfl
  have hR₁ : S.toContSeq.r1 1 r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Summation.ContSeq.r1, hCont, hSL, one_mul]
    exact (le_max_right R₀ R₁).trans (by simpa only [hSL] using hRM)
  refine ⟨hSpacing S hSL ((le_max_left R₀ R₁).trans hRM), ?_⟩
  intro ρ hρ y
  refine (sum_exp_rate_le (dB S y) (dB_nonneg S y) hρ).trans ?_
  simpa only [Summation.ContSeq.c1, hCont, hSL, one_mul, c] using sum_dB_le S hr hR₁ y

end WalkLocal
end CoreLean
