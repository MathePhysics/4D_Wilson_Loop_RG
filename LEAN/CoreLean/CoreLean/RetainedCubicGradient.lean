import CoreLean.CubicNorms
import CoreLean.PairConcrete
import CoreLean.SeqDomFine

/-! The cubic-gradient bound at the retained fine and layer spacings. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The actual cubic action gradient is entire and obeys the retained order minus three bound. -/
theorem retained_cubic_gradient (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (U : Cfg[S]) (hU : ∀ μ x, U μ x ∈ G.complexified)
    {ε : ℝ} (hε : 0 ≤ ε) (hLε : (S.L : ℝ) ^ 2 * ε ≤ (48 * Real.sqrt N)⁻¹)
    (hP : ∀ j ≤ S.k, PlaqBound U (S.ef ⁻¹' S.Ω j) (ε * (a0 S / sp S.L S.k j) ^ 2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    (∀ A : lieForms hG, AnalyticAt ℂ (fun B : lieForms hG => N0 (aC S) hG U B.val) A) ∧
      ∀ A : lieForms hG, S.toDomSeq.normStar (aC S) U A.val ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L) →
        S.toDomSeq.wnorm (a0 S) (-3) (N0 (aC S) hG U A.val) ≤
          4 * (56 * Real.sqrt N * (S.L : ℝ) ^ 3 + 72 * (S.L : ℝ) ^ 3 +
            6 * (1024 * N) * (S.L : ℝ) ^ 4) * S.toDomSeq.normStar (aC S) U A.val ^ 2 := by
  refine ⟨analyticAt_N0 (aC S) hG (aC_ne S) hU, fun A hA => ?_⟩
  have hη : ‖aC S‖ = a0 S := Complex.norm_of_nonneg (a0_pos S).le
  have hspace (j : ℕ) : S.toDomSeq.spacing ‖aC S‖ j = sp S.L S.k j := by
    simp only [hη, Blocks.DomSeq.spacing, toDomSeq_L, sp, a0]
  have hRM' : 1 ≤ S.toDomSeq.RM := by
    rw [toDomSeq_RM]
    exact_mod_cast (show 1 ≤ S.R * S.L ^ S.mM by have := S.three_le_L; omega)
  have hb := S.toDomSeq.cubic_gradient (aC S) hG (aC_ne S) hRM' U hU hε
    (by simpa only [one_div, toDomSeq_L] using hLε) ?_ hTr A.val A.property
    (by simpa only [one_div, toDomSeq_L] using hA)
  · rw [hη, toDomSeq_L] at hb
    refine hb.trans ?_
    gcongr
    norm_num
  · intro j ν μ x hc
    by_cases hj : j ≤ S.k
    · rw [hspace, hη]
      apply plaqBound_all (by positivity) (hP j hj) ν μ x
      exact ⟨hc x (by simp), hc _ (by simp), hc _ (by simp), hc _ (by simp)⟩
    · have hx := hc x (by simp)
      change S.ef x ∈ S.Ω j at hx
      rw [S.Ω_top j (by omega)] at hx
      exact hx.elim

end

end CoreLean.RetainedVariational
