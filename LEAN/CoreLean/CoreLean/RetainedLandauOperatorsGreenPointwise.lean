import CoreLean.RetainedLandauOperatorsWeightedPair

/-! The pointwise plain-source Green estimates of the Landau theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SmallFieldBlocks SFBounds PairConcrete VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "spacing[" p "]" => (a0 S * aB S p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
-- Changing from the source block's spacing to the output block costs three powers.
/-- Weighted Green control gives the physical pointwise value and signed
gradient bounds for a source on a single determining block. -/
theorem retained_landau_green_pointwise_of_weighted (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) {σ δ B : ℝ} (hB : 0 ≤ B)
    (hScale : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ σ - δ)
    (hF : ∀ (base : Bp S) (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S σ 3 base x * ‖A i x‖ ≤ M) →
      dirichletWeightedFieldNorm V σ base (F A) ≤ B * M) :
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b : Bool) (i κ : Fin 4)
      (f : Forms) (M : ℝ), 0 ≤ M → (∀ j z, ‖f j z‖ ≤ M) →
      SuppIn (↑block[p] : Set Fine) f →
      ‖F f i x‖ ≤ ((B * (S.L : ℝ)^3) * Real.exp (-(δ * dB S y p))) * (spacing[y]^2 * M) ∧
      ‖vectorSignedDiff b (aC S) V κ (F f) i x‖ ≤
        ((B * (S.L : ℝ)^3) * Real.exp (-(δ * dB S y p))) * (spacing[y] * M) := by
  intro y p x hx b i κ f M hM hf hSupp
  let a := spacing[y]
  let c := spacing[p]
  let d := dB S y p
  let w := Real.exp (σ * d)
  let A := c^3 * M
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have hc : 0 < c := mul_pos (a0_pos S) (aB_pos S p)
  have hw : 0 < w := Real.exp_pos _
  have hSrc (j : Fin 4) (z : Fine) : fineAveragingWeight S σ 3 p z * ‖f j z‖ ≤ A := by
    by_cases hz : z ∈ block[p]
    · rw [fineAveragingWeight_eq_of_mem_block hz, Real.rpow_ofNat, dB, S.dF_self, mul_zero,
        Real.exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (hf j z) (pow_nonneg hc.le 3)
    · rw [hSupp j z hz, norm_zero, mul_zero]
      exact mul_nonneg (pow_nonneg hc.le 3) hM
  obtain ⟨hv, hg⟩ := (dirichletWeightedFieldNorm_le_iff V σ p (F f)).mp
    (hF p f A (mul_nonneg (pow_nonneg hc.le 3) hM) hSrc)
  have hRatio : c ≤ a * S.L * Real.exp ((Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * d) := by
    refine (mul_le_mul_of_nonneg_left (aB_up S y p) (a0_pos S).le).trans_eq ?_
    dsimp only [a, d]
    ring
  have hExp : Real.exp ((3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) * d) ≤
      Real.exp ((σ - δ) * d) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hScale (dB_nonneg S y p))
  have hCube : c^3 ≤ a^3 * (S.L : ℝ)^3 * Real.exp ((σ - δ) * d) := by
    refine (pow_le_pow_left₀ hc.le hRatio 3).trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_of_eq (by congr 1; push_cast; ring)).trans hExp
  have hWeight : Real.exp ((σ - δ) * d) = w * Real.exp (-δ * d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hWeight] at hCube
  have hh : B * A ≤ B * (a^3 * (S.L : ℝ)^3 * (w * Real.exp (-δ * d))) * M := by
    dsimp only [A]
    calc
      _ = (B * c^3) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCube hB) hM
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos hw ha)
    refine (hv y i x hx).trans (hh.trans_eq ?_)
    dsimp only [a, w, d]
    rw [neg_mul]
    ring
  · apply le_of_mul_le_mul_left _ (mul_pos hw (pow_pos ha 2))
    refine (hg y b i κ x hx).trans (hh.trans_eq ?_)
    dsimp only [a, w, d]
    rw [neg_mul]
    ring

end

end CoreLean.WalkLocal
