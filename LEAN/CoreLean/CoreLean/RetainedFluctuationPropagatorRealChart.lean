module

public import CoreLean.RetainedFluctuationPropagator

@[expose] public section

/-! Real paths between a unitary base and a small unitary displacement. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  BakerCampbellHausdorff
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- If both endpoints of a sufficiently small displacement belong to the
gauge group, the truncated chart direction belongs to its real Lie algebra. -/
theorem retainedFluctuation_truncD_lie_of_gauge_move_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ a : ℝ, 0 < a ∧ ∀ (S : SeqDom) (D : Set (Site (SequenceAverages.N0 S))), WideDom S D →
      ∀ (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a →
        LatticeKappa.IsGField G U → LatticeKappa.IsGField G (AverageHolo.moveC U (truncD S D X)) →
        RegCovFieldOn S (nearD S D) U X α →
        ∀ i x, truncD S D X i x ∈ G.lie := by
  obtain ⟨r, hr, hr', hLog⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨r / 2, by positivity, ?_⟩
  intro S D hWide U X α hα hαr hU hV hReg i x
  let Y := truncD S D X i x
  let W := expU (Complex.I • Y)
  have hReg' := regCovField_truncD G hU hα hWide hReg
  have hΩ (z : Site (SequenceAverages.N0 S)) : S.ef z ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
  have hY : ‖Y‖ ≤ α := by
    simpa only [Y, pow_zero, one_mul] using hReg'.value 0 i x trivial (hΩ x) (hΩ _)
  have hI : ‖Complex.I • Y‖ ≤ α := by simpa [norm_smul] using hY
  have hW : W ∈ G.carrier := by
    have h := G.carrier.mul_mem (hV i x) (G.carrier.inv_mem (hU i x))
    change (W * U i x) * (U i x)⁻¹ ∈ G.carrier at h
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using h
  have hα₁ : α ≤ 1 := by linarith
  have hNear : ‖(W : Mat) - 1‖ ≤ 2 * α := by
    change ‖(expU (Complex.I • Y) : Mat) - 1‖ ≤ 2 * α
    rw [expU_val]
    exact (norm_exp_sub_one_le ℂ _).trans (exp_sub_one_le_two_mul (norm_nonneg _) hI hα₁)
  have hL := (hLog W hW (2 * α) hNear (by linarith)).1
  have hSmall : ‖Complex.I • Y‖ < Real.log 2 := by linarith [Real.log_two_gt_d9]
  change (1 / Complex.I) • LogM (expU (Complex.I • Y) : Mat) ∈ G.lie at hL
  rw [expU_val, LogM_exp hSmall, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul] at hL
  exact hL

/-- Fixed-sequence specialization of the uniform real chart criterion. -/
theorem retainedFluctuation_truncD_lie_of_gauge_move (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ a : ℝ, 0 < a ∧ ∀ (D : Set Fine), WideDom S D →
      ∀ (U : Config N (SequenceAverages.N0 S)) (X : Forms) (α : ℝ), 0 ≤ α → α ≤ a →
        LatticeKappa.IsGField G U → LatticeKappa.IsGField G (AverageHolo.moveC U (truncD S D X)) →
        RegCovFieldOn S (nearD S D) U X α →
        ∀ i x, truncD S D X i x ∈ G.lie := by
  obtain ⟨a, ha, h⟩ := retainedFluctuation_truncD_lie_of_gauge_move_uniform G hGc
  exact ⟨a, ha, h S⟩

/-- The same chart directions give a path through gauge fields. -/
theorem retainedFluctuation_real_chart_path (G : GaugeGroup N)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (X : Forms)
    (hU : LatticeKappa.IsGField G U) (hX : ∀ i x, truncD S D X i x ∈ G.lie) :
    ∀ t : unitInterval, LatticeKappa.IsGField G
      (AverageHolo.moveC U (truncD S D (((t : ℝ) : ℂ) • X))) := by
  intro t i x
  have hScale (i : Fin 4) (x : Fine) :
      truncD S D (((t : ℝ) : ℂ) • X) i x = ((t : ℝ) : ℂ) • truncD S D X i x := by
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx, truncD_of_mem hx]
      rfl
    · rw [truncD_of_not_mem hx, truncD_of_not_mem hx, smul_zero]
  change expU (Complex.I • truncD S D (((t : ℝ) : ℂ) • X) i x) * U i x ∈ G.carrier
  rw [hScale]
  exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hX i x) t)) (hU i x)

/-- The admissible move bound holds throughout the real chart path. -/
theorem retainedFluctuation_regCovFieldOn_chart_path
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α : ℝ}
    (hReg : RegCovFieldOn S (nearD S D) U X α) :
    ∀ t : unitInterval, RegCovFieldOn S (nearD S D) U (((t : ℝ) : ℂ) • X) α := by
  intro t
  have hT : ‖((t : ℝ) : ℂ)‖ = (t : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  constructor
  · intro j i x hx h₀ h₁
    simp only [Pi.smul_apply, norm_smul, hT]
    rw [mul_left_comm]
    have h := hReg.value j i x hx h₀ h₁
    have hα : 0 ≤ α := (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (norm_nonneg _)).trans h
    exact (mul_le_mul_of_nonneg_left h t.2.1).trans (mul_le_of_le_one_left hα t.2.2)
  · intro j i k x hx hx' h₀ h₁ h₂ h₃
    simp only [Pi.smul_apply, Ad_smul, ← smul_sub, norm_smul, hT]
    rw [mul_left_comm]
    have h := hReg.difference j i k x hx hx' h₀ h₁ h₂ h₃
    exact (mul_le_mul_of_nonneg_left h t.2.1).trans
      (mul_le_of_le_one_left ((mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans h) t.2.2)

end

end CoreLean.WalkLocal
