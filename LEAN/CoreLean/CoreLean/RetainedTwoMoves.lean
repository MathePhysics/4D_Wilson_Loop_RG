module

public import CoreLean.RetainedComparisonSegment
public import CoreLean.RetainedAdmissiblePairComplete

@[expose] public section

/-! The relative fluctuation and gauge connecting two background moves. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RelativeAverage RetainedGauge RetainedAdmissiblePair PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The product logarithm on a positive fine bond in units of the fine spacing. -/
def retainedTwoMovesRelativeForm (S : SeqDom) (K₁ K₂ : Forms) : Forms :=
  fun i x => (aC S)⁻¹ • psi (aC S • K₂ i x) (- (aC S • K₁ i x))

/-- The pointwise connecting gauge for Lean's left gauge action. -/
def retainedTwoMovesGauge (w₁ w₂ : Fine → Matˣ) : Fine → Matˣ :=
  fun x => w₂ x * (w₁ x)⁻¹

private theorem twoMoves_relative_move (U : Cfg) (K₁ K₂ : Forms)
    (h₁ : ∀ i x, ‖aC S • K₁ i x‖ ≤ 1 / 256) (h₂ : ∀ i x, ‖aC S • K₂ i x‖ ≤ 1 / 256) :
    AverageHolo.moveC (AverageHolo.moveC U (aC S • K₁))
      (aC S • retainedTwoMovesRelativeForm S K₁ K₂) = AverageHolo.moveC U (aC S • K₂) := by
  have ha : aC S ≠ 0 := aC_ne S
  funext i x
  simp only [AverageHolo.moveC, Pi.smul_apply, retainedTwoMovesRelativeForm, smul_smul,
    mul_inv_cancel₀ ha, one_smul]
  have hArg : ‖aC S • K₂ i x‖ + ‖-(aC S • K₁ i x)‖ < Real.log 2 := by
    rw [norm_neg]
    linarith [h₁ i x, h₂ i x, log_two_gt_eighth]
  have hExp : expU (Complex.I • psi (aC S • K₂ i x) (-(aC S • K₁ i x))) =
      expU (Complex.I • (aC S • K₂ i x)) * (expU (Complex.I • (aC S • K₁ i x)))⁻¹ := by
    apply Units.ext
    rw [Units.val_mul, ← MeanTransports.expU_I_neg, expU_val, expU_val, expU_val]
    exact exp_I_psi hArg
  rw [hExp]
  simp only [smul_smul]
  group

/-- The moved fields are related by the product-logarithm form, transported
at the first bond endpoint, and the pointwise connecting gauge. -/
theorem retained_two_moves_relative (U : Cfg) (K₁ K₂ : Forms) (w₁ w₂ : Fine → Matˣ)
    (h₁ : ∀ i x, ‖aC S • K₁ i x‖ ≤ 1 / 256) (h₂ : ∀ i x, ‖aC S • K₂ i x‖ ≤ 1 / 256) :
    let H := retainedTwoMovesRelativeForm S K₁ K₂
    let A := gaugeForm S w₁ H
    let u := retainedTwoMovesGauge (S := S) w₁ w₂
    let c₁ := (AverageHolo.moveC U (aC S • K₁)).gauge w₁
    let c₂ := (AverageHolo.moveC U (aC S • K₂)).gauge w₂
    c₂ = (AverageHolo.moveC c₁ (aC S • A)).gauge u ∧
      ∀ i x, ‖H i x‖ ≤ 2 * ‖(K₂ - K₁) i x‖ := by
  intro H A u c₁ c₂
  have hCov : aC S • A = AdF w₁ (aC S • H) := by
    funext i x
    exact (Ad_smul (w₁ x) (aC S) (H i x)).symm
  refine ⟨?_, ?_⟩
  · dsimp only [c₁, c₂]
    rw [hCov, moveC_gauge, twoMoves_relative_move U K₁ K₂ h₁ h₂]
    funext i x
    simp only [Config.gauge, u, retainedTwoMovesGauge, mul_inv_rev]
    group
  · intro i x
    have ha : aC S ≠ 0 := aC_ne S
    have hNorma : 0 < ‖aC S‖ := norm_pos_iff.mpr ha
    have h := norm_psi_of_difference (aC S • K₁ i x) (aC S • K₂ i x) (h₁ i x) (h₂ i x)
    rw [← smul_sub, norm_smul] at h
    change ‖(aC S)⁻¹ • psi (aC S • K₂ i x) (-(aC S • K₁ i x))‖ ≤ 2 * ‖K₂ i x - K₁ i x‖
    rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ hNorma]
    simpa only [mul_assoc, mul_comm ‖aC S‖] using h

end

end CoreLean.RetainedVariational
