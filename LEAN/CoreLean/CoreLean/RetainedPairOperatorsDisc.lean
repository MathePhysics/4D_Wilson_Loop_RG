import CoreLean.RetainedPairOperatorsSchwarz
import CoreLean.RetainedPairOperatorsGreen
import CoreLean.RetainedPairDiscGreenWeight

/-! Green and scaled block bounds along the physical background disc. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet
  SequenceOperators SmallFieldBlocks PairConcrete SFBounds
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Green[" hG "," ΩD "," U "]" =>
  GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)

set_option maxHeartbeats 1200000 in
/-- Use the value and gradient parts of the same global Green bound. -/
theorem retained_pair_green_field_norm (hG : G.LieInput) {ΩD : Set Torus} {V : Cfg} {r B : ℝ}
    (h : RetainedGlobalGreenClaims hG ΩD V r B) :
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ f : Forms,
      landauFieldNorm V w (Green[hG,ΩD,V] f) ≤ B * landauValueNorm w (-3) f := by
  intro w hw f
  let M := landauValueNorm w (-3) f
  have hM : 0 ≤ M := by
    refine (mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
      (norm_nonneg _)).trans (landauValue_sample_le w (-3) f 0 0)
  have hInput : RetainedWeightedValueBound w (-3) f M :=
    (retained_pair_disc_weighted_value_iff w (-3) f M).2 (landauValue_sample_le w (-3) f)
  obtain ⟨hValue, hGrad⟩ := h.vector w hw (-3) (by norm_num) f M hM hInput
  have h₁ : (-3 : ℝ) + 2 = -1 := by norm_num
  have h₂ : (-3 : ℝ) + 1 = -2 := by norm_num
  rw [h₁] at hValue
  simp only [h₂] at hGrad
  refine max_le (landauValueNorm_le _ _ _ ((retained_pair_disc_weighted_value_iff w (-1) _ _).1 hValue)) ?_
  apply landauValueNorm_le
  intro i x
  have hi := (retained_pair_disc_weighted_value_iff w (-2) _ _).1 (hGrad i.1) i.2 x
  rw [vectorSignedDiff_apply] at hi
  exact hi

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2300000 in
/-- Apply the Schwarz bound at radius `cz / α`, including the constant
disc when the regularity size is zero. -/
theorem retained_pair_schwarz_of_relative (hG : G.LieInput) (ΩD : Set Torus) (V : ℂ → Cfg)
    {α cz δ₀ CQ Bg : ℝ} (hα : 0 ≤ α) (hcz : 0 < cz) (hSmall : α ≤ cz / 2)
    (hSep : S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hZero : α = 0 → V 1 = V 0)
    (hA : ∀ z : ℂ, ‖z‖ * α ≤ cz → RetainedAverageWeighted S hG (V z) δ₀ CQ)
    (hGz : ∀ z : ℂ, ‖z‖ * α ≤ cz → RetainedAverageGreenBound S δ₀ Green[hG,ΩD,V z] Bg)
    (hQ : ∀ z₀ : ℂ, ‖z₀‖ * α ≤ cz → ∀ A : Forms,
      AnalyticAt ℂ (fun z => Qseq S (fun _ => True) logM (V z) A) z₀)
    (hF : ∀ z₀ : ℂ, ‖z₀‖ * α ≤ cz → ∀ A : Forms,
      AnalyticAt ℂ (fun z => Green[hG,ΩD,V z] A) z₀) :
    ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ δ₀ / 16 →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r
        (fun c : retainedLayerBonds S ΩD => dB S (layerInitialCenter c.val) y)
        (retainedLayerGreenKernel hG (V 1) Green[hG,ΩD,V 1] -
          retainedLayerGreenKernel hG (V 0) Green[hG,ΩD,V 0]))
        ((2 * retainedPairSchurConstant S N δ₀ CQ * Bg / cz) * α) := by
  by_cases hα₀ : α = 0
  · intro y r hr hδ μ
    simp [hZero hα₀, hα₀, conjKer, kerApply]
    rfl
  · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα₀)
    let R := cz / α
    have hR : 1 < R := (lt_div_iff₀ hαp).mpr (by linarith only [hcz, hSmall])
    have hDisk (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖z‖ * α ≤ cz := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact (le_div_iff₀ hαp).mp hz.le
    intro y r hr hδ μ
    have hb := retained_pair_schwarz hG ΩD V (fun z => Green[hG,ΩD,V z]) hR hSep
      (fun z hz => hA z (hDisk z hz)) (fun z hz => hGz z (hDisk z hz))
      (fun z hz => hQ z (hDisk z hz)) (fun z hz => hF z (hDisk z hz)) y r hr hδ μ
    exact hb.trans_eq (by dsimp only [R]; rw [div_div_eq_mul_div]; ring)

end

end CoreLean.WalkLocal
