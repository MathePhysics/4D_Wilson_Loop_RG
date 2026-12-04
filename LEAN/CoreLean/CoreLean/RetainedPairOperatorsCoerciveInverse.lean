import CoreLean.RetainedPairOperatorsBlockInverse
import CoreLean.RetainedPairOperatorsSchwarz

/-! Inversion at the real reference and the common perturbation threshold. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

set_option maxRecDepth 4500 in
private theorem retainedPairKernel_sub (hG : G.LieInput) {ΩD : Set Torus} (V : Cfg)
    (F H : Module.End ℂ Forms) :
    retainedLayerGreenKernel hG (ΩD := ΩD) V (F - H) =
      retainedLayerGreenKernel hG V F - retainedLayerGreenKernel hG V H := by
  funext c p
  apply ContinuousLinearMap.ext
  intro z
  simp only [Pi.sub_apply, sub_apply, retainedLayerGreenKernel,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, map_sub, smul_sub]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
/-- The scaled form of each corrected inverse uses the same reference, row
sum, and decay rate. The perturbation includes the field and current changes. -/
theorem retained_pair_block_inverse_of_perturbation (hG : G.LieInput) {ΩD : Set Torus}
    (U V : Cfg) (F₀ F H : Module.End ℂ Forms) {δ₀ κ γb CT α₁ CQ Γ θ Bb : ℝ}
    (hδ₀ : 0 < δ₀) (hκ : 1 ≤ κ) (hγb : 0 < γb) (hγb₁ : γb ≤ 1)
    (hθ : 0 < θ) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hSep : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM)
    (hAvg : RetainedAverageWeighted S hG V δ₀ CQ)
    (hRef : RetainedPairReferenceBlock hG ΩD U V F₀ F δ₀ κ γb CT α₁)
    (hChange : RetainedAverageGreenBound S δ₀ (H - F) Γ)
    (hSmall : CT * α₁ + retainedPairSchurConstant S N δ₀ CQ * Γ ≤ γb / 4)
    (hBb : (4 * S.toContSeq.c1 (1 / 2) θ) * ((2 / γb) * Real.sqrt N) ≤ Bb) :
    let δ := min (δ₀ / 8) 1
    θ ≤ min (δ₀ / 16) (min (δ / 2) (γb * δ / (24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2)))) →
    RetainedPairBlockInverse hG ΩD V H θ Bb := by
  intro δ hθk
  let R := Layer[ΩD]
  let K₀ := retainedLayerGreenKernel hG U F₀ (ΩD := ΩD)
  let KF := retainedLayerGreenKernel hG V F (ΩD := ΩD)
  let KH := retainedLayerGreenKernel hG V H (ΩD := ΩD)
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδrate : δ ≤ δ₀ / 8 := min_le_left _ _
  have hθhalf : θ ≤ δ / 2 := (hθk.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hSumδ : S.toContSeq.r1 (1 / 2) (δ / 2) ≤ RM :=
    (retained_pair_r1_le_of_le (by positivity) (by linarith)).trans hSep
  have hSumSchur : S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ RM :=
    (retained_pair_r1_le_of_le (by positivity) (by linarith)).trans hSep
  have hScale : (4 * (S.L : ℝ)) ≤ RM := by exact_mod_cast hRM
  have hDecay (c p : R) : ‖K₀ c p‖ ≤
      κ * Real.exp (-(δ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))) :=
    (hRef.decay c p).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδrate (dB_nonneg S _ _))))
      (zero_le_one.trans hκ))
  have hCorrection (y : Bp S) (r : ℝ) (hr : 0 ≤ r) (hrδ : r ≤ δ₀ / 16) :
      OpBound (V := lieCE hG) (conjKer r (fun c : R => dB S (layerInitialCenter c.val) y) (KH - K₀))
        (γb / 4) := by
    let w (c : R) := dB S (layerInitialCenter c.val) y
    have hA := hAvg.conjugated_norm (H - F) Γ hChange hSumSchur ΩD r hr hrδ y
    rw [retainedPairKernel_sub] at hA
    have hC := hRef.perturbation y r hr hrδ
    have heq : KH - K₀ = (KF - K₀) + (KH - KF) := by abel
    intro μ
    change ‖kerApply (conjKer r w (KH - K₀)) μ‖ ≤ _
    rw [heq, conjKer_add, kerApply_add]
    exact (norm_add_le _ _).trans ((add_le_add (hC μ) (hA μ)).trans
      (by simpa only [add_mul, retainedPairSchurConstant] using mul_le_mul_of_nonneg_right hSmall (norm_nonneg μ)))
  have hInv := (retained_kernel_inverse hG S).2 hScale ΩD δ κ γb (δ₀ / 16)
    hδ hδ₁ hκ hγb hγb₁ (by positivity) hSumδ K₀ (KH - K₀) hDecay hRef.real
    hRef.symmetric hRef.coercive hCorrection
  have heq : K₀ + (KH - K₀) = KH := by abel
  dsimp only at hInv
  rw [heq] at hInv
  refine retained_pair_block_inverse_of_scaled hG V H hθ (by positivity) (by omega)
    hSep hBb hInv.1 ?_
  intro c p Z
  let d := dB S (layerInitialCenter c.val) (layerInitialCenter p.val)
  have hEntry := (hInv.2 c p).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hθk (dB_nonneg S _ _)))) (by positivity))
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hEntry (norm_nonneg Z))

end

end CoreLean.WalkLocal
