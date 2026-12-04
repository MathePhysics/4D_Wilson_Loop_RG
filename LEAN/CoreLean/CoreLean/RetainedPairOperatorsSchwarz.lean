import CoreLean.RetainedPairOperatorsStatement
import CoreLean.PairDirichletLayerComparison
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! The Schwarz bound in the conjugated finite layer space. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
private theorem retainedPairLayerEntry_analytic (hG : G.LieInput) {ΩD : Set Torus}
    {U : ℂ → Cfg} {F : ℂ → Module.End ℂ Forms} {z₀ : ℂ}
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun z => Qseq S (fun _ => True) logM (U z) A) z₀)
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun z => F z A) z₀)
    (c p : Layer[ΩD]) (Z : lieCE hG) :
    AnalyticAt ℂ (fun z => retainedLayerGreenKernel hG (U z) (F z) c p Z) z₀ := by
  let P : Mat →L[ℂ] lieCE hG :=
    (lieCE hG).orthogonalProjectionOnto.comp flat.toLinearMap.toContinuousLinearMap
  have heq (z : ℂ) : retainedLayerGreenKernel hG (U z) (F z) c p Z =
      P (scaledLayerAverageGreenEntry S (U z) (F z) c.val p.val (flat.symm (Z : EN))) := by
    apply Subtype.ext
    apply flat.symm.injective
    rw [retainedLayerGreenKernel_matrix]
    rfl
  simpa only [heq, Function.comp_def] using (P.analyticAt _).comp
    (scaledLayerAverageGreenEntry_analyticAt hQ hF c.val p.val (flat.symm (Z : EN)))

set_option maxRecDepth 4500 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1400000 in
/-- The analytic entries give a differentiable response in the conjugated
layer norm. -/
theorem retained_pair_conjugated_layer_differentiable (hG : G.LieInput) {ΩD : Set Torus}
    {U : ℂ → Cfg} {F : ℂ → Module.End ℂ Forms} {z₀ : ℂ}
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun z => Qseq S (fun _ => True) logM (U z) A) z₀)
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun z => F z A) z₀)
    (r : ℝ) (w : Layer[ΩD] → ℝ) (μ : L2 Layer[ΩD] (lieCE hG)) :
    DifferentiableAt ℂ (fun z => kerApply (conjKer r w (retainedLayerGreenKernel hG (U z) (F z))) μ) z₀ := by
  let T (z : ℂ) : L2 Layer[ΩD] (lieCE hG) :=
    kerApply (conjKer r w (retainedLayerGreenKernel hG (U z) (F z))) μ
  refine (differentiableAt_piLp (𝕜 := ℂ) (E := fun _ : Layer[ΩD] => lieCE hG) 2 (f := T)).mpr ?_
  intro c
  have h : AnalyticAt ℂ (fun z => (T z).ofLp c) z₀ := by
    simp only [T, kerApply_apply, conjKer, smul_apply]
    exact Finset.analyticAt_fun_sum _ fun p _ =>
      (retainedPairLayerEntry_analytic hG hQ hF c p (μ.ofLp p)).fun_const_smul
  exact h.differentiableAt

/-- The Schur constant of the scaled layer Green operator on the disc. -/
def retainedPairSchurConstant (S : SeqDom) (N : ℕ) (δ₀ CQ : ℝ) : ℝ :=
  4 * Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ CQ * S.toContSeq.c1 (1 / 2) (δ₀ / 8)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Schwarz applied with the uniform Schur bound gives the change of the
conjugated layer form from the center to parameter one. -/
theorem retained_pair_schwarz (hG : G.LieInput) (ΩD : Set Torus)
    (U : ℂ → Cfg) (F : ℂ → Module.End ℂ Forms) {R δ₀ CQ Bg : ℝ} (hR : 1 < R)
    (hSep : S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hA : ∀ z ∈ Metric.ball (0 : ℂ) R, RetainedAverageWeighted S hG (U z) δ₀ CQ)
    (hGz : ∀ z ∈ Metric.ball (0 : ℂ) R, RetainedAverageGreenBound S δ₀ (F z) Bg)
    (hQ : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms,
      AnalyticAt ℂ (fun z => Qseq S (fun _ => True) logM (U z) A) z₀)
    (hF : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms, AnalyticAt ℂ (fun z => F z A) z₀) :
    ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ δ₀ / 16 →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r
        (fun c : Layer[ΩD] => dB S (layerInitialCenter c.val) y)
        (retainedLayerGreenKernel hG (U 1) (F 1) - retainedLayerGreenKernel hG (U 0) (F 0)))
        (2 * retainedPairSchurConstant S N δ₀ CQ * Bg / R) := by
  intro y r hr hδ μ
  let w (c : Layer[ΩD]) := dB S (layerInitialCenter c.val) y
  let T (z : ℂ) := retainedLayerGreenKernel hG (U z) (F z) (ΩD := ΩD)
  let f (z : ℂ) := kerApply (conjKer r w (T z)) μ
  have hHol : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    intro z hz
    exact (retained_pair_conjugated_layer_differentiable hG (hQ z hz) (hF z hz) r w μ).differentiableWithinAt
  have hBound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) :
      ‖f z‖ ≤ retainedPairSchurConstant S N δ₀ CQ * Bg * ‖μ‖ :=
    (hA z hz).conjugated_norm (F z) Bg (hGz z hz) hSep ΩD r hr hδ y μ
  change ‖kerApply (conjKer r w (T 1 - T 0)) μ‖ ≤ _
  have hSub : conjKer (V := lieCE hG) r w (T 1 - T 0) =
      conjKer (V := lieCE hG) r w (T 1) - conjKer (V := lieCE hG) r w (T 0) := by
    funext c p
    simp only [conjKer, Pi.sub_apply, smul_sub]
  rw [hSub, kerApply_sub]
  exact (PairOperators.schwarz_difference hR hHol hBound).trans_eq (by ring)

end

end CoreLean.WalkLocal
