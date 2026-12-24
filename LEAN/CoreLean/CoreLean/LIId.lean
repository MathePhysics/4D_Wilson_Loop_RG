module

public import CoreLean.LIIc

@[expose] public section

/-! # `lem:layer-pair`(ii), LIId: the uniqueness of the Landau correction

Under the hypotheses of `gaugeCorrectionAssembly_with_residual`, two real supported corrections `λ, λ'` in the ball of
radius `r` which solve the Landau equation and the admissibility equation coincide: both are fixed points of the
correction map (`correctionFixedPoint_of_solves`), which is a ½-contraction on the ball (`correction_contraction`),
so `correction_fixed_point_unique` applies.
* `correction_solution_unique`. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete SFBounds SmallFieldBlocks WalkBridge WalkLocal CompressedInverse ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Coarse[" S "]" => BPt S → Mat
local notation "logUnit" => fun W : Matˣ => LogM (W : Mat)

/-- **The uniqueness of the Landau correction** (see the module documentation). -/
theorem correction_solution_unique (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A₁ : Forms[S])
    (u₁ : Fine[S] → GLN) (Y₂ : Scalars[S] → Coarse[S])
    {β r C B_R C_H : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : SequenceSymmetry.UnitG' S hG
      (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hKD : UnitMD S hG (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hLieA : ∀ μ x, A₁ μ x ∈ G.lie)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A₁ μ x‖ ≤ (S.L : ℝ) * β)
    (hD : ∀ μ ν x, vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ (S.L : ℝ) ^ 2 * β)
    (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14) (hrs : 2 * r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hRad : 4 * (S.L : ℝ) ^ 4 * B_R * β ≤ r / 2)
    (hSmall : 16 * (B_R * (32 * 2 ^ 12 * (S.L : ℝ) ^ 2) + (1 + B_R) * C_H * C) *
      ((S.L : ℝ) ^ 4 * β + 2 * r) ≤ 1)
    (hOps : GaugeStepOperatorProperties S hG ΩD U₀ B_R C_H)
    (hY : CorrectionConstraintRemainder S hG ΩD U₀ u₁ r ((S.L : ℝ) * β) C Y₂)
    (lam lam' : Scalars[S]) (hv : CorrectionRealSupported S hG ΩD lam)
    (hw : CorrectionRealSupported S hG ΩD lam') (hvb : GaugeCorrectionBound S U₀ lam r)
    (hwb : GaugeCorrectionBound S U₀ lam' r)
    (hEq : Qpseq S (fun _ => True) logUnit U₀ lam + Y₂ lam = 0)
    (hEq' : Qpseq S (fun _ => True) logUnit U₀ lam' + Y₂ lam' = 0)
    (hL : InLandauGauge S hG ΩD U₀ (correctedField S U₀ A₁ lam))
    (hL' : InLandauGauge S hG ΩD U₀ (correctedField S U₀ A₁ lam')) : lam = lam' :=
  correction_fixed_point_unique S hG ΩD U₀ (correctionFixedPointMap S hG ΩD U₀ A₁ Y₂)
    (correction_contraction S hG ΩD U₀ A₁ u₁ Y₂ hβ hr hC hBR hCH hRM hU hW hK0 hKD hLieA hA hD hβs hrs hRad hSmall hOps hY) lam lam' hv hw hvb hwb
    (correctionFixedPoint_of_solves S hG ΩD U₀ A₁ Y₂ hK0 hOps lam hv.1 (hY.supported_real lam hv hvb).1 hEq hL)
    (correctionFixedPoint_of_solves S hG ΩD U₀ A₁ Y₂ hK0 hOps lam' hw.1 (hY.supported_real lam' hw hwb).1 hEq' hL')

end

end CoreLean.RetainedGauge
