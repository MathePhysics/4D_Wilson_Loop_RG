module

public import CoreLean.RetainedFluctuationPropagatorAnalytic
public import CoreLean.RetainedFluctuationPropagatorCurrentGaussian
public import CoreLean.RetainedFluctuationPropagatorPointwise

@[expose] public section

/-! The three fluctuation conclusions at one retained wide pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports CompressedInverse BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a0 S * aB S p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

-- Use the prepared estimates and the Ward calculation at the same supported pair.
/-- The exact pointwise statement of the fluctuation theorem at an
admissible pair, assembled from its analytic, decay and real-space estimates. -/
theorem retainedFluctuation_claims_at_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (X J : Forms) (B₁ δ₁ : ℝ) :
    let D := S.ef ⁻¹' ΩD
    let V (p : Forms × Forms) := AverageHolo.moveC U (truncD S D p.1)
    let p₀ := (X, J)
    let V₀ := V p₀
    let d : Data S N := ⟨fun _ => True, logM, V₀, J, 1, D⟩
    let C := retainedFluctuationCovariance hG ΩD V₀ J
    (∀ A : Forms, AnalyticAt ℂ (fun p => retainedFluctuationProjection hG ΩD (V p) p.2 A) p₀) →
    (∀ A : Forms, AnalyticAt ℂ (fun p => retainedFluctuationCovariance hG ΩD (V p) p.2 A) p₀) →
    (∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ),
      0 ≤ M → (∀ j z, ‖f j z‖ ≤ M) → (∀ j z, z ∉ block[p] → f j z = 0) →
      ‖C f i x‖ ≤ (B₁ * Real.exp (-δ₁ * dB S y p)) * (spacing[y]^2 * M) ∧
      ‖vectorSignedDiff b (aC S) V₀ κ (C f) i x‖ ≤
        (B₁ * Real.exp (-δ₁ * dB S y p)) * (spacing[y] * M)) →
    (∀ i x, V₀ i x ∈ G.complexified) → WideDom S D →
    (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V₀ y x ∈ G.complexified) →
    RetainedPropagatorInvertible hG ΩD V₀ →
    (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
    2 * S.L ≤ S.R * S.L ^ S.mM →
    (∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V₀ c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) →
    IsUnit (ckern (piF1 hG D) (DeltaAD S hG d.inN d.log V₀ 1 D (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (ckern (piF1 hG D) (dirichletG1Operator hG ΩD V₀ J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V₀ (dirichletG1 hG ΩD V₀ J) (ΩD := ΩD))) →
    (J = current (aC S) hG V₀ → LatticeKappa.IsGField G V₀ →
      RetainedFluctuationRealGaussianClaims hG ΩD V₀ J) →
    RetainedFluctuationClaims hG ΩD U X J B₁ δ₁ := by
  intro D V p₀ V₀ d C hAP hAC hBounds hV hWide hW hUnits hn hRM hGood hπ hFine hLayer hReal
  unfold RetainedFluctuationClaims
  dsimp only [D, V, p₀, V₀, d, C] at *
  beta_reduce
  refine ⟨⟨hAP, hAC, hBounds⟩, ?_, ?_⟩
  · intro hJ
    exact retainedFluctuation_gauge_identities_at_current hG ΩD _ J hJ hV hWide hW
      hUnits hn hRM hGood hπ hFine hLayer
  · intro hJ hVr
    exact hReal hJ hVr

end

end CoreLean.WalkLocal
