import CoreLean.RetainedFluctuationPropagatorFromLandau
import CoreLean.RetainedFluctuationPropagatorUniformConstant
import CoreLean.RetainedLandauOperatorsWeightedPair

/-! The fluctuation theorem from the common Landau pair data. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports CompressedInverse BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
-- Supply the fluctuation pointwise estimates from the two parts of the Landau witness.
/-- The fixed-pair fluctuation theorem using the actual common weighted
Landau data and the endpoint conclusions of the Landau theorem. -/
theorem retainedFluctuation_claims_of_weighted_landau_pair {G : GaugeGroup N}
    (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (X J : Forms)
    {r ρ θ β₀ ε B₀ Bβ B'₀ B'β c C α γ Bfine CQ Bh Krow B₁ Clayer δLandau BLandau : ℝ}
    {BLandauβ : ℝ → ℝ} {BLandauMix : ℝ → ℝ → ℝ}
    (hLandau : RetainedLandauOperatorsAt hG ΩD U X J γ δLandau BLandau BLandauβ BLandauMix)
    (hr : 0 ≤ r) (hθ : 0 < θ) (hθρ : θ / 2 ≤ ρ) (hρr : θ / 2 ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSep : 12 * Real.log S.L ≤ θ * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRMQ : 18 * (S.L : ℝ) ≤ RM)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hεβ : ε + ε ≤ β₀) (hε₁ : ε + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hγ : 0 ≤ γ) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ) (hBh : 0 ≤ Bh) (hKrow : 0 ≤ Krow) :
    let D := S.ef ⁻¹' ΩD
    let V (p : Forms × Forms) := AverageHolo.moveC U (truncD S D p.1)
    let p₀ := (X, J)
    let V₀ := V p₀
    let Bback := retainedFluctuationC5Coefficient S.L N (θ / 2) (Real.log S.L / RM)
      α C B₀ Bβ B'β c γ Bfine CQ
    retainedFluctuationBlockCoefficient S.L N (θ / 2) α C B₀ Bβ B'₀ c Bfine Bback Bh Krow ≤ B₁ →
    RetainedLandauWeightedPairData hG ΩD V₀ J ρ θ Bfine Clayer Bh CQ →
    PhysicalPropagatorBounds hG ΩD U V₀ r β₀ ε B₀ Bβ B'₀ B'β →
    (∀ p : Bp S, VectorBlockTransports S V₀ p C) →
    (∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V₀ A q‖ ≤ Krow * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) →
    (∀ A : Forms, AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) p₀) →
    (∀ f : Scalars, AnalyticAt ℂ (fun p => RsD S hG (fun _ => True) logM (V p) 1 D f) p₀) →
    (∀ i x, V₀ i x ∈ G.complexified) →
    (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V₀ y x ∈ G.complexified) →
    (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
    2 * S.L ≤ S.R * S.L ^ S.mM →
    (∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V₀ c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) →
    (∀ y ∈ S.Ω 1, ∀ x, dist x y ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
    (LatticeKappa.IsGField G V₀ →
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        (Wf S V₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM V₀ A c ∈ G.lie) ∧
      (∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V₀ c) 0) ∧
      (∀ A B : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
        ∀ c, C2 S (fun _ => True) logM V₀ A B c ∈ G.lie)) →
    RetainedFluctuationClaims hG ΩD U X J B₁ (θ / 4) := by
  intro D V p₀ V₀ Bback hB₁ hWeighted hPhys hTrans hRow hQ hR hV hW hn hRM₂ hGood hMargin hReal
  have hσ : 0 ≤ θ / 2 := by positivity
  have hPoint := retainedFluctuation_pointwise_at_weighted_pair hG hPhys hPhys.projection hWeighted.units
    hr hθ hρr hScale hSep hSum hRM hRMQ hTrans hC hB₀ hBβ hB'₀ hB'β hε hεβ hε₁
    hWide hU X hα hαs hReg (show V₀ = _ from rfl) J hγ hV hJ hJw hBfine hCQ hBh hKrow
    hWeighted.fullUnit hRow hB₁ (hWeighted.quadraticInput (θ / 2) hσ hθρ)
    (fun base ν M hM hν => (hWeighted.layerWeighted (θ / 2) hσ le_rfl base ν M hM hν).2)
    (hWeighted.relative (θ / 2) hσ hθρ)
    (fun base f M hM hf => (hWeighted.fineWeighted (θ / 2) hσ hθρ base f M hM hf).2)
  have h := retainedFluctuation_claims_at_pair_of_landau hG ΩD U X J hLandau
    hPoint hQ hR hV hWide hW hn hRM₂ hGood hMargin hReal
  exact h

end

end CoreLean.WalkLocal
