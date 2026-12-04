import CoreLean.RetainedFluctuationPropagatorConclusion
import CoreLean.RetainedLandauOperatorsStatement

/-! Dependence of the fluctuation conclusion on the Landau operators. -/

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
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4900000 in
-- Read the four inverse and analytic witnesses at the same configuration.
/-- The complete fixed-pair fluctuation conclusion from the Landau
operator conclusion, the scalar and layer average data, and the decay estimate. -/
theorem retainedFluctuation_claims_at_pair_of_landau {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (X J : Forms) {γ δ B B₁ δ₁ : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hLandau : RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix) :
    let D := S.ef ⁻¹' ΩD
    let V (p : Forms × Forms) := AverageHolo.moveC U (truncD S D p.1)
    let p₀ := (X, J)
    let V₀ := V p₀
    let C := retainedFluctuationCovariance hG ΩD V₀ J
    (∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ),
      0 ≤ M → (∀ j z, ‖f j z‖ ≤ M) → (∀ j z, z ∉ block[p] → f j z = 0) →
      ‖C f i x‖ ≤ (B₁ * Real.exp (-δ₁ * dB S y p)) * (spacing[y]^2 * M) ∧
      ‖vectorSignedDiff b (aC S) V₀ κ (C f) i x‖ ≤
        (B₁ * Real.exp (-δ₁ * dB S y p)) * (spacing[y] * M)) →
    (∀ A : Forms, AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) p₀) →
    (∀ f : Scalars, AnalyticAt ℂ (fun p => RsD S hG (fun _ => True) logM (V p) 1 D f) p₀) →
    (∀ i x, V₀ i x ∈ G.complexified) → WideDom S D →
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
    RetainedFluctuationClaims hG ΩD U X J B₁ δ₁ := by
  intro D V p₀ V₀ C hBounds hQ hR hV hWide hW hn hRM hGood hMargin hReal
  obtain ⟨hUnits, hπ, hFine, hLπ, hL₁, hAnalFine, hAnalLayer, _⟩ := hLandau.1
  have hLinks (i : Fin 4) (x : Fine) : AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀ := by
    have hFst : AnalyticAt ℂ (Prod.fst : Forms × Forms → Forms) p₀ := analyticAt_fst
    have h := (BlockFormDirichlet.LayerBump.truncated_moveC_analyticAt S D U X i x).comp hFst
    exact h
  obtain ⟨hP, hC⟩ := retainedFluctuation_analyticAt hG ΩD (V := V) (J := Prod.snd)
    hLinks hQ hR (fun A => (hAnalFine A).2.1) (fun ν => (hAnalLayer ν).2)
  refine retainedFluctuation_claims_at_pair hG ΩD U X J B₁ δ₁ hP hC hBounds hV hWide hW
    hUnits hn hRM hGood hπ hFine hL₁ fun hJ hVr => ?_
  obtain ⟨hWreal, hQreal, hDiff, hC₂⟩ := hReal hVr
  have hJ₀ := hLandau.2.2.2.2 hJ
  have hRealCurrent := hJ₀.2.2.2.2 hVr
  have hPositive (A : Forms) (hA : A ∈ retainedRealForms hG ΩD) (hA0 : A ≠ 0) :
      0 < (pairForm1 (aC S) (dirichletG1 hG ΩD V₀ J A) A).re := by
    apply hRealCurrent.2.1 (dirichletG1 hG ΩD V₀ J) _ A hA.1 hA.2 hA0
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact retainedFluctuation_real_covariance_at_current hG ΩD V₀ J hJ hVr hV hWide hW hWreal
    hUnits hn hRM hGood hMargin hQreal hDiff hC₂ hPositive hπ hLπ hFine hL₁

end

end CoreLean.WalkLocal
