import CoreLean.RetainedLandauOperatorsCurrent
import CoreLean.RetainedLandauOperatorsWeightedPair

/-! Assembly of the four Landau clauses at a retained pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
-- Read the operator units and both series from the same weighted inverse witness.
/-- Assemble the manuscript's fixed-pair conclusion once the local and
Hölder estimates have been established at the common decay rate. -/
theorem retained_landau_operators_at_of_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (X J : Forms)
    (γ δ B : ℝ) (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ) {ρ θ Bfine Clayer BH CQ : ℝ} :
    let D := S.ef ⁻¹' ΩD
    let V (A : Forms) := AverageHolo.moveC U (truncD S D A)
    let d (A K : Forms) : Data S N := ⟨fun _ => True, logM, V A, K, 1, D⟩
    let Fπ := dirichletGpi S hG (d X J)
    let F₁ := dirichletG1 hG ΩD (V X) J
    let Hπ := dirichletHpi hG ΩD (V X) J
    let H₁ := dirichletH1 hG ΩD (V X) J
    RetainedLandauWeightedPairData hG ΩD (V X) J ρ θ Bfine Clayer BH CQ →
    (∀ A : Forms, piF1 hG D A = A → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM (V X) A c.val ∈ G.lieC) →
    (∀ A : Forms,
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletGpi S hG (d p.1 p.2) A) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletG1 hG ΩD (V p.1) p.2 A) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletDeltaPi S hG (d p.1 p.2) A) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletDelta2 hG ΩD (V p.1) p.2 A) (X, J)) →
    (∀ ν : LBond S → Mat,
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletHpi hG ΩD (V p.1) p.2 ν) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletH1 hG ΩD (V p.1) p.2 ν) (X, J)) →
    (∀ (y : Bp S) (i : Fin 4) (x : Fine), x ∈ block[y] → ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L → z ∈ block[p] → ‖A j z‖ ≤ M) →
      ‖dirichletDelta2 hG ΩD (V X) J A i x‖ ≤ B * γ * spacing[y]⁻¹ ^ 2 * M) →
    (∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
      RetainedLandauGreenBounds U (V X) Fπ δ β₀ ε B (Bβ β₀) (Bmix ε 0) (Bmix ε β₀) ∧
      RetainedLandauGreenBounds U (V X) F₁ δ β₀ ε B (Bβ β₀) (Bmix ε 0) (Bmix ε β₀)) →
    RetainedLandauLayerKernelBounds hG ΩD (V X) Fπ δ B →
    RetainedLandauLayerKernelBounds hG ΩD (V X) F₁ δ B →
    RetainedLandauMinimiserKernelBounds (G := G) ΩD U (V X) Hπ δ B Bβ →
    RetainedLandauMinimiserKernelBounds (G := G) ΩD U (V X) H₁ δ B Bβ →
    RetainedLandauCurrentClauses hG ΩD (V X) J → RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix := by
  intro D V d Fπ F₁ Hπ H₁ hPair hQ hAnalytic hLifts hLocal hGreen hLayerπ hLayer₁ hHπ hH₁ hCurrent
  refine ⟨⟨hPair.units, hPair.firstUnit, hPair.fullUnit, hPair.firstLayer.1, hPair.fullLayer.1,
      hAnalytic, hLifts, hPair.series⟩, hLocal,
    ⟨hGreen, hLayerπ, hLayer₁, hHπ, hH₁⟩, ?_, hCurrent⟩
  exact retained_landau_lifts_rightInverse hG ΩD (V X) J hQ hPair.firstLayer.1 hPair.fullLayer.1

end

end CoreLean.WalkLocal
