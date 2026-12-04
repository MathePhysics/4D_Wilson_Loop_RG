import CoreLean.RetainedLandauOperatorsRoughFirst
import CoreLean.RetainedLandauOperatorsRoughSecond
import CoreLean.RetainedLandauOperatorsRoughDifference

/-! Weighted corrected responses at bounded divergence sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
-- Share the rough gauge envelopes between the two corrections.
/-- The smooth difference of either corrected Green response and the uncorrected rough response. -/
theorem retained_landau_rough_differences_on_weighted_source {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M α γ C₂ rPair θ Bfine Clayer BH CQ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hεβ : ε ≤ β₀) (hε' : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hV : ∀ i x, V i x ∈ G.complexified) (base : Bp S)
    (J : Forms) (hγ : 0 ≤ γ) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (k : Tensor) (hM : 0 ≤ M) (hk : ∀ ν i x, k ν i x ∈ G.lieC)
    (hWeight : ∀ p : Bp S, ∀ ν i x, x ∈ block[p] → wt[ρ,p,base] * ‖k ν i x‖ ≤ spacing[p]^(-2 : ℝ) * M)
    (b : Bool) (hρPair : ρ ≤ rPair)
    (hPair : RetainedLandauWeightedPairData hG ΩD V J rPair θ Bfine Clayer BH CQ)
    (hC₂ : 0 ≤ C₂)
    (hQuad : ∀ (W : Forms) (K : ℝ), 0 ≤ K →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖W i x‖ ≤ K) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤ C₂ * K) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let A := F (physicalVectorDivergence b (aC S) V k)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let B' := (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Z)) * c
    let Nₐ := ((1 + B + 8 * B^2) * (768 * H) + B' * (1 + 12 * (S.L : ℝ) * α) * H) * M
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Kψ := (1 + 12 * (S.L : ℝ) * α) *
      (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B + 2 * B^2) + H) * 24
    let Kgrad := (S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c
    let Kψ₂ := (1 + 12 * (S.L : ℝ) * α) *
      (Real.exp (ρ * (8 * S.L + 2)) * Bcut * B^2 + H)
    let Mπ := (6 * B + Kgrad * Kψ) * γ * Nₐ
    let M₂ := (B + Kgrad * Kψ₂) * (Real.sqrt N * (C₂ * (2 * Nₐ)))
    let f := physicalVectorDivergence b (aC S) V k
    dirichletWeightedFieldNorm V ρ base (dirichletGpi S hG d f - A) ≤ 2 * Mπ ∧
      dirichletWeightedFieldNorm V ρ base (dirichletG1 hG ΩD V J f - A) ≤ 2 * (Mπ + M₂) := by
  intro F A d B B' Z H Nₐ Bcut Kψ Kgrad Kψ₂ Mπ M₂ f
  have hFirst := retained_landau_first_rough_correction hG hProp hUnit hr hρ hρr hScale hSum
    hRM hTrans hC hB₀ hBβ hB'₀ hε hεβ hε' hWide hU X hα hαs hReg hMove hV base J hγ hJ hJw
    k hM hk hWeight b
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hN : 0 ≤ Nₐ := by dsimp only [Nₐ, B, B', H]; positivity
  have hSecond : dirichletWeightedFieldNorm V ρ base (F (dirichletDelta2pi hG ΩD V J A)) ≤ M₂ := by
    have h := retained_landau_second_rough_correction hG hProp hUnit hr hρ hρr hScale hSum
      hRM hTrans hC hB₀ hBβ hB'₀ hε hεβ hε' hWide hU X hα hαs hReg hMove hV base J A
      hN hC₂ hFirst.1 hQuad hFirst.2.1
    exact h.trans_eq (by dsimp only [M₂, Kψ₂, Kgrad, Bcut]; ring)
  exact retained_landau_rough_differences_of_pair hG J hPair hρ hρPair base f hFirst.2.2.2.2 hSecond

end

end CoreLean.WalkLocal
