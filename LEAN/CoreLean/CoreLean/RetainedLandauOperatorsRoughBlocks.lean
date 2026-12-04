import CoreLean.RetainedLandauOperatorsRoughTensorInput
import CoreLean.RetainedLandauOperatorsRoughWeighted

/-! Smooth correction at an enlarged-block divergence source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SFBounds BlockFormDirichlet
  SmallFieldBlocks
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
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

private def roughCorrectionConstants (L N : ℕ) (ρ B₀ Bβ B'₀ c C C₂ α γ : ℝ) : ℝ × ℝ :=
    let B := (L : ℝ) ^ (4 : ℝ) * B₀ * c
    let B' := (L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c
    let Z := 2 ^ 15 * (L : ℝ)^2
    let H := (L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Z)) * c
    let Nₐ := (1 + B + 8 * B^2) * (768 * H) + B' * (1 + 12 * (L : ℝ) * α) * H
    let Bcut := (1 + C * Z) * (L : ℝ)^2 + 1 * C^2 * (L : ℝ)^3
    let Kψ := (1 + 12 * (L : ℝ) * α) *
      (Real.exp (ρ * (8 * L + 2)) * Bcut * (B + 2 * B^2) + H) * 24
    let Kgrad := (L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c
    let Kψ₂ := (1 + 12 * (L : ℝ) * α) *
      (Real.exp (ρ * (8 * L + 2)) * Bcut * B^2 + H)
    let Dπ := (6 * B + Kgrad * Kψ) * γ * Nₐ
    let D₂ := (B + Kgrad * Kψ₂) * (Real.sqrt N * (C₂ * (2 * Nₐ)))
    (Dπ, D₂)

/-- The coefficient shared by the two smooth remainders for a tensor
divergence source supported in an enlarged block. -/
def retainedLandauRoughSourceConstant (L N : ℕ) (ρ B₀ Bβ B'₀ c C C₂ α γ : ℝ) : ℝ :=
  let Q := roughCorrectionConstants L N ρ B₀ Bβ B'₀ c C C₂ α γ
  (2 * (Q.1 + Q.2)) * ((L : ℝ)^2 * Real.exp (ρ * (4 * L + 2))) * Real.sqrt N

theorem retainedLandauRoughSourceConstant_nonneg (L N : ℕ) {ρ B₀ Bβ B'₀ c C C₂ α γ : ℝ}
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    0 ≤ retainedLandauRoughSourceConstant L N ρ B₀ Bβ B'₀ c C C₂ α γ := by
  dsimp only [retainedLandauRoughSourceConstant, roughCorrectionConstants]
  positivity

theorem retainedLandauRoughSourceConstant_mono (L N : ℕ) {ρ B₀ Bβ B'₀ c C C₂ α γ a g : ℝ}
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hαa : α ≤ a) (hγg : γ ≤ g) :
    retainedLandauRoughSourceConstant L N ρ B₀ Bβ B'₀ c C C₂ α γ ≤
      retainedLandauRoughSourceConstant L N ρ B₀ Bβ B'₀ c C C₂ a g := by
  have ha := hα.trans hαa
  have hg := hγ.trans hγg
  dsimp only [retainedLandauRoughSourceConstant, roughCorrectionConstants]
  gcongr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
-- Projection on the source tensor can be moved through all three Green inverses.
/-- Both smooth correction differences satisfy the weighted field bound
on an arbitrary bounded divergence source on an enlarged block. -/
theorem retained_landau_rough_differences_on_enlarged_block {G : GaugeGroup N} (hG : G.LieInput)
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
    (k : Tensor) (hM : 0 ≤ M) (hk : ∀ ν i x, ‖k ν i x‖ ≤ M)
    (hSupp : ∀ ν i z, aB S base ≤ (Blocks.dinf z base.1 : ℝ) → k ν i z = 0)
    (b : Bool) (hρPair : ρ ≤ rPair)
    (hPair : RetainedLandauWeightedPairData hG ΩD V J rPair θ Bfine Clayer BH CQ)
    (hC₂ : 0 ≤ C₂)
    (hQuad : ∀ (W : Forms) (K : ℝ), 0 ≤ K →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖W i x‖ ≤ K) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤ C₂ * K) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let f := physicalVectorDivergence b (aC S) V k
    let D := retainedLandauRoughSourceConstant S.L N ρ B₀ Bβ B'₀ c C C₂ α γ * spacing[base]^2 * M
    dirichletWeightedFieldNorm V ρ base (dirichletGpi S hG d f - F f) ≤ D ∧
      dirichletWeightedFieldNorm V ρ base (dirichletG1 hG ΩD V J f - F f) ≤ D := by
  intro F d f D
  let k' := fun ν => piF1 hG Set.univ (k ν)
  let f' := physicalVectorDivergence b (aC S) V k'
  let W := (S.L : ℝ)^2 * Real.exp (ρ * (4 * S.L + 2)) * spacing[base]^2 * (Real.sqrt N * M)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hRM' : (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hL, hRM]
  obtain ⟨hkLie, hkSize, hkSupp⟩ := retained_landau_project_tensor_bounds hG base k hk hSupp
  have hkw := retained_landau_rough_tensor_source_weight base k' hρ (mul_nonneg (Real.sqrt_nonneg _) hM)
    hRM' hkSize hkSupp
  have h := retained_landau_rough_differences_on_weighted_source hG hProp hUnit hr hρ hρr hScale hSum
    hRM hTrans hC hB₀ hBβ hB'₀ hε hεβ hε' hWide hU X hα hαs hReg hMove hV base J hγ hJ hJw
    k' hW hkLie hkw b hρPair hPair hC₂ hQuad
  have hBase : F f' = F f :=
    retained_landau_cinv_divergence_compress hG _ V hV (DeltaAD S hG (fun _ => True) logM V 1
      (S.ef ⁻¹' ΩD) (aC_ne S)) b k
  have hFirst : dirichletGpi S hG d f' = dirichletGpi S hG d f :=
    retained_landau_cinv_divergence_compress hG _ V hV (DeltaAD S hG d.inN d.log V 1 d.ΩD
      (aC_ne S) - dirichletDeltaPi S hG d) b k
  have hFull : dirichletG1 hG ΩD V J f' = dirichletG1 hG ΩD V J f :=
    retained_landau_cinv_divergence_compress hG _ V hV (dirichletG1Operator hG ΩD V J) b k
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hC' : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  obtain ⟨hπ, h₁⟩ := h
  rw [hFirst, hBase] at hπ
  rw [hFull, hBase] at h₁
  let Q := roughCorrectionConstants S.L N ρ B₀ Bβ B'₀ c C C₂ α γ
  have hQ : 0 ≤ Q.2 := by dsimp only [Q, roughCorrectionConstants]; positivity
  have hD : 2 * (Q.1 + Q.2) * W = D := by
    dsimp only [Q, D, retainedLandauRoughSourceConstant, W]
    ring
  refine ⟨hπ.trans ?_, h₁.trans_eq ?_⟩
  · calc
      _ = 2 * Q.1 * W := by dsimp only [Q, roughCorrectionConstants]; ring
      _ ≤ 2 * (Q.1 + Q.2) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ) (by norm_num)) hW
      _ = D := hD
  · exact (show _ = 2 * (Q.1 + Q.2) * W by dsimp only [Q, roughCorrectionConstants]; ring).trans hD

end

end CoreLean.WalkLocal
