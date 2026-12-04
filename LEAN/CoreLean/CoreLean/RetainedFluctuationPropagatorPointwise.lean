import CoreLean.RetainedFluctuationPropagatorGaugeBound

/-! Weighted estimates for the complete fluctuation propagator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports CompressedInverse BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
-- Apply the three physical responses at one weight and convert back to blocks.
/-- The block estimate of the fluctuation propagator with the quarter
decay rate. The layer and scalar terms use the same fine response. -/
theorem retainedFluctuation_pointwise_of_cutoff_estimates {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r θ β₀ ε B₀ Bβ B'₀ B'β c C α Bfine Bback Bh Krow B₁ : ℝ}
    (hPhys : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hProj : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hr : 0 ≤ r) (hθ : 0 < θ) (hρr : θ / 2 ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSep : 12 * Real.log S.L ≤ θ * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRMQ : 18 * (S.L : ℝ) ≤ RM)
    (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hV : ∀ i x, V i x ∈ G.complexified)
    (hBfine : 0 ≤ Bfine) (hBback : 0 ≤ Bback) (hBh : 0 ≤ Bh) (hKrow : 0 ≤ Krow)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ Krow * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) :
    let ρ := θ / 2
    let F := dirichletG1 hG ΩD V J
    let H := dirichletH1 hG ΩD V J
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Zβ := 2 ^ 15 * (S.L : ℝ)^2
    let Bcut := (1 + C * Zβ) * (S.L : ℝ)^2 + C^2 * (S.L : ℝ)^3
    let C₆ := Bh * (Real.sqrt N * (8 * Krow * averagingWeightLoss S ρ * Bfine))
    let ψCoeff := (1 + 12 * (S.L : ℝ) * α) *
      (4 * Bback + Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * (4 * Bfine)))
    let C₇ := 2 * ((S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Zβ)) (2 * B'₀) * c) * ψCoeff
    let K := Bfine + C₆ + C₇
    (S.L : ℝ)^3 * K ≤ B₁ →
    (∀ (base : Bp S) (ν : LBond S → Mat) (M : ℝ), 0 ≤ M →
      (∀ c, layerAveragingWeight S ρ 1 base c * ‖ν c‖ ≤ M) →
      dirichletWeightedFieldNorm V ρ base (H ν) ≤ Bh * M) →
    (∀ (base : Bp S) (f : Forms), dirichletWeightedFieldNorm V ρ base (F f) ≤
      2 * dirichletWeightedFieldNorm V ρ base (Green[hG,V,ΩD] f)) →
    (∀ (base : Bp S) (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖f i x‖ ≤ M) →
      dirichletWeightedFieldNorm V ρ base (F f) ≤ Bfine * M) →
    (∀ (base : Bp S) (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖f i x‖ ≤ M) →
      ∀ p i, weight[ρ,p,base] * scalarCutoffNorm V p ε (determiningCutoff p)
        (vectorSignedDiff false (aC S) V i (F f) i) ≤ spacing[p] ^ (-2 : ℝ) * (Bback * M)) →
    let Cov := retainedFluctuationCovariance hG ΩD V J
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ),
      0 ≤ M → (∀ j z, ‖f j z‖ ≤ M) → (∀ j z, z ∉ block[p] → f j z = 0) →
      ‖Cov f i x‖ ≤ (B₁ * Real.exp (-(θ / 4) * dB S y p)) * (spacing[y]^2 * M) ∧
      ‖vectorSignedDiff b (aC S) V κ (Cov f) i x‖ ≤
        (B₁ * Real.exp (-(θ / 4) * dB S y p)) * (spacing[y] * M) := by
  intro ρ F H B Zβ Bcut C₆ ψCoeff C₇ K hB₁ hLift hRel hFine hBackward Cov
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hc : 0 ≤ c := by
    let p : Bp S := ⟨bc S.toDomSeq (0 : Fine), bc_mem_detB S _⟩
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum p)
  have hK : 0 ≤ K := by
    dsimp only [K, C₆, C₇, ψCoeff, B, Bcut, Zβ, averagingWeightLoss]
    positivity
  refine retainedFluctuation_block_bounds_of_weighted V Cov hθ hK hSep hB₁ ?_
  intro base f M hM hW
  have hSize : dirichletWeightedFieldNorm V ρ base (F f) ≤ Bfine * M :=
    hFine base f M hM hW
  have hCut := hBackward base f M hM hW
  have hP : piF1 hG (S.ef ⁻¹' ΩD) (F f) = F f := P_cinv
    (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG _) f
  have hLayer := retainedFluctuation_layer_term_weighted hG ΩD V J hρ hKrow hBfine
    hRMQ hRow base f hM hSize (hLift base)
  have hGauge := retainedFluctuation_gauge_term_weighted hG hPhys hProj hr hρ hρr hScale hSum
    hRM hTrans hC hB₀ hBβ hB'₀ hε hε₀ hε₁ (mul_nonneg hBfine hM) (mul_nonneg hBback hM)
    hWide hU X hα hαs hReg hMove J hV base (F f) hP hSize hCut (hRel base)
  exact retainedFluctuation_covariance_weighted hG ΩD V J base f
    (B₅ := Bfine) (B₆ := C₆) (B₇ := C₇) hSize
    (hLayer.trans_eq (by dsimp only [C₆]; ring))
    (hGauge.trans_eq (by dsimp only [C₇, ψCoeff]; ring))

end

end CoreLean.WalkLocal
