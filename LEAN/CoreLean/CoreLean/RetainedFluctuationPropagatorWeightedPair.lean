import CoreLean.RetainedFluctuationPropagatorC5
import CoreLean.RetainedFluctuationPropagatorPointwise

/-! The common-coefficient pointwise bound for the fluctuation propagator. -/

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

/-- The coefficient of the weighted fine output cutoff estimate. -/
def retainedFluctuationC5Coefficient
    (L : ℕ) (N : ℕ) (ρ t α C B₀ Bβ B'β c γ Bfine CQ : ℝ) : ℝ :=
  let L₄ := (L : ℝ) ^ (4 : ℝ) * c
  let B := L₄ * B₀
  let Z := 2 ^ 15 * (L : ℝ)^2
  let H := L₄ * (Bβ * (1 + Z))
  let E := Real.exp (ρ * (8 * L + 2))
  let Bcut := (1 + C * Z) * (L : ℝ)^2 + 1 * C^2 * (L : ℝ)^3
  let Dg := 4 * C * (L : ℝ)^2 * Real.exp ((2 * t + ρ) * (L + 4))
  let Fc := 1 + B * (1 + B) * Dg
  let Kgrad := L₄ * (2 * B'β * (1 + Z))
  let Kψ₁ := (1 + 12 * (L : ℝ) * α) * (E * Bcut * (B + 2 * B^2) + H) * (24 * Fc)
  let K₁ := (H * (Real.sqrt N * (6 * Fc)) + Kgrad * Kψ₁) / 2
  let Kψ₂ := (1 + 12 * (L : ℝ) * α) * (E * Bcut * B^2 + H)
  let K₂ := H + Kgrad * Kψ₂
  H * Real.sqrt N + (K₁ * γ + K₂ * (Real.sqrt N * CQ)) * Bfine

/-- The full block constant from the fine, layer and scalar-gauge terms. -/
def retainedFluctuationBlockCoefficient
    (L : ℕ) (N : ℕ) (ρ α C B₀ Bβ B'₀ c Bfine Bback Bh Krow : ℝ) : ℝ :=
  let B := (L : ℝ) ^ (4 : ℝ) * B₀ * c
  let Zβ := 2 ^ 15 * (L : ℝ)^2
  let Bcut := (1 + C * Zβ) * (L : ℝ)^2 + C^2 * (L : ℝ)^3
  let C₆ := Bh * (Real.sqrt N * (8 * Krow * ((L : ℝ)^3 * Real.exp (ρ * (16 * L + 4))) * Bfine))
  let ψCoeff := (1 + 12 * (L : ℝ) * α) *
    (4 * Bback + Real.exp (ρ * (8 * L + 2)) * Bcut * (B * (4 * Bfine)))
  let C₇ := 2 * ((L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Zβ)) (2 * B'₀) * c) * ψCoeff
  (L : ℝ)^3 * (Bfine + C₆ + C₇)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
-- Use the same order-three source in the fine cutoff and in the layer response.
/-- The final two block bounds from the ordinary weighted Green and lift
estimates at one pair. The corrected cutoff estimate is derived here. -/
theorem retainedFluctuation_pointwise_at_weighted_pair {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r θ β₀ ε B₀ Bβ B'₀ B'β c C α γ Bfine CQ Bh Krow B₁ : ℝ}
    (hPhys : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hProj : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hθ : 0 < θ) (hρr : θ / 2 ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSep : 12 * Real.log S.L ≤ θ * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRMQ : 18 * (S.L : ℝ) ≤ RM)
    (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hεβ : ε + ε ≤ β₀) (hε₁ : ε + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (hV : ∀ i x, V i x ∈ G.complexified) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ) (hBh : 0 ≤ Bh) (hKrow : 0 ≤ Krow)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ Krow * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) :
    let ρ := θ / 2
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let F := dirichletG1 hG ΩD V J
    let H := dirichletH1 hG ΩD V J
    let Bback := retainedFluctuationC5Coefficient S.L N ρ (Real.log S.L / RM)
      α C B₀ Bβ B'β c γ Bfine CQ
    retainedFluctuationBlockCoefficient S.L N ρ α C B₀ Bβ B'₀ c Bfine Bback Bh Krow ≤ B₁ →
    (∀ (base : Bp S) A, P A = A → ∀ i x, fineAveragingWeight S ρ 3 base x *
      ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤ CQ * dirichletWeightedFieldNorm V ρ base A) →
    (∀ (base : Bp S) (ν : LBond S → Mat) (M : ℝ), 0 ≤ M →
      (∀ c, layerAveragingWeight S ρ 1 base c * ‖ν c‖ ≤ M) →
      dirichletWeightedFieldNorm V ρ base (H ν) ≤ Bh * M) →
    (∀ (base : Bp S) (f : Forms), dirichletWeightedFieldNorm V ρ base (F f) ≤
      2 * dirichletWeightedFieldNorm V ρ base (Green[hG,V,ΩD] f)) →
    (∀ (base : Bp S) (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖f i x‖ ≤ M) →
      dirichletWeightedFieldNorm V ρ base (F f) ≤ Bfine * M) →
    let Cov := retainedFluctuationCovariance hG ΩD V J
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ),
      0 ≤ M → (∀ j z, ‖f j z‖ ≤ M) → (∀ j z, z ∉ block[p] → f j z = 0) →
      ‖Cov f i x‖ ≤ (B₁ * Real.exp (-(θ / 4) * dB S y p)) * (spacing[y]^2 * M) ∧
      ‖vectorSignedDiff b (aC S) V κ (Cov f) i x‖ ≤
        (B₁ * Real.exp (-(θ / 4) * dB S y p)) * (spacing[y] * M) := by
  intro ρ d P F H Bback hB₁ hQuadratic hLift hRel hSource
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hc : 0 ≤ c := by
    let p : Bp S := ⟨bc S.toDomSeq (0 : Fine), bc_mem_detB S _⟩
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum p)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hBback : 0 ≤ Bback := by dsimp only [Bback, retainedFluctuationC5Coefficient]; positivity
  have hεβ' : ε ≤ β₀ := (le_add_of_nonneg_right hε).trans hεβ
  have hε₁' : ε ≤ 1 := (le_add_of_nonneg_right hε).trans hε₁
  refine retainedFluctuation_pointwise_of_cutoff_estimates hG hPhys hProj hr hθ hρr hScale hSep hSum
    hRM hRMQ hTrans hC hB₀ hBβ hB'₀ hε hεβ' hε₁' hWide hU X hα hαs hReg hMove
    J hV hBfine hBback hBh hKrow hRow ?_ hLift hRel hSource ?_
  · exact hB₁
  · intro base f M hM hf
    exact retainedFluctuation_G1_weighted_cutoff hG hPhys hUnits hr hρ hρr hScale hSum hRM hTrans
      hC hB₀ hBβ hB'β hε hε hεβ hε₁ hWide hU X hα hαs hReg hMove J hγ hBfine hCQ hV hJ hJw
      hFine base (hQuadratic base) f M hM (retainedFluctuation_block_source_of_fine_weight ρ M base f hf)
      (hSource base f M hM hf)

end

end CoreLean.WalkLocal
