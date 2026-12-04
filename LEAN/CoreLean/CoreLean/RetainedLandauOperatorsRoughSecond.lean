import CoreLean.RetainedFluctuationPropagatorSecondCorrectionCutoff

/-! The projected quadratic correction on an input with only a controlled gauge gradient. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- The quadratic source estimate uses only the value of the forward gauge projection.
/-- The quadratic correction gains the full weighted field bound from
the values of the input and the first differences of its gauge function. -/
theorem retained_landau_second_rough_correction {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M α C₂ : ℝ}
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
    (hV : ∀ i x, V i x ∈ G.complexified) (base : Bp S) (J A : Forms) (hM : 0 ≤ M) (hC₂ : 0 ≤ C₂)
    (hA : ∀ p : Bp S, ∀ i x, x ∈ block[p] → wt[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M)
    (hQuad : ∀ (W : Forms) (K : ℝ), 0 ≤ K →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖W i x‖ ≤ K) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤ C₂ * K) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let l := dirichletGaugeFunction S hG d A
    let F := GsD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
    let B := (S.L : ℝ)^ (4 : ℝ) * B₀ * c
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + C^2 * (S.L : ℝ)^3
    let H := (S.L : ℝ)^ (4 : ℝ) * (Bβ * (1 + Z)) * c
    let Kψ := (1 + 12 * (S.L : ℝ) * α) * (Real.exp (ρ * (8 * S.L + 2)) * Bcut * B^2 + H)
    let Cg := (S.L : ℝ)^ (4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c
    (∀ p : Bp S, ∀ i x, x ∈ block[p] → wt[ρ,p,base] * spacing[p] * ‖Dfw (aC S) V i l x‖ ≤ M) →
    dirichletWeightedFieldNorm V ρ base (F (dirichletDelta2pi hG ΩD V J A)) ≤
      (B + Cg * Kψ) * (Real.sqrt N * (C₂ * (2 * M))) := by
  intro d l F B Z Bcut H Kψ Cg hDL
  let W := dirichletPcal hG d A
  let f := dirichletDelta2 hG ΩD V J W
  let g := piF1 hG Set.univ f
  have hW (i : Fin 4) (x : Fine) : fineAveragingWeight S ρ 1 base x * ‖W i x‖ ≤ 2 * M := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ block[p] := mem_blk_bc S x
    rw [fineAveragingWeight_eq_of_mem_block hx ρ 1 base, Real.rpow_one]
    change wt[ρ,p,base] * spacing[p] * ‖A i x - Dfw (aC S) V i l x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (a0_pos S).le (aB_pos S p).le))).trans ?_
    rw [mul_add]
    exact (add_le_add (hA p i x hx) (hDL p i x hx)).trans_eq (by ring)
  obtain ⟨hEq, hg⟩ := retainedFluctuation_delta2pi_projected_source hG ΩD V J A hUnit hV base
    (hQuad W (2 * M) (by positivity) hW)
  have hBound := retained_dirichlet_G_PcalT_weighted hG hProp hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hB'₀ hε hεβ hε' hWide hU X hα hαs hReg hMove base g J
    (by positivity : 0 ≤ Real.sqrt N * (C₂ * (2 * M))) (QLieC.piF1_mem hG Set.univ f) hg
  rw [hEq]
  exact hBound

end

end CoreLean.WalkLocal
