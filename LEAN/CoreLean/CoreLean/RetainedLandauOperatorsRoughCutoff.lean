import CoreLean.RetainedLandauOperatorsRoughCorrectionCutoff
import CoreLean.RetainedLandauOperatorsRoughBlocks

/-! Determining-cutoff estimates on the two Green corrections at a rough input. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet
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

/-- The coefficients of the first and second rough-input cutoff bounds. -/
def retainedLandauRoughCutoffConstants (L N : ℕ) (ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂ : ℝ) : ℝ × ℝ :=
    let L₄ := (L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let B' := L₄ * (2 * D'₀)
    let Z := 2 ^ 15 * (L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let H' := L₄ * (Dβ * (1 + Z))
    let Nₐ := ((1 + B + 8 * B^2) * (768 * H') + B' * (1 + 12 * (L : ℝ) * α) * H')
    let Bcut := (1 + C * Z) * (L : ℝ)^2 + 1 * C^2 * (L : ℝ)^3
    let T := Real.exp (ρ * (8 * L + 2)) * Bcut
    let Kψ := (1 + 12 * (L : ℝ) * α) * (T * (B + 2 * B^2) + H') * 24
    let Kψ₂ := (1 + 12 * (L : ℝ) * α) * (T * B^2 + H)
    let Kπ := L₄ * (1 + Z) * (Bβ * (Real.sqrt N * (6 * γ * Nₐ)) + 2 * B'β * (Kψ * γ * Nₐ))
    let K₂ := (H + L₄ * (2 * B'β * (1 + Z)) * Kψ₂) * (Real.sqrt N * (C₂ * (2 * Nₐ)))
    (Kπ, K₂)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
-- Feed the bounded rough vertex into the two determining-cutoff estimates.
/-- A bounded rough divergence source gives signed gradient cutoff bounds for
both corrections after applying the uncorrected inverse. -/
theorem retained_landau_rough_cutoffs_on_weighted_source {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε ε' B₀ Bβ B'₀ B'β Dβ D'₀ D'β c C M α γ C₂ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hAux : PhysicalPropagatorBounds hG ΩD U V r β₀ ε' B₀ Dβ D'₀ D'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hDβ : 0 ≤ Dβ) (hD'₀ : 0 ≤ D'₀)
    (hβ : 0 ≤ β) (hβε : β + ε ≤ ε') (hε : 0 ≤ ε) (hε' : ε' ≤ β₀) (hβ₀ : β₀ ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hV : ∀ i x, V i x ∈ G.complexified) (base : Bp S)
    (J : Forms) (hγ : 0 ≤ γ) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (k : Tensor) (hM : 0 ≤ M) (hk : ∀ ν i x, k ν i x ∈ G.lieC)
    (hWeight : ∀ p : Bp S, ∀ ν i x, x ∈ block[p] → wt[ρ,p,base] * ‖k ν i x‖ ≤ spacing[p]^(-2 : ℝ) * M)
    (b : Bool) (hC₂ : 0 ≤ C₂)
    (hQuad : ∀ (W : Forms) (K : ℝ), 0 ≤ K →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖W i x‖ ≤ K) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤ C₂ * K) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let A := F (physicalVectorDivergence b (aC S) V k)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let K := retainedLandauRoughCutoffConstants S.L N ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂
    ∀ (y : Bp S) (s : Bool) (i κ : Fin 4),
      let cut (W : Forms) := wt[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff s (aC S) V κ W i)
      cut (F (dirichletDeltaPi S hG d A)) ≤ spacing[y]^(-2 : ℝ) * (K.1 * M) ∧
        cut (F (dirichletDelta2pi hG ΩD V J A)) ≤ spacing[y]^(-2 : ℝ) * (K.2 * M) := by
  intro F A d K y s i κ cut
  let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
  let B := L₄ * B₀
  let B' := L₄ * (2 * D'₀)
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  let H := L₄ * (Bβ * (1 + Z))
  let H' := L₄ * (Dβ * (1 + Z))
  let Nₐ := ((1 + B + 8 * B^2) * (768 * H') + B' * (1 + 12 * (S.L : ℝ) * α) * H') * M
  let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
  let T := Real.exp (ρ * (8 * S.L + 2)) * Bcut
  let Kψ := (1 + 12 * (S.L : ℝ) * α) * (T * (B + 2 * B^2) + H') * 24
  let Kψ₂ := (1 + 12 * (S.L : ℝ) * α) * (T * B^2 + H)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hNₐ : 0 ≤ Nₐ := by dsimp only [Nₐ, B, B', H', L₄, Z]; positivity
  have hKψ : 0 ≤ Kψ := by dsimp only [Kψ, T, Bcut, B, H', L₄, Z]; positivity
  have hε'₀ : 0 ≤ ε' := (add_nonneg hβ hε).trans hβε
  obtain ⟨hA, hDL, hm, hψ, _⟩ := retained_landau_first_rough_correction hG hAux hUnit hr hρ hρr
    hScale hSum hRM hTrans hC hB₀ hDβ hD'₀ hε'₀ hε' (hε'.trans hβ₀) hWide hU X hα hαs
    hReg hMove hV base J hγ hJ hJw k hM hk hWeight b
  have hβ₀' : β + ε ≤ β₀ := hβε.trans hε'
  have hβε₁ : β + ε ≤ 1 := hβ₀'.trans hβ₀
  have hβ' : β ≤ β₀ := (le_add_of_nonneg_right hε).trans hβ₀'
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum y)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y q)))
  have hA' (p : Bp S) (j : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      wt[ρ,p,base] * spacing[p] * ‖A j x‖ ≤ Nₐ :=
    (hA p j x hx).trans_eq (by dsimp only [Nₐ, B, B', H', Z, L₄]; ring)
  have hDL' (p : Bp S) (j : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      wt[ρ,p,base] * spacing[p] * ‖Dfw (aC S) V j (dirichletGaugeFunction S hG d A) x‖ ≤ Nₐ :=
    (hDL p j x hx).trans_eq (by dsimp only [Nₐ, B, B', H', Z, L₄]; ring)
  let W := dirichletPcal hG d A
  have hW (j : Fin 4) (x : Fine) : fineAveragingWeight S ρ 1 base x * ‖W j x‖ ≤ 2 * Nₐ := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ block[p] := mem_blk_bc S x
    rw [fineAveragingWeight_eq_of_mem_block hx ρ 1 base, Real.rpow_one]
    change wt[ρ,p,base] * spacing[p] * ‖A j x - Dfw (aC S) V j (dirichletGaugeFunction S hG d A) x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (a0_pos S).le (aB_pos S p).le))).trans ?_
    rw [mul_add]
    exact (add_le_add (hA' p j x hx) (hDL' p j x hx)).trans_eq (by ring)
  constructor
  · let l := dirichletGaugeFunction S hG d A
    let m := mVert (aC S) V J l
    let ψ := RsD S hG d.inN d.log V 1 d.ΩD
      (Gp S hG d.inN d.log V 1 d.ΩD (currentVertexSource S d A l))
    have hMπ (j : Fin 4) (x : Fine) : fineAveragingWeight S ρ 3 base x * ‖m j x‖ ≤ 6 * γ * Nₐ :=
      (hm j x).trans_eq (by dsimp only [Nₐ, B, B', H', Z, L₄]; ring)
    have hψπ (p : Bp S) : wt[ρ,p,base] * scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤
        spacing[p]^(-2 : ℝ) * (Kψ * γ * Nₐ) := by
      have hSmall : scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤
          scalarCutoffNorm U p ε' (determiningCutoff p) ψ := by
        exact add_le_add (holderNorm_le_at_smaller_exponent U S.Lpos (S.toDomSeq.sc p.1) hβε
          (hmulL (determiningCutoff p) ψ)) le_rfl
      exact ((mul_le_mul_of_nonneg_left hSmall (Real.exp_pos _).le).trans (hψ p)).trans_eq (by
        dsimp only [Kψ, T, Bcut, B, H', B', Z, L₄, Nₐ]
        ring)
    have hBound := retained_landau_rough_first_cutoff_of_sources hG hProp hUnit hr hρ
      (hρr.trans (by linarith)) hScale' hRM hBβ hB'β hβ hβ' (hβ'.trans hβ₀) hβε₁
      (by positivity : 0 ≤ 6 * γ * Nₐ) (by positivity : 0 ≤ Kψ * γ * Nₐ)
      base y hSum' J A s i κ hMπ hψπ
    exact hBound.trans_eq (by dsimp only [K, retainedLandauRoughCutoffConstants, Kψ, Nₐ, Z, L₄, T, B, B', H', Bcut]; ring)
  · let f := dirichletDelta2 hG ΩD V J W
    let g := piF1 hG Set.univ f
    obtain ⟨hEq, hg⟩ := retainedFluctuation_delta2pi_projected_source hG ΩD V J A hUnit hV base
      (hQuad W (2 * Nₐ) (by positivity) hW)
    have hBound := retainedFluctuation_PcalT_cutoff hG hProp hr hρ hρr hScale hSum hRM hTrans
      hC hB₀ hBβ hB'β hε hβ hβ₀' hβε₁ hWide hU X hα hαs hReg hMove
      g J (by positivity : 0 ≤ Real.sqrt N * (C₂ * (2 * Nₐ))) (QLieC.piF1_mem hG Set.univ f)
      base y hg s i κ
    change wt[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff s (aC S) V κ (F (dirichletDelta2pi hG ΩD V J A)) i) ≤ _
    rw [hEq]
    exact hBound.trans_eq (by dsimp only [K, retainedLandauRoughCutoffConstants, Kψ₂, H, T, B, Bcut, Z, L₄, Nₐ, H', B']; ring)

end

end CoreLean.WalkLocal
