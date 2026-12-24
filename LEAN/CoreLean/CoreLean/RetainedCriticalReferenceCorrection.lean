module

public import CoreLean.RetainedCriticalReferenceReal
public import CoreLean.RetainedDivergenceFixedPoints

@[expose] public section

/-! The uniform full-sequence scalar correction from the same physical
propagator chart selected by the fixed-point theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet MultiscaleAverages Blocks SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- The scalar correction uses the unperturbed point-21 projection and
global Green bounds, with constants fixed before the sequence. -/
theorem retained_critical_reference_correction (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (P : RetainedPropagatorCorollaryParameters T.L) :
    ∃ δ c_ap C_ap : ℝ, 0 < δ ∧ 0 < c_ap ∧
    ∀ (S : SeqDom), S.L = T.L → 0 < S.k →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ δ → RegularField S hG U α →
      (∀ y ∈ detB S.toDomSeq, ∀ x, Wf S U y x ∈ G.carrier) →
      ∀ a θ CQ κRef γb CT₀ CP CT : ℝ,
        RetainedDivergenceOperatorChartAt hG P Ω[S] U (0 : Forms[S]) α 0 a θ CQ κRef γb CT₀ CP CT →
        RetainedLandauCorrectionWithResidualAt S hG Ω[S] U S.k c_ap C_ap
          (admissibilityRemainder (S.truncate S.k) U)
          (RetainedGauge.Admissible (S.truncate S.k) .mean U) := by
  let h := hS T
  have hh : 1 ≤ h := by
    have hT := T.three_le_L
    dsimp only [h, hS]
    omega
  let B₀ := P.coefficient N
  let B := retainedGlobalBoundConstant T P.rate B₀
  let B_R := max 1 B * (1 + max 1 B)
  let C_H := 2 * (max 1 B)^2 * B₀ * T.toContSeq.c1 (1 / 2) (P.rate / 2)
  let C_ap := 2 * (T.L : ℝ) + 16 * (T.L : ℝ)^4 * B_R
  have hRate : 0 < P.rate := by unfold RetainedPropagatorCorollaryParameters.rate; positivity [P.δ_sf_pos]
  have hB₀ : 0 ≤ B₀ :=
    (P.B_sf_pos.le.trans P.B_G_ge).trans (le_max_left _ _)
  have hB : 0 ≤ B := by unfold B retainedGlobalBoundConstant Summation.ContSeq.c1; positivity
  have hBR : 0 ≤ B_R := by unfold B_R; positivity
  have hCH : 0 ≤ C_H := by unfold C_H Summation.ContSeq.c1; positivity
  have hCap : 2 * (↑(2 * h + 1 : ℕ) : ℝ) + 16 * (↑(2 * h + 1 : ℕ) : ℝ)^4 * B_R ≤ C_ap := by
    rw [Lr_hS T]
  obtain ⟨δ, c_ap, hδ, hc_ap, hCorrection⟩ := retainedLandauCorrectionAt_with_residual_uniform G hGc hG h hh
    hBR hCH hCap
  refine ⟨δ, c_ap, C_ap, hδ, hc_ap, ?_⟩
  intro S hSL hk hn U α hα hαδ hReg hW a θ CQ κRef γb CT₀ CP CT hChart
  have hS' : hS S = h := by simp only [h, hS, hSL]
  have hV := retained_critical_moved_zero U
  have hWide := hChart.wideFine
  have hGcomplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hWc (y : Site (SequenceAverages.N0 S)) (hy : y ∈ detB S.toDomSeq) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :=
    hGcomplex (hW y hy x)
  have hWnorm (y : Site (SequenceAverages.N0 S)) (hy : y ∈ detB S.toDomSeq) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) (Z : Mat) :
      ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hW y hy x))]
    linarith only [norm_nonneg Z]
  have hWunit (y : Site (SequenceAverages.N0 S)) (hy : y ∈ detB S.toDomSeq) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :=
    G.unitary _ (hW y hy x)
  have hProp := hChart.propagator (1 / 2) (by norm_num) (by norm_num)
  have hInv := hProp.invertible
  have hProj := hProp.bounds.projection
  have hGlobal := hChart.globalGreen
  rw [hV] at hInv hProj hGlobal
  have hBg : retainedGlobalBoundConstant S P.rate (P.coefficient N) = B := by
    simp only [B, B₀, retainedGlobalBoundConstant, Summation.ContSeq.c1,
      show S.toContSeq.L = S.L from rfl, show T.toContSeq.L = T.L from rfl, hSL]
  rw [hBg] at hGlobal
  have hOps := gaugeStepOperatorProperties S hG Ω[S] U hRate hB hB₀ hChart.separation hGlobal
    hProj hWide hWc hWnorm hInv.2.1
  have hSum : S.toContSeq.c1 (1 / 2) (P.rate / 2) = T.toContSeq.c1 (1 / 2) (P.rate / 2) := by
    simp only [Summation.ContSeq.c1, show S.toContSeq.L = S.L from rfl,
      show T.toContSeq.L = T.L from rfl, hSL]
  rw [hSum] at hOps
  let D := S.truncate S.k
  let CfgT (R : SeqDom) := Config N (SequenceAverages.N0 R)
  let Facts (R : SeqDom) (V : CfgT R) :=
    RegularField R hG V α ∧
    (∀ y ∈ detB R.toDomSeq, ∀ x ∈ Blk R.toDomSeq (R.toDomSeq.sc y) y, Wf R V y x ∈ G.complexified) ∧
    (∀ y ∈ detB R.toDomSeq, ∀ x ∈ Blk R.toDomSeq (R.toDomSeq.sc y) y,
      (Wf R V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
    RetainedPropagatorInvertible hG Set.univ V ∧ GaugeStepOperatorProperties R hG Set.univ V B_R C_H
  have hFacts : Facts S U := ⟨hReg, hWc, hWunit, hInv, hOps⟩
  have shift {D D' : SeqDom} (e : D = D') (V : CfgT D) (hF : Facts D V) :
      Facts D' (cast (congrArg CfgT e) V) := by cases e; exact hF
  have e : S = D := (SeqDom.truncate_full S).symm
  have h' := shift e U hFacts
  have hU : cast (congrArg CfgT e) U = U := cast_eq _ _
  rw [hU] at h'
  obtain ⟨hReg', hWc', hWunit', hInv', hOps'⟩ := h'
  exact hCorrection S hS' S.k hk le_rfl hn hChart.size Ω[S] U α hα hαδ hReg'
    (fun _ _ => Set.mem_univ _) hWc' hWunit' hInv'.1 hInv'.2.1 hOps'

end

end CoreLean.WalkLocal