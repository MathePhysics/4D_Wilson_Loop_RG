module

public import CoreLean.RetainedProjectionDifferenceBlockInverse
public import CoreLean.RetainedProjectionDifferenceInverseCoefficient
public import CoreLean.RetainedProjectionDifferenceKernel

@[expose] public section

/-! The block inverse assertion with its physical coefficient and rate. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators BlockCalc CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)

omit [NeZero N] in
/-- Express the physical inverse bound in units of the fine spacing. -/
theorem retained_projection_inverse_normalize (T : SeqDom)
    (C : (Site (SequenceAverages.N0 T) → Mat) → (Site (SequenceAverages.N0 T) → Mat))
    {b ρ : ℝ}
    (h : BB (fun y => SequenceAverages.a0 T * aB T y) (dB T) C (nrmD T) (nrmD T)
      Finset.univ Finset.univ b (-4) ρ) :
    BB (aB T) (dB T) C (nrmD T) (nrmD T)
      Finset.univ Finset.univ (SequenceAverages.a0 T^(-4 : ℤ) * b) (-4) ρ := by
  intro f y
  refine ⟨(h f y).1, fun hy => ((h f y).2 hy).trans_eq ?_⟩
  rw [mul_zpow]
  ring

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 5000 in
/-! The spacings of the two sequences have the same fine unit. -/
/-- Clause (ii) for the physical given and clipped block inverses. -/
theorem retained_projection_block_inverse
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {Bsf Cn δ : ℝ} (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn) (hδ : 0 ≤ δ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) logM U 1 D
    let Fl : Op := Gp T hG (fun _ => True) logM U 1 Dl
    let C := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T Dl U
    let cSum := projectionSummationConstant S δ
    let Kd := retainedDomainDifferenceCoefficient S.L δ cSum Bsf Cn
    let Kc := retainedBlockInverseDifferenceCoefficient S.L δ cSum Bsf Cn
    let cen := cubeC hM hR (q := q)
    IsUnit (ckern (piB S hG D) (Mop F (Qpseq S (fun _ => True) logM U)
      (QpseqStar S (fun _ => True) logM U))) →
    IsUnit (ckern (piB T hG Dl) (Mop (Gp T hG (fun _ => True) logM U 1 Dl)
      (Qpseq T (fun _ => True) logM U) (QpseqStar T (fun _ => True) logM U))) →
    (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
    (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
      Wf T U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
    RetainedDomainDifferenceGlobalBounds G U F δ Bsf Cn →
    RetainedProjectionSourceBound (S := T) G Fl Bsf δ 2 →
    RetainedDomainDifferenceEstimates G U F Fl q.1 cen δ Kd →
    BB (fun y => a * aB S y) (dB S) C (nrmD S) (nrmD S)
      Finset.univ Finset.univ (96 * Bsf) (-4) (δ / 32) →
    BB (fun y => SequenceAverages.a0 T * aB T y) (dB T)
      (blockSiteInverse hG T Dl U) (nrmD T) (nrmD T) Finset.univ Finset.univ Bsf (-4) δ →
    4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 32 →
    4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 →
    (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ cSum) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ cSum) →
    let J : Op := hmulL (inC hM hR (q := q))
    (BB (fun y => a * aB S y) (dB S) (J * (C - Cl) * J : Op) (nrmD S) (nrmD S)
      (inF hM hR (q := q)) (inF hM hR (q := q)) (Kc * Real.exp (-(δ / 128 * gap))) (-4) (δ / 128)) ∧
    (∀ f : Form, (∀ z ∉ tcube S q.1 cen 0, f z = 0) → ∀ y : Bp S, y.1 ∈ tcube S q.1 cen 0 →
      ‖C f y.1 - Cl f y.1‖ ≤ Kc * Real.exp (-(δ / 128 * gap)) * (a * aB S y)^(-4 : ℤ) *
        ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) * nrmD S f z) := by
  classical
  intro T D Dl F Fl C Cl cSum Kd Kc cen hU hUl hW hWl hF hFl hSq hC hCl hε hεl hSum hSuml
  let B := 96 * Bsf
  have hB' : 0 ≤ B := by dsimp only [B]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hc : 1 ≤ cSum := by
    let y : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
    have h := Finset.single_le_sum (f := fun z : Bp S => Real.exp (-(δ / 128 * dB S y z)))
      (fun z _ => (Real.exp_pos _).le) (Finset.mem_univ y)
    simpa only [dB, S.dF_self, mul_zero, neg_zero, Real.exp_zero] using h.trans (hSum y)
  have hc0 := zero_le_one.trans hc
  have hKd : 0 ≤ Kd := by dsimp only [Kd, retainedDomainDifferenceCoefficient]; positivity
  have hKc : 0 ≤ Kc := by dsimp only [Kc, retainedBlockInverseDifferenceCoefficient]; positivity
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL) S.RMS_pos.le
  have hεl0 : 0 ≤ Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ T.L from hL)) T.RMS_pos.le
  have hF' : RetainedProjectionSourceBound G F B (δ / 2) 2 := by
    intro f hf y
    simpa only [zpow_ofNat] using (hF f hf y).1
  have hSum' (y : Bp S) : ∑ z : Bp S, Real.exp (-((δ / 2 / 4) * dB S y z)) ≤ cSum := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (dB_nonneg S y z)))).trans (hSum y)
  have hSuml' (y : Bp T) : ∑ z : Bp T, Real.exp (-(δ / 4 * dB T y z)) ≤ cSum := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (dB_nonneg T y z)))).trans (hSuml y)
  have hX := retained_projection_block_kernel hG D U hB' (show 0 ≤ δ / 2 by positivity) hc0 hW hF'
    (by linarith only [hε, hε0, hδ]) hSum'
  have hXl := retained_projection_block_kernel (S := T) hG Dl U hB hδ hc0 hWl hFl
    (by linarith only [hεl, hεl0, hδ]) hSuml'
  rw [show δ / 2 / 2 = δ / 4 by ring] at hX
  have hMid := retained_projection_middle_window hG hM hR hme heM hD U q hq hKd hW hSq
  have hNorm := retained_projection_inverse_normalize S C hC
  have hNorml := retained_projection_inverse_normalize T (blockSiteInverse hG T Dl U) hCl
  have hWindow := retained_projection_block_inverse_from_window_bounds hG hM hR hme heM hD U q hq
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hδ
    hU hUl hX hXl hNorm hNorml hMid hε hεl hSum hSuml
  have ha := SequenceAverages.a0_pos S
  have hg : 0 ≤ gap := by positivity
  have hCoeff := retained_projection_inverse_coefficient ha hL hc hB hKd hδ hg
  let gain := Real.exp (-(δ / 128 * gap))
  let J : Op := hmulL (inC hM hR (q := q))
  have hb : (a^(-4 : ℤ) *
      (2^10 * cSum^4 * (S.L : ℝ)^6 * (96 * Bsf) * Bsf * (Bsf^2 + Kd + (96 * Bsf)^2))) * gain =
      a^(-4 : ℤ) * (Kc * gain) := mul_assoc _ _ _
  have hWindow' : BB (aB S) (dB S) (J * (C - Cl) * J : Op) (nrmD S) (nrmD S)
      (inF hM hR (q := q)) (inF hM hR (q := q)) (a^(-4 : ℤ) * (Kc * gain)) (-4) (δ / 128) := by
    refine BB_mono (nrmD_nonneg S) (aB_pos S) ?_ hWindow
    exact hCoeff.trans_eq hb
  constructor
  · intro f y
    refine ⟨(hWindow' f y).1, fun hy => ((hWindow' f y).2 hy).trans_eq ?_⟩
    rw [mul_zpow]
    ring
  intro f hf y hy
  have h := retained_projection_inverse_pointwise hM hR q (C - Cl)
    (K := Kc * gain) (mul_nonneg hKc (Real.exp_pos _).le) hWindow' f hf y hy
  simpa only [LinearMap.sub_apply, Pi.sub_apply] using h

end

end CoreLean.WalkLocal
