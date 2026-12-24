/-
`lem:sf-vector-decay` of BALABAN_CORE.tex for a Dirichlet domain `Ω_D ⊃ Ω_1`, eq:sf-vector-conjugated: the proof of
`conj_U` with the projection of the domain, the lower bound `vector_lower_dir` in the place of the bound on the torus,
and the bounds of the projection term (`P_conjU`, `Pcomp`), which hold for every `Ω_D`.

* `formUD`, `conj_U_dir`;
* `TUD`, `pair_TUD`, `decay_U_comp_dir` (the compressed inverse with `π₁ = piF1 hG Ω_D`).
-/
module

public import CoreLean.SFVectorConj
public import CoreLean.SFDirichlet

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal ConcretePairing PartitionUnity

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- The form of `Δ_𝖺(𝐔)` with the Dirichlet domain `Ω_D`, with the constraint form `QU`. -/
def formUD {G : GaugeGroup N} (hG : G.LieInput) [NeZero N] (X : Fin 4 → Site NF → Mat) (W : Site NF → Site NF → GLN)
    (ΩD : Set (Site NF)) (QU : (Fin 4 → Site NF → Mat) → (Fin 4 → Site NF → Mat) → ℂ) (B C : Fin 4 → Site NF → Mat) : ℂ :=
  pair1V S B (Ds2 a1 (cfgX X) (D1 a1 (cfgX X) C)) + pair1V S B (D0L a1 (cfgX X) (Ds1L a1 (cfgX X) C)) +
    pair1V S B (hessOp' a1 hG (cfgX X) C) - pairP S X W ΩD B C + QU B C

namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {δ0 : ℝ} {ΩD : Set (Site (SequenceAverages.N0 S))}

/-- **eq:sf-vector-conjugated for a Dirichlet domain `Ω_D ⊃ Ω_1`** (`lem:sf-vector-decay`, the steps "The trivial configuration" and
"The complex field"), with the comparison of the constraint terms as the input `hQ`:
`Re⟨(e^φA)^*, Δ_𝖺(𝐔)(e^{-φ}A)⟩ ≥ ((2^{13}C_loc)⁻¹ - E)N(A)²`. -/
theorem conj_U_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (H : ScalarHyp S X α₁ W η ΩD δ0)
    (hα512 : α₁ ≤ 1 / 512) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
    (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
    (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
    (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
    (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
    (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
    (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
    (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
    (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
    (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
    (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
    (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
    (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
    (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
    (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
    (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
    (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
    (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
    (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
      Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδθ : δ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0)) (hδL : 16 * S.L * δ ≤ 1)
    (ph : Site NF → ℝ) (hph : ∀ x x', |ph x - ph x'| ≤ δ * S.dF x x')
    (QU : (Fin 4 → Site NF → Mat) → (Fin 4 → Site NF → Mat) → ℂ) {εQ : ℝ} (A : Fin 4 → Site NF → Mat)
    (hQ : |(QU (expA S ph A) (expA S (fun x => -ph x) A)).re - Qnorm S A| ≤ εQ * (gradNorm S A + wnorm S A)) :
    ((2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η δ εQ) * (gradNorm S A + wnorm S A) ≤
      (formUD S hG X W ΩD QU (expA S ph A) (expA S (fun x => -ph x) A)).re := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) ≤ S.L := by linarith
  have hRML : (S.L : ℝ) < RMS := by
    have h8 := H.hRM8
    have h2 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL1 (by norm_num)
    linarith
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := Nat.one_le_iff_ne_zero.2 (by have := S.one_le_R; have := S.Lpos; positivity)
  have hα0 := H.hα0
  have hα32 : α₁ ≤ 1 / 32 := by linarith
  have hδL' : δ * S.L ≤ 1 := by linarith [mul_nonneg hδ hL0]
  set B := expA S ph A
  set C := expA S (fun x => -ph x) A
  set Gn := gradNorm S A
  set Wn := wnorm S A
  set Pn := (N : ℝ) * ∑ x, hs2 (Pop S (X0 S) (W1 S) ΩD (Ds1L a1 (cfgX (X0 S)) A) x)
  have hG0 := gradNorm_nonneg' S A
  have hW0 := wnorm_nonneg' S A
  have hlap := lap_comp S hRML H.hX hα0 hα32 hδ hδL ph hph A
  have hgr := grad_conj S hRM1 hδ hδL' ph hph A
  have hhs := hess_comp S hG hRML H.hX hα0 hα512 hδ hδL ph hph A
  have hPc := H.P_conjU hRMb hRMs4 hsmallT hRMθs hRMθc hRMsum hRMsum2 hRMss hδ hδθ ph hph A
  have hPm := H.Pcomp hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds
    hRMp2 hRMps A
  have hP0 := pairP_triv_eq S ΩD A
  have hu := sum_u_sq_le S A
  have hvl := vector_lower_dir S hM hR ({ H.triv with hD := fun x _ => Set.mem_univ x } :
    ScalarHyp (N := N) S (X0 S) 0 (W1 S) 0 Set.univ δ0) hRMb hRMs4 hsmallT0 hRMθs hRMθc hRMsum hRMsum2 hRMss hR1 hRM2 hRMn
    hcutS hε0 hε hΘ ΩD H.hD A
  have hsc := sf_components S hRMn A
  have hCv := H.Cv_nn
  have hCg := H.Cg_nn'
  have hCPv := CPvU_nn S H.hδ0 (H.thetaB_pos (N := N)) hCv hCg
  have hCl : 0 < Cloc S.L := by unfold Cloc SFOneLayer.Col; positivity
  -- the form of `Δ_𝖺(id)` and its lower bound
  have hfA : formAD S ΩD A = Gn + Qnorm S A - Pn := by unfold formAD formF; rfl
  have hfa : (Gn + Wn) * (2 ^ 13 * Cloc S.L)⁻¹ ≤ formAD S ΩD A := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : formF S A ≤ 2 * Cloc S.L * formAD S ΩD A := hvl
    have hF : formF S A = gradNorm S A + Qnorm S A := rfl
    linarith
  -- the terms
  have hhs' : -(2903040 * (N : ℝ) ^ 2 * α₁ * (S.L : ℝ) ^ 6 * Wn) ≤
      (pair1V S B (hessOp' a1 hG (cfgX X) C)).re := by
    have := Complex.abs_re_le_norm (pair1V S B (hessOp' a1 hG (cfgX X) C))
    have := neg_abs_le (pair1V S B (hessOp' a1 hG (cfgX X) C)).re
    linarith
  have hPU : (pairP S X W ΩD B C).re ≤ Pn + Kcomp S N δ0 α₁ η * (Gn + Wn) + 4 * CPvU S N δ0 α₁ * δ * Wn := by
    have h1 := (abs_le.1 hPc).2
    have h2 := (abs_le.1 hPm).2
    have h3 : (N : ℝ) * CPvU S N δ0 α₁ * δ * ∑ x, (((S.L : ℝ) ^ jj x)⁻¹ * ∑ ν, hs (A ν x)) ^ 2 ≤
        4 * CPvU S N δ0 α₁ * δ * Wn := by
      have h0 : 0 ≤ CPvU S N δ0 α₁ * δ := mul_nonneg hCPv hδ
      have := mul_le_mul_of_nonneg_left hu h0
      linarith
    rw [hP0] at h2
    linarith
  have hQ' := (abs_le.1 hQ).1
  have hlap' := (abs_le.1 hlap).1
  -- the sum
  have hre : (formUD S hG X W ΩD QU B C).re =
      (pair1V S B (Ds2 a1 (cfgX X) (D1 a1 (cfgX X) C)) + pair1V S B (D0L a1 (cfgX X) (Ds1L a1 (cfgX X) C))).re +
        (pair1V S B (hessOp' a1 hG (cfgX X) C)).re - (pairP S X W ΩD B C).re + (QU B C).re := by
    unfold formUD
    simp only [Complex.add_re, Complex.sub_re]
  rw [hre]
  have hK1 : 0 ≤ 2903040 * (N : ℝ) ^ 2 * α₁ * (S.L : ℝ) ^ 6 := by positivity
  have hK2 : 0 ≤ 4 * CPvU S N δ0 α₁ * δ := by positivity
  have hK3 : 0 ≤ 16 * (S.L : ℝ) ^ 2 * δ ^ 2 := by positivity
  have e1 : 2903040 * (N : ℝ) ^ 2 * α₁ * (S.L : ℝ) ^ 6 * Wn ≤ 2903040 * (N : ℝ) ^ 2 * α₁ * (S.L : ℝ) ^ 6 * (Gn + Wn) :=
    mul_le_mul_of_nonneg_left (by linarith) hK1
  have e2 : 4 * CPvU S N δ0 α₁ * δ * Wn ≤ 4 * CPvU S N δ0 α₁ * δ * (Gn + Wn) :=
    mul_le_mul_of_nonneg_left (by linarith) hK2
  have e3 : 16 * (S.L : ℝ) ^ 2 * δ ^ 2 * Wn ≤ 16 * (S.L : ℝ) ^ 2 * δ ^ 2 * (Gn + Wn) :=
    mul_le_mul_of_nonneg_left (by linarith) hK3
  have key : ((2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η δ εQ) * (Gn + Wn) =
      (Gn + Wn) * (2 ^ 13 * Cloc S.L)⁻¹ - (16 * (S.L : ℝ) ^ 2 * δ ^ 2 * (Gn + Wn) +
        (288 * (α₁ * S.L) + 1728 * (α₁ * S.L) ^ 2) * (Gn + Wn) +
        2903040 * (N : ℝ) ^ 2 * α₁ * (S.L : ℝ) ^ 6 * (Gn + Wn) + Kcomp S N δ0 α₁ η * (Gn + Wn) +
        4 * CPvU S N δ0 α₁ * δ * (Gn + Wn) + εQ * (Gn + Wn)) := by
    unfold Econj; ring
  rw [key]
  linarith

end ScalarHyp


/-! ### The operator and the decay -/

/-- **The operator of the fine model with the Dirichlet domain `Ω_D`**: `T_D(𝐔) = Δ(𝐔) + D_𝐔(1 - P_D(𝐔))D^*_𝐔 + Q_op`. -/
def TUD {G : GaugeGroup N} (hG : G.LieInput) [NeZero N] (X : Fin 4 → Site NF → Mat) (W : Site NF → Site NF → GLN)
    (ΩD : Set (Site NF)) (QOp : Module.End ℂ (Fin 4 → Site NF → Mat)) : Module.End ℂ (Fin 4 → Site NF → Mat) :=
  hessLin a1 hG (by simp [a1]) (cfgX X) +
    D0L a1 (cfgX X) ∘ₗ (1 - Pop S X W ΩD) ∘ₗ Ds1L a1 (cfgX X) + QOp

lemma pair_TUD {G : GaugeGroup N} (hG : G.LieInput) [NeZero N] (X : Fin 4 → Site NF → Mat)
    (W : Site NF → Site NF → GLN) (ΩD : Set (Site NF)) (QOp : Module.End ℂ (Fin 4 → Site NF → Mat))
    (B C : Fin 4 → Site NF → Mat) :
    pair1V S B (TUD S hG X W ΩD QOp C) = formUD S hG X W ΩD (fun B C => pair1V S B (QOp C)) B C := by
  have hP : pairP S X W ΩD B C = pair1V S B (D0L a1 (cfgX X) (Pop S X W ΩD (Ds1L a1 (cfgX X) C))) := by
    unfold pairP
    congr 1
  unfold TUD formUD
  rw [hP]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]
  rw [pair1V_add, pair1V_add, pair1V_sub]
  have hh : hessLin a1 hG (by simp [a1]) (cfgX X) C = Ds2 a1 (cfgX X) (D1 a1 (cfgX X) C) + hessOp' a1 hG (cfgX X) C := rfl
  rw [hh, pair1V_add]
  ring

namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {δ0 : ℝ} {ΩD : Set (Site (SequenceAverages.N0 S))}

/-- **eq:sf-vector-decay for the compressed inverse with a Dirichlet domain `Ω_D ⊃ Ω_1`**: `ckern π₁ T(𝐔)` is invertible, and every `v ∈ ran π₁` with
`π₁T(𝐔)v = π₁(J + D^*_𝐔K)` satisfies the bound of `decay_U`. -/
theorem decay_U_comp_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (H : ScalarHyp S X α₁ W η ΩD δ0)
    (hα512 : α₁ ≤ 1 / 512) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
    (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
    (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
    (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
    (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
    (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
    (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
    (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
    (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
    (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
    (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
    (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
    (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
    (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
    (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
    (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
    (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
    (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
    (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
      Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδθ : δ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0)) (hδL : 16 * S.L * δ ≤ 1)
    (ph : Site NF → ℝ) (hph : ∀ x x', |ph x - ph x'| ≤ δ * S.dF x x')
    (QOp : Module.End ℂ (Fin 4 → Site NF → Mat)) {εQ : ℝ}
    (hQ : ∀ A, |(pair1V S (expA S ph A) (QOp (expA S (fun x => -ph x) A))).re - Qnorm S A| ≤
      εQ * (gradNorm S A + wnorm S A))
    (hQ0 : ∀ A, |(pair1V S A (QOp A)).re - Qnorm S A| ≤ εQ * (gradNorm S A + wnorm S A))
    (hc : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η δ εQ)
    (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 εQ)
    (π₁ : Module.End ℂ (Fin 4 → Site NF → Mat)) (hπ : ∀ A, π₁ (π₁ A) = π₁ A)
    (hπe : ∀ (ψ : Site NF → ℝ) A, π₁ (expA S ψ A) = expA S ψ (π₁ A))
    (hπs : ∀ B C, pair1V S (π₁ B) C = pair1V S B (π₁ C))
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) :
    IsUnit (ckern π₁ (TUD S hG X W ΩD QOp)) ∧
      ∀ v, π₁ v = v → π₁ (TUD S hG X W ΩD QOp v) = π₁ (J + DsU S X K) →
        √(gradNorm S (expA S ph v) + wnorm S (expA S ph v)) ≤
          ((2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η δ εQ)⁻¹ *
            (√(wInv S (expA S ph J)) + 3 * S.L * √(Knorm S ph K)) := by
  have hRML : (S.L : ℝ) < RMS := by
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h8 := H.hRM8
    have h2 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL1 (by norm_num)
    linarith
  have hα32 : α₁ ≤ 1 / 32 := by linarith
  have hθ := H.thetaB_pos (N := N)
  -- the coercivity at `φ = 0`
  have hcoer0 : ∀ A, ((2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 εQ) * (gradNorm S A + wnorm S A) ≤
      (pair1V S A (TUD S hG X W ΩD QOp A)).re := fun A => by
    have h := H.conj_U_dir hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8
      hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ le_rfl (by positivity) (by simp)
      (fun _ => 0) (fun _ _ => by simp) (fun B C => pair1V S B (QOp C)) A
      (by simp only [neg_zero, expA_zero]; exact hQ0 A)
    simp only [neg_zero, expA_zero] at h
    rw [pair_TUD]
    exact h
  refine ⟨?_, fun v hvπ hv => ?_⟩
  · -- the compressed kernel is injective
    set T := TUD S hG X W ΩD QOp
    have hinj : Function.Injective (ckern π₁ T) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro A hA
      rw [ckern_apply] at hA
      have h1 : π₁ (T (π₁ A)) = 0 := by
        have := congrArg π₁ hA
        rwa [map_add, map_sub, hπ, hπ, sub_self, add_zero, map_zero] at this
      have h2 : A = π₁ A := by
        rw [h1, zero_add, sub_eq_zero] at hA; exact hA
      have h3 := hcoer0 A
      have h4 : pair1V S A (T A) = 0 := by
        rw [h2, hπs, h1]
        unfold pair1V; simp only [Pi.zero_apply]
        have : ∀ Z : Mat, emb (N := N) Z = embL Z := fun Z => rfl
        simp [this]
      rw [h4, Complex.zero_re] at h3
      have hg := gradNorm_nonneg' S A
      have hw := wnorm_nonneg' S A
      have h5 : gradNorm S A + wnorm S A ≤ 0 :=
        (mul_le_mul_iff_of_pos_left hc0).1 (by rw [mul_zero]; exact h3)
      have hw0 : wnorm S A = 0 := by linarith
      exact eq_zero_of_wnorm S A hw0
    exact (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · set u := expA S ph v
    have hvu : expA S (fun x => -ph x) u = v := by
      funext μ x
      simp only [u, expA, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_smul]
    have huπ : π₁ u = u := by simp only [u]; rw [hπe, hvπ]
    have heu : π₁ (expA S ph u) = expA S ph u := by rw [hπe, huπ]
    have h := H.conj_U_dir hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8
      hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ hδθ hδL ph hph
      (fun B C => pair1V S B (QOp C)) u (hQ u)
    rw [← pair_TUD, hvu] at h
    have hpair : pair1V S (expA S ph u) (TUD S hG X W ΩD QOp v) = pair1V S (expA S ph u) (J + DsU S X K) := by
      rw [← heu, hπs, hv, ← hπs, heu]
    rw [hpair] at h
    exact decay_of_conj S hRML H.hX H.hα0 hα32 hδ hδL ph hph hc u J K h

end ScalarHyp

end SFBounds
end CoreLean

end
