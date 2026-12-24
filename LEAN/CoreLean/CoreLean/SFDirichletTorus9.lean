/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
module

public import CoreLean.SFDirichletTorus8
public import CoreLean.SFTUReal

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AxialStraightLattice Blocks BoxGeometry CompressedInverse ConcretePairing Lattices PartitionUnity RegularAverages SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
set_option quotPrecheck false in
set_option hygiene false in
local notation "ζp" => (S.toDomSeq).zeta

/-- **`⟨J, T(𝐔)J⟩` is real** for a hermitian `J` with values in `𝔤^c`, at unitary links and transports, when the
averages `(QJ)(c)` are hermitian. -/
theorem TU_pair_im_dir {ΩD : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (W : Site NF → Site NF → GLN) (hU : (cfgX X).IsGaugeField)
    (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) W)))
    (hb : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X W ΩD)))
    (J : Fin 4 → Site NF → Mat) (hJ : ∀ μ x, (J μ x)ᴴ = J μ x) (hJc : ∀ μ x, J μ x ∈ G.lieC)
    (hQ : ∀ c, (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J c)ᴴ =
      SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J c) :
    (pair1 1 J (TUD S hG X W ΩD (QOpc S X) J)).im = 0 := by
  set U := cfgX X
  have hstar : ∀ f : Site NF → Mat, (∀ x, (f x)ᴴ = f x) → cstar f = f := fun f hf => funext hf
  -- the three terms
  have e : TUD S hG X W ΩD (QOpc S X) J = hessOp a1 hG U J +
      D0 a1 U (Ds1 a1 U J - Pop S X W ΩD (Ds1 a1 U J)) + QOpc S X J := rfl
  rw [e, pair1_add_right, pair1_add_right, Complex.add_im, Complex.add_im]
  have h1 : (pair1 1 J (hessOp a1 hG U J)).im = 0 := by
    have h := pair1_hessOp_eq a1 hG (by simp [a1]) U J hJc
    change pair1 1 J (hessOp a1 hG U J) = pair2 1 (D1 1 U J) (D1 1 U J) + hessBil 1 J J U at h
    rw [h, hessBil_self, Complex.add_im, pair2_herm_im (D1_herm hU hJ) (D1_herm hU hJ), hessForm_im hU hJ, add_zero]
  have hf : ∀ x, (Ds1 1 U J x)ᴴ = Ds1 1 U J x := Ds1_herm hU hJ
  have hPf : ∀ x, (Pop S X W ΩD (Ds1 1 U J) x)ᴴ = Pop S X W ΩD (Ds1 1 U J) x := fun x => by
    have := Pop_cstar S X W ΩD hU hW hK hb (Ds1 1 U J)
    rw [hstar _ hf] at this
    exact (congrFun this x).symm
  have h2 : (pair1 1 J (D0 a1 U (Ds1 a1 U J - Pop S X W ΩD (Ds1 a1 U J)))).im = 0 := by
    change (pair1 1 J (D0 1 U (Ds1 1 U J - Pop S X W ΩD (Ds1 1 U J)))).im = 0
    rw [pair1_comm', pair1_D0]
    exact pair0_herm_im (fun x => by rw [Pi.sub_apply, conjTranspose_sub, hf, hPf]) hf
  have h3 : (pair1 1 J (QOpc S X J)).im = 0 := by
    have ha0 := SequenceAverages.a0_pos S
    set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
    have eQ : QOpc S X J = (a ^ 2 * (((1 : ℝ) : ℂ))⁻¹) •
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) J := rfl
    rw [eQ, pair1_smul_right]
    have hP : pair1 1 J (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) J) =
        (a ^ 4)⁻¹ * pairForm1 a (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U
          ((1 : ℝ) : ℂ) J) J := by
      rw [pairForm1_eq_pair1, pair1_comm' 1 _ J, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 ha), one_mul]
    rw [hP, SequenceAverages.constraintOp_form]
    have hs : (∑ c : SequenceIndex.LBond S, ((c.ac : ℝ) : ℂ) ^ 2 *
        ntr (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U J c *
          SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U J c)).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Complex.mul_im, ntr_herm_im (hQ c) (hQ c)]
      have : (((c.ac : ℝ) : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
      rw [this]; ring
    rw [show a ^ 2 * (((1 : ℝ) : ℂ))⁻¹ = ((SequenceAverages.a0 S ^ 2 : ℝ) : ℂ) by
        simp only [a, Complex.ofReal_one, inv_one, mul_one]; push_cast; ring,
      show (a ^ 4)⁻¹ = (((SequenceAverages.a0 S ^ 4)⁻¹ : ℝ) : ℂ) by simp only [a]; push_cast; ring,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_one, one_mul, hs, mul_zero, mul_zero]
  rw [h1, h2, h3]; ring

/-- **`thm:small-field`(i), `T(𝐔)` is symmetric and positive definite on the forms with values in `𝔤`, for a real
small field on the torus**: with the hypotheses of `Gs_bounds_dir` and `X` with values in `𝔤`, `⟨J, T(𝐔)J⟩` is real
(`TU_pair_im_dir`: the reality of the Hessian form, of `P`, and of the averages, `Qseq_mem_lie_torus`) and positive for
`J ≠ 0` (`conj_U_dir` at `φ = 0`, with the comparison of the constraint terms of `constraintOp_hQ`). -/
theorem TU_pos_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ0)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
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
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁)),
      IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))) ∧
      ((∀ μ x, X μ x ∈ G.lie) → ∀ J : Fin 4 → Site NF → Mat, (∀ μ x, J μ x ∈ G.lie) → J ≠ 0 →
        (pair1V S J (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) J)).im = 0 ∧ 0 < (pair1V S J (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) J)).re) := by
  obtain ⟨c2, Ko, C, hc2, hKo, hC, hQ⟩ := constraintOp_hQ h₀ hh₀ G hGc hN
  obtain ⟨cW, hcW, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  obtain ⟨cQ, hcQ, hQr⟩ := Qseq_mem_lie_torus h₀ hh₀ G hGc hN hG
  refine ⟨min c2 (min cW cQ), Ko, C, 0, 0, lt_min hc2 (lt_min hcW hcQ), hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  unfold cDec at hc
  unfold epsQ at hc hc0
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hδL : 16 * S.L * δ₁ ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * S.L)).1 hδ₁L
    have e : 16 * S.L * δ₁ = (δ₁ * (128 * S.L)) / 8 := by ring
    rw [e]; linarith
  have hθ := H.thetaB_pos (N := N)
  -- the coercivity at `φ = 0`
  obtain ⟨hQ1, hQ2⟩ := hQ S rfl hRM18 hR1' hn H.hX H.hα0 (hαc.le.trans (min_le_left _ _))
    (hKαc.trans (min_le_left _ _)) hδ₁0.le hδL (fun _ => 0)
    (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _))
    (aa := ((1 : ℝ) : ℂ)) (by simp)
  refine ⟨(H.decay_U_comp_dir hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8
      hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0.le hδ₁θ hδL (fun _ => 0)
      (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _)) (QOpc S X) hQ1 hQ2
      hc hc0 (SequenceOperators.piF1 hG ΩD) (fun A => piF1_idem hG _ A) (piF1_expA_dir S hG ΩD) (piF1_pair1V_dir S hG ΩD) 0 0).1, ?_⟩
  intro hXr J hJ hJ0
  have hco := H.conj_U_dir hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8
    hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ le_rfl (by positivity) (by simp)
    (fun _ => 0) (fun _ _ => by simp) (fun B C => pair1V S B (QOpc S X C)) J
    (by simp only [neg_zero, expA_zero]; exact hQ2 J)
  simp only [neg_zero, expA_zero] at hco
  rw [← pair_TUD] at hco
  have hw : 0 < wnorm S J := by
    rcases (wnorm_nonneg' S J).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_wnorm S J h.symm) hJ0
  have hg := gradNorm_nonneg' S J
  -- the reality
  have hJh : ∀ μ x, (J μ x)ᴴ = J μ x := fun μ x => (hJ μ x).1
  have hU : (cfgX X).IsGaugeField := fun μ x => G.unitary _ (RelativeAverage.exp_mem_of_lie G (hXr μ x))
  have hW := hWu S rfl hRM2' hn H.hX H.hα0 hXr (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_left _ _)))
  have hb := (H.block_inverse hRMb hRMs4 hsmallTb).1
  have hQh : ∀ cb, (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J cb)ᴴ =
      SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J cb := fun cb =>
    (hQr S rfl hRM2' hn H.hX H.hα0 hXr (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_right _ _))) J hJ cb).1
  have him := TU_pair_im_dir S hG X (Wf S (cfgX X)) hU hW (H.hK (N := N)) hb J hJh
    (fun μ x => CoreLean.GaugeGroup.lie_subset_lieC (hJ μ x)) hQh
  rw [pair1V_eq_pair1 S hJh]
  refine ⟨by rw [Complex.mul_im, him, Complex.natCast_im]; ring, ?_⟩
  rw [← pair1V_eq_pair1 S hJh]
  exact lt_of_lt_of_le (mul_pos hc0 (add_pos_of_nonneg_of_pos hg hw)) hco

end SFBounds
end CoreLean

end
