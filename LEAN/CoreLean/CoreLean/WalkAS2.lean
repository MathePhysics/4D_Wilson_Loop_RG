import CoreLean.WalkTA9
import CoreLean.WalkW1Bound
import CoreLean.WalkTheorem

/-! # The constants of `lem:scalar-walk-expansion`, uniform in the sequence

BALABAN_CORE.tex, l. 9815–9826. The constants of the walk bounds depend on the sequence only through `L`, except for
the factors `L^{-m_M}` of `K₁ = Km1`, of `bSE` and of `PE`. The former are the same for two sequences with the same
`L` (`*_congr`); `bSE` and `PE` are `L^{-m_M}` times constants depending on `L` only (`bSE_eq`, `PE_eq`), which give
the factor `C/M_w` of each step of a walk; `Km1 ≤ Km1b` since `L^{m_M} ≥ 1`, and the constants containing `Km1` are
bounded by the same constants with `Km1b` (`Cuw1_le`, `ffConst_le`, `terminal_le`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  SFLocal
open scoped Matrix.Norms.L2Operator

variable {S S' : SeqDom}

/-! ### Congruence in `L` -/

lemma Csc_congr (h : S.L = S'.L) (N : ℕ) : Csc S N = Csc S' N := by unfold Csc; rw [h]

lemma c1_congrL (h : S.L = S'.L) (a δ : ℝ) : S.toContSeq.c1 a δ = S'.toContSeq.c1 a δ := by
  change 2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * (a * δ)) * (a * δ)⁻¹ ^ 4 =
    2 ^ 21 * (S'.L : ℝ) ^ 8 * Real.exp (2 * (a * δ)) * (a * δ)⁻¹ ^ 4
  rw [h]

lemma r1_congrL (h : S.L = S'.L) (a δ : ℝ) : S.toContSeq.r1 a δ = S'.toContSeq.r1 a δ := by
  change max 1 ((16 * Real.log S.L + 4) / (a * δ)) = max 1 ((16 * Real.log S'.L + 4) / (a * δ))
  rw [h]

lemma CF_congr (h : S.L = S'.L) (δ : ℝ) : CF S δ = CF S' δ := by unfold CF; rw [c1_congrL h, h]

lemma CTh_congr (h : S.L = S'.L) (δ Cs : ℝ) : CTh S δ Cs = CTh S' δ Cs := by unfold CTh; rw [CF_congr h, h]

lemma C2_congr (h : S.L = S'.L) (δ Cs CN : ℝ) : SFBounds.C2 S δ Cs CN = SFBounds.C2 S' δ Cs CN := by
  unfold SFBounds.C2; rw [CTh_congr h, h]

lemma Cv_congr (h : S.L = S'.L) (δ Cs CN : ℝ) : Cv S δ Cs CN = Cv S' δ Cs CN := by
  unfold Cv; rw [C2_congr h, h]

lemma Cd_congr (h : S.L = S'.L) (δ Cs CN : ℝ) : Cd S δ Cs CN = Cd S' δ Cs CN := by
  unfold Cd; rw [CTh_congr h, h]

lemma Cg_congr (h : S.L = S'.L) (δ Cs CN α : ℝ) : Cg S δ Cs CN α = Cg S' δ Cs CN α := by
  unfold Cg; rw [Cd_congr h, C2_congr h, h]

lemma Cw_congr (h : S.L = S'.L) (N : ℕ) (δ α C1 C2 : ℝ) : Cw S N δ α C1 C2 = Cw S' N δ α C1 C2 := by
  unfold Cw; rw [Cg_congr h, Cv_congr h, Csc_congr h, h]

lemma scalarValueCoeff_congr (h : S.L = S'.L) (N : ℕ) (δ : ℝ) :
    scalarValueCoeff S N δ = scalarValueCoeff S' N δ := by
  unfold scalarValueCoeff; rw [Cv_congr h, Csc_congr h, h]

lemma Qc_congr (h : S.L = S'.L) (N : ℕ) (δ β : ℝ) : Qc S N δ β = Qc S' N δ β := by
  unfold Qc; rw [C2_congr h, CTh_congr h, Csc_congr h, h]

/-! ### The factors `L^{-m_M}` -/

/-- `Km1` with `L^{m_M}` replaced by `1`. -/
noncomputable def Km1b (S : SeqDom) (C1 : ℝ) : ℝ := (776 * max C1 3 * S.L + 3) * S.L

lemma Km1b_congr (h : S.L = S'.L) (C1 : ℝ) : Km1b S C1 = Km1b S' C1 := by unfold Km1b; rw [h]

lemma Km1_nonneg (S : SeqDom) (C1 : ℝ) : 0 ≤ Km1 S C1 := by
  unfold Km1
  have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  positivity

lemma Km1_le (S : SeqDom) (C1 : ℝ) : Km1 S C1 ≤ Km1b S C1 := by
  unfold Km1 Km1b
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  exact div_le_self (by positivity) hM

/-- `PE` without the factor `L^{-m_M}`. -/
noncomputable def PEb (S : SeqDom) (N : ℕ) (δ C1 C2p : ℝ) : ℝ :=
  Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N *
    ((4 * N + 9) * (S.L : ℝ) ^ 4 * ((776 * max C1 3 * S.L + 3) * S.L) +
      8 * (S.L : ℝ) ^ 6 * ((1000 * C2p + 6000000 * max C1 3 ^ 2) * S.L ^ 4)))

lemma PEb_congr (h : S.L = S'.L) (N : ℕ) (δ C1 C2p : ℝ) : PEb S N δ C1 C2p = PEb S' N δ C1 C2p := by
  unfold PEb; rw [Csc_congr h, h]

lemma PE_eq (S : SeqDom) (N : ℕ) (δ C1 C2p : ℝ) : PE S S N δ C1 C2p = PEb S N δ C1 C2p / (S.L : ℝ) ^ S.mM := by
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  unfold PE PEb
  field_simp

/-- `bSE` without the factor `L^{-m_M}`. -/
noncomputable def bSEb (S : SeqDom) (N : ℕ) (δ C1 C2p : ℝ) : ℝ :=
  Real.sqrt N * (SFBounds.C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * S.L * Real.exp (8 * S.L * δ) *
    PEb S N δ C1 C2p)

lemma bSEb_congr (h : S.L = S'.L) (N : ℕ) (δ C1 C2p : ℝ) : bSEb S N δ C1 C2p = bSEb S' N δ C1 C2p := by
  unfold bSEb; rw [PEb_congr h, C2_congr h, Csc_congr h, h]

lemma bSE_eq (S : SeqDom) (N : ℕ) (δ C1 C2p : ℝ) :
    bSE S S N δ C1 C2p = bSEb S N δ C1 C2p / (S.L : ℝ) ^ S.mM := by
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  unfold bSE bSEb PEb
  field_simp

/-! ### Bounds of the constants containing `Km1` -/

lemma Cv_nonneg (S : SeqDom) (N : ℕ) (δ : ℝ) : 0 ≤ Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
  unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1
  positivity

/-- `Cuw1` (with `j = 0`) with `L^{m_M}` replaced by `1`. -/
noncomputable def Cuw1b (S : SeqDom) (N : ℕ) (δ α₁ C1 : ℝ) : ℝ :=
  (2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ +
      8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) +
    2 * Km1b S C1 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)

lemma Cuw1b_congr (h : S.L = S'.L) (N : ℕ) (δ α₁ C1 : ℝ) : Cuw1b S N δ α₁ C1 = Cuw1b S' N δ α₁ C1 := by
  unfold Cuw1b; rw [Km1b_congr h, Cg_congr h, Cv_congr h, Csc_congr h, h]

lemma Cuw1_le (S : SeqDom) (N : ℕ) (δ α₁ C1 : ℝ) : Cuw1 S S N δ α₁ C1 0 ≤ Cuw1b S N δ α₁ C1 := by
  have hk := Km1_le S C1
  have hv := Cv_nonneg S N δ
  unfold Cuw1 Cuw1b
  rw [pow_zero, mul_one]
  have hk' : (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM ≤ Km1b S C1 := hk
  have he := (Real.exp_pos (7 / 8 * δ * (S.L + 2))).le
  nlinarith [mul_le_mul_of_nonneg_right hk' (mul_nonneg he hv)]

/-- `ffConst` with `Cuw1` replaced by `Cuw1b`. -/
noncomputable def ffConstB (S : SeqDom) (N : ℕ) (α C₁ B₁ : ℝ) : ℝ :=
  max 0 (scalarValueCoeff S N (dsf0 S)) +
    max 0 (Real.sqrt N * Cuw1b S N (dsf0 S) α C₁) * (S.L : ℝ) ^ 2 *
      Real.exp (4 * (7 / 8 * dsf0 S) * (S.L : ℝ) ^ 3) +
    96 * (S.L : ℝ) ^ 2 * (4 * (B₁ * (1 + 2 ^ 15 * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2 *
      Real.exp (8 * (3 / 8 * dsf0 S) * (S.L : ℝ) ^ 3) +
      257 * (max 0 (Real.sqrt N * Cuw1b S N (dsf0 S) α C₁) * (S.L : ℝ) ^ 2 *
        Real.exp (4 * (7 / 8 * dsf0 S) * (S.L : ℝ) ^ 3)))

lemma ffConstB_congr (h : S.L = S'.L) (N : ℕ) (α C₁ B₁ : ℝ) : ffConstB S N α C₁ B₁ = ffConstB S' N α C₁ B₁ := by
  unfold ffConstB; rw [scalarValueCoeff_congr h, Cuw1b_congr h, dsf0_congr h, h]

lemma ffConst_le (S : SeqDom) (N : ℕ) (α C₁ B₁ : ℝ) : ffConst S N α C₁ B₁ ≤ ffConstB S N α C₁ B₁ := by
  have hm : max 0 (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0) ≤ max 0 (Real.sqrt N * Cuw1b S N (dsf0 S) α C₁) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left (Cuw1_le S N _ α C₁) (Real.sqrt_nonneg _))
  have hE := (Real.exp_pos (4 * (7 / 8 * dsf0 S) * (S.L : ℝ) ^ 3)).le
  unfold ffConst ffConstB
  have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2) hE)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 96 * (S.L : ℝ) ^ 2 * 257)
  nlinarith

/-- The coefficient of the transposed term of length zero with `Km1` replaced by `Km1b`. -/
noncomputable def terminalB (S : SeqDom) (N : ℕ) (δ α β C₁ Z I : ℝ) : ℝ :=
  (1 + 12 * S.L * α) * ((Z + I * Km1b S C₁ + I) * Qc S N δ β) *
    (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) * (2 * (S.L : ℝ) ^ 4 * (1 + Km1b S C₁)))

lemma terminalB_congr (h : S.L = S'.L) (N : ℕ) (δ α β C₁ Z I : ℝ) :
    terminalB S N δ α β C₁ Z I = terminalB S' N δ α β C₁ Z I := by
  unfold terminalB; rw [Km1b_congr h, Qc_congr h, Csc_congr h, h]

lemma Qc_nonneg (S : SeqDom) (N : ℕ) {δ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 ≤ Qc S N δ β := by
  have hKH := SFLocal.KH_ge β hβ1
  have hKD := SFLocal.KD_ge β hβ0 hβ1
  unfold Qc SFBounds.C2 CTh CF SFLocal.Ksf Ksfb Csc Summation.ContSeq.c1
  positivity

lemma terminal_le (S : SeqDom) (N : ℕ) {δ α β C₁ Z I : ℝ} (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hZ : 0 ≤ Z)
    (hI : 0 ≤ I) :
    scalarTransposeTerminalHolderCoeff S N δ α β C₁ Z I ≤ terminalB S N δ α β C₁ Z I := by
  have hk := Km1_le S C₁
  have hk0 := Km1_nonneg S C₁
  have hq := Qc_nonneg S N (δ := δ) hβ0 hβ1
  have hC : 0 ≤ Csc S N := by unfold Csc; positivity
  unfold scalarTransposeTerminalHolderCoeff terminalB
  have hA : 0 ≤ 1 + 12 * (S.L : ℝ) * α := by positivity
  have hE : 0 ≤ Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) := by positivity
  have h1 : (Z + I * Km1 S C₁ + I) * Qc S N δ β ≤ (Z + I * Km1b S C₁ + I) * Qc S N δ β :=
    mul_le_mul_of_nonneg_right (by nlinarith) hq
  have h2 : 2 * (S.L : ℝ) ^ 4 * (1 + Km1 S C₁) ≤ 2 * (S.L : ℝ) ^ 4 * (1 + Km1b S C₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h10 : 0 ≤ (Z + I * Km1 S C₁ + I) * Qc S N δ β := mul_nonneg (by positivity) hq
  have h20 : 0 ≤ 2 * (S.L : ℝ) ^ 4 * (1 + Km1 S C₁) := by positivity
  calc (1 + 12 * (S.L : ℝ) * α) * ((Z + I * Km1 S C₁ + I) * Qc S N δ β) *
        (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) * (2 * (S.L : ℝ) ^ 4 * (1 + Km1 S C₁)))
      ≤ (1 + 12 * (S.L : ℝ) * α) * ((Z + I * Km1b S C₁ + I) * Qc S N δ β) *
        (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) * (2 * (S.L : ℝ) ^ 4 * (1 + Km1b S C₁))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h2 hE) (mul_nonneg hE h20)
        (mul_nonneg hA (h10.trans h1))

end CoreLean.WalkFamilies
