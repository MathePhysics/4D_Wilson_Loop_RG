module

public import CoreLean.WalkAS9
public import CoreLean.TransposedWalksStatementT
public import CoreLean.TW3
public import CoreLean.TW6
public import CoreLean.TW21

@[expose] public section

/-! # `lem:transposed-walks`: the constants

BALABAN_CORE.tex, proof of `lem:transposed-walks` (l. 10133–10166). The constants of the three families, uniform in
the sequences with the same `L` (as `WalkAS7`, `WalkAS8` for `lem:scalar-walk-expansion`): for (i) `B_w + C_Δ`
(`BwiLOf`, `C_Δ = LapCoefB` the constant of the Laplacian of the walk terms); for (ii) with the identity source `BwIdOf`
(`KtIdOf` the uniform bound of `scalarTransposeTerminalHolderCoeffId`); for (iii) `Bw3Of`. The output constants
`B = BbOf/M_w`, `K = KbOf/M_w` are those of `lem:scalar-walk-expansion`(ii), and the sums over `𝐁` at the rates
`(7δ_{sf}/8 - 2λ)/2` and `(7δ_{sf}/8 - 4λ)/2` are bounded by `c₁(3/16)` when `λ ≤ δ_{sf}/8` (`hsum_316`).
* `terminalIdB`, `terminalId_le`, `KtIdOf`, `ZIdOf`, `XIdOf`, `BwIdOf`, `X3Of`, `Z3Of`, `Bw3Of`, `BwiLOf`, their
  congruences in `L`, `hPosId_of`, `hPos3_of`, `hZero3_of`, `hsum_316`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {S S' : SeqDom}

/-- The uniform bound of the terminal Hölder coefficient with the identity source. -/
noncomputable def terminalIdB (S : SeqDom) (N : ℕ) (δ α β C₁ Z I : ℝ) : ℝ :=
  (1 + 12 * S.L * α) * ((Z + I * Km1b S C₁ + I) * Qc S N δ β) *
    (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) * (S.L : ℝ) ^ 6)

lemma terminalIdB_congr (h : S.L = S'.L) (N : ℕ) (δ α β C₁ Z I : ℝ) :
    terminalIdB S N δ α β C₁ Z I = terminalIdB S' N δ α β C₁ Z I := by
  unfold terminalIdB; rw [Km1b_congr h, Qc_congr h, Csc_congr h, h]

lemma terminalId_le (S : SeqDom) (N : ℕ) {δ α β C₁ Z I : ℝ} (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hZ : 0 ≤ Z) (hI : 0 ≤ I) :
    scalarTransposeTerminalHolderCoeffId S N δ α β C₁ Z I ≤ terminalIdB S N δ α β C₁ Z I := by
  have hk := Km1_le S C₁
  have hq := Qc_nonneg S N (δ := δ) hβ0 hβ1
  have hC : 0 ≤ Csc S N := by unfold Csc; positivity
  unfold scalarTransposeTerminalHolderCoeffId terminalIdB
  have hA : 0 ≤ 1 + 12 * (S.L : ℝ) * α := by positivity
  have hE : 0 ≤ Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) * (S.L : ℝ) ^ 6 := by positivity
  have h1 : (Z + I * Km1 S C₁ + I) * Qc S N δ β ≤ (Z + I * Km1b S C₁ + I) * Qc S N δ β :=
    mul_le_mul_of_nonneg_right (by nlinarith) hq
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA) hE

/-- `K_t` of the transposed walk term of length `0` with the identity source. -/
noncomputable def KtIdOf (S : SeqDom) (N : ℕ) (cw β C₁ : ℝ) : ℝ :=
  max 0 (terminalIdB S N (dsf0 S) (alphaW S cw) β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1)

/-- The constant of the transposed walk term of length `0` with the identity source. -/
noncomputable def ZIdOf (S : SeqDom) (N : ℕ) (cw β C₁ : ℝ) : ℝ :=
  max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
      Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
    (KtIdOf S N cw β C₁ * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
      257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
        Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))

/-- `K_out·M_w`, the constant of the output factor times `M_w`. -/
noncomputable def KoutOf (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  BbOf S N C₁ C₂ + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
    257 * BbOf S N C₁ C₂)

/-- The constant of the transposed walk terms of positive length with the identity source, times `M_w`. -/
noncomputable def XIdOf (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  KoutOf S N cw β C₁ C₂ * (S.toContSeq.c1 (3 / 16) (dsf0 S) * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2))

/-- `B_w` of (ii) with the identity source. -/
noncomputable def BwIdOf (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  XIdOf S N cw β C₁ C₂ / CwOf S N C₁ C₂ + ZIdOf S N cw β C₁

/-- The constant of the terms of positive length of (iii), times `M_w`. -/
noncomputable def X3Of (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  KoutOf S N cw β C₁ C₂ * (S.toContSeq.c1 (3 / 16) (dsf0 S) *
    ((1 + BbOf S N C₁ C₂ + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2))

/-- The constant of the term of length `0` of (iii). -/
noncomputable def Z3Of (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  2 + 48 * Cpu S.L * (S.L : ℝ) ^ 5 + (KoutOf S N cw β C₁ C₂ * S.L + 4 * ZIdOf S N cw β C₁ * S.L)

/-- `B_w` of (iii). -/
noncomputable def Bw3Of (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  X3Of S N cw β C₁ C₂ / CwOf S N C₁ C₂ + Z3Of S N cw β C₁ C₂

/-- `B_w` of (i): the field norm and the Laplacian. -/
noncomputable def BwiLOf (S : SeqDom) (N : ℕ) (cw C₁ C₂ B₁ : ℝ) : ℝ :=
  BwOf S N cw C₁ B₁ + LapCoefB S N (alphaW S cw) C₁ C₂

/-! ### Congruence in `L` -/

lemma KtIdOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ : ℝ) : KtIdOf S N cw β C₁ = KtIdOf S' N cw β C₁ := by
  unfold KtIdOf; rw [terminalIdB_congr h, alphaW_congr h, dsf0_congr h, h]

lemma ZIdOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ : ℝ) : ZIdOf S N cw β C₁ = ZIdOf S' N cw β C₁ := by
  unfold ZIdOf; rw [KtIdOf_congr h, scalarValueCoeff_congr h, dsf0_congr h, h]

lemma KoutOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) :
    KoutOf S N cw β C₁ C₂ = KoutOf S' N cw β C₁ C₂ := by
  unfold KoutOf; rw [BbOf_congr h, KbOf_congr h, dsf0_congr h, h]

lemma XIdOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) :
    XIdOf S N cw β C₁ C₂ = XIdOf S' N cw β C₁ C₂ := by
  unfold XIdOf; rw [KoutOf_congr h, scalarValueCoeff_congr h, dsf0_congr h, CoreLean.SFBounds.c1_congr h, h]

lemma BwIdOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) :
    BwIdOf S N cw β C₁ C₂ = BwIdOf S' N cw β C₁ C₂ := by
  unfold BwIdOf; rw [XIdOf_congr h, CwOf_congr h, ZIdOf_congr h]

lemma X3Of_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) : X3Of S N cw β C₁ C₂ = X3Of S' N cw β C₁ C₂ := by
  unfold X3Of; rw [KoutOf_congr h, BbOf_congr h, scalarValueCoeff_congr h, dsf0_congr h, CoreLean.SFBounds.c1_congr h, h]

lemma Z3Of_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) : Z3Of S N cw β C₁ C₂ = Z3Of S' N cw β C₁ C₂ := by
  unfold Z3Of; rw [KoutOf_congr h, ZIdOf_congr h, h]

lemma Bw3Of_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) : Bw3Of S N cw β C₁ C₂ = Bw3Of S' N cw β C₁ C₂ := by
  unfold Bw3Of; rw [X3Of_congr h, CwOf_congr h, Z3Of_congr h]

lemma BwiLOf_congr (h : S.L = S'.L) (N : ℕ) (cw C₁ C₂ B₁ : ℝ) :
    BwiLOf S N cw C₁ C₂ B₁ = BwiLOf S' N cw C₁ C₂ B₁ := by
  unfold BwiLOf; rw [BwOf_congr h, LapCoefB_congr h, alphaW_congr h]

/-! ### Nonnegativity and the inequalities -/

lemma KoutOf_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ KoutOf S N cw β C₁ C₂ := by
  unfold KoutOf
  have h1 := le_max_left 0 (bSEb S N (dsf0 S) C₁ C₂)
  have h2 := le_max_left 0 ((1 + 12 * S.L * alphaW S cw) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1b S C₁ + 1) *
    Qc S N (dsf0 S) β * PEb S N (dsf0 S) C₁ C₂))
  have hE := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
  unfold BbOf KbOf
  positivity

lemma ZIdOf_nonneg (N : ℕ) (cw β C₁ : ℝ) : 0 ≤ ZIdOf S N cw β C₁ := by
  unfold ZIdOf
  have h1 := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  have h2 := le_max_left 0 (terminalIdB S N (dsf0 S) (alphaW S cw) β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1)
  have hE := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
  unfold KtIdOf
  positivity

lemma XIdOf_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ XIdOf S N cw β C₁ C₂ := by
  unfold XIdOf
  have := KoutOf_nonneg (S := S) N cw β C₁ C₂
  have := c1_nonnegS S (3 / 16) (dsf0 S)
  have := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  positivity

lemma X3Of_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ X3Of S N cw β C₁ C₂ := by
  unfold X3Of
  have := KoutOf_nonneg (S := S) N cw β C₁ C₂
  have := c1_nonnegS S (3 / 16) (dsf0 S)
  have := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  have := le_max_left 0 (bSEb S N (dsf0 S) C₁ C₂)
  unfold BbOf
  positivity

lemma Z3Of_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ Z3Of S N cw β C₁ C₂ := by
  unfold Z3Of
  have := KoutOf_nonneg (S := S) N cw β C₁ C₂
  have := ZIdOf_nonneg (S := S) N cw β C₁
  have := three_le_Cpu S.L
  positivity

lemma BwIdOf_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ BwIdOf S N cw β C₁ C₂ :=
  add_nonneg (div_nonneg (XIdOf_nonneg N cw β C₁ C₂) (CwOf_pos S N C₁ C₂).le) (ZIdOf_nonneg N cw β C₁)

lemma Bw3Of_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ Bw3Of S N cw β C₁ C₂ :=
  add_nonneg (div_nonneg (X3Of_nonneg N cw β C₁ C₂) (CwOf_pos S N C₁ C₂).le) (Z3Of_nonneg N cw β C₁ C₂)

/-- The output constant at `S`: `B + 96L²(Ke^{8L³δ_{sf}} + 257B) = K_out/M_w`. -/
lemma Kout_eq (N : ℕ) (cw β C₁ C₂ : ℝ) :
    BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
      Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM)) =
      KoutOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM := by
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  unfold KoutOf; field_simp

lemma hPosId_of (N : ℕ) (cw β C₁ C₂ : ℝ) :
    (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
      Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM))) *
      (S.toContSeq.c1 (3 / 16) (dsf0 S) * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) ≤
      BwIdOf S N cw β C₁ C₂ * (CwOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM) := by
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hC := CwOf_pos S N C₁ C₂
  have hZ := ZIdOf_nonneg (S := S) N cw β C₁
  rw [Kout_eq]
  have e1 : KoutOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
      (S.toContSeq.c1 (3 / 16) (dsf0 S) * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) =
      XIdOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM := by
    unfold XIdOf; field_simp
  have e2 : BwIdOf S N cw β C₁ C₂ * (CwOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM) =
      (XIdOf S N cw β C₁ C₂ + ZIdOf S N cw β C₁ * CwOf S N C₁ C₂) / (S.L : ℝ) ^ S.mM := by
    unfold BwIdOf; field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (by nlinarith) hM.le

lemma hPos3_of (N : ℕ) (cw β C₁ C₂ : ℝ) :
    (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
      Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM))) *
      (S.toContSeq.c1 (3 / 16) (dsf0 S) * ((1 + BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2)) ≤
      Bw3Of S N cw β C₁ C₂ * (CwOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by linarith) _
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hC := CwOf_pos S N C₁ C₂
  have hZ := Z3Of_nonneg (S := S) N cw β C₁ C₂
  have hK := KoutOf_nonneg (S := S) N cw β C₁ C₂
  have hc := c1_nonnegS S (3 / 16) (dsf0 S)
  have hb := le_max_left 0 (bSEb S N (dsf0 S) C₁ C₂)
  have hv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  rw [Kout_eq]
  have hBb : BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM ≤ BbOf S N C₁ C₂ := div_le_self hb hM1
  have h1 : KoutOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
      (S.toContSeq.c1 (3 / 16) (dsf0 S) * ((1 + BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2)) ≤
      X3Of S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM := by
    unfold X3Of
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hM.le
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc) hK
    have : 0 ≤ (S.L : ℝ) ^ 2 := by positivity
    nlinarith
  have e2 : Bw3Of S N cw β C₁ C₂ * (CwOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM) =
      (X3Of S N cw β C₁ C₂ + Z3Of S N cw β C₁ C₂ * CwOf S N C₁ C₂) / (S.L : ℝ) ^ S.mM := by
    unfold Bw3Of; field_simp
  rw [e2]
  refine h1.trans (div_le_div_of_nonneg_right (by nlinarith) hM.le)

lemma hZero3_of (N : ℕ) (cw β C₁ C₂ : ℝ) :
    (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) +
      ((BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
        Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM))) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (KtIdOf S N cw β C₁ * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L) ≤ Bw3Of S N cw β C₁ C₂ := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by linarith) _
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hK := KoutOf_nonneg (S := S) N cw β C₁ C₂
  have hX := div_nonneg (X3Of_nonneg (S := S) N cw β C₁ C₂) (CwOf_pos S N C₁ C₂).le
  have hCpu : (0 : ℝ) ≤ Cpu S.L := by have := three_le_Cpu S.L; linarith
  rw [Kout_eq]
  have h1 : 6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM ≤ 6 * Cpu S.L * (S.L : ℝ) ^ 5 :=
    div_le_self (by positivity) hM1
  have h2 : KoutOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM ≤ KoutOf S N cw β C₁ C₂ := div_le_self hK hM1
  have h3 : KoutOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM * S.L ≤ KoutOf S N cw β C₁ C₂ * S.L :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  unfold Bw3Of Z3Of
  change _ ≤ _ + (2 + 48 * Cpu S.L * (S.L : ℝ) ^ 5 + (KoutOf S N cw β C₁ C₂ * S.L + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
      Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
    (KtIdOf S N cw β C₁ * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
      257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
        Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L))
  linarith

lemma ZIdOf_le_BwId (N : ℕ) (cw β C₁ C₂ : ℝ) : ZIdOf S N cw β C₁ ≤ BwIdOf S N cw β C₁ C₂ := by
  unfold BwIdOf
  have := div_nonneg (XIdOf_nonneg (S := S) N cw β C₁ C₂) (CwOf_pos S N C₁ C₂).le
  linarith

/-- The sums over `𝐁` at a rate at least `3δ_{sf}/16`. -/
lemma hsum_316 (hRM : S.toContSeq.r1 (3 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {r : ℝ}
    (hr : 3 / 16 * dsf0 S ≤ r) (x : Bp S) :
    ∑ z : Bp S, Real.exp (-(r * S.dF x.1 z.1)) ≤ S.toContSeq.c1 (3 / 16) (dsf0 S) := by
  refine le_trans (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
    hr (S.dF_nonneg x.1 z.1)))) ?_
  rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(3 / 16 * dsf0 S * S.dF x.1 z)))]
  exact S.summation_fine (by norm_num) (dsf0_pos S) hRM x.2

end CoreLean.WalkFamilies
