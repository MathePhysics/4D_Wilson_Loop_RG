module

public import CoreLean.RetainedComplexCurrentPlaquetteDifference
public import CoreLean.SpaceStability
public import CoreLean.CubeGaugeArith

@[expose] public section

/-! The local variation of the two factors in the curvature pairing. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
  BlockFormDirichlet LayerBump PairConcrete CubeGaugeArith RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The forward difference of one bump, with the reference transport in
the bump and the moved transport in the difference. -/
def complexCurrent_test_gradient (U V : Cfg) (c : LBond S) (i κ : Fin 4) (x : Fine) (Z : Mat) : Mat :=
  Dfw (aC S) V κ (singleBump S U c Z i) x

/-- Changing the link in the forward difference changes only the local
adjoint action on the reference test. -/
theorem complexCurrent_test_gradient_sub_le (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (A A' : Form) (c : LBond S) (i κ : Fin 4) (x : Fine) (Z : Mat)
    (hA : a0 S * ‖A κ x‖ ≤ 1 / 32) (hA' : a0 S * ‖A' κ x‖ ≤ 1 / 32) :
    hs (complexCurrent_test_gradient S U (AverageHolo.moveC U (aC S • A')) c i κ x Z -
      complexCurrent_test_gradient S U (AverageHolo.moveC U (aC S • A)) c i κ x Z) ≤
      8 * 1280 * ‖(A' - A) κ x‖ * ‖Z‖ := by
  let z := x + unit _ κ
  let B := singleBump S U c Z i
  let T := Ad (U κ x) (B z)
  have hB : ‖B z‖ ≤ 1280 * ‖Z‖ := by
    change ‖(coefficient S c i z : ℂ) • Ad (U.hol (transportPath S c z)) Z‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      SupportCont.opNorm_Ad_unitary (G.unitary _ (hU.hol_mem _))]
    exact mul_le_mul_of_nonneg_right ((coefficient_le S c i z).trans (by norm_num)) (norm_nonneg _)
  have hT : ‖T‖ ≤ 1280 * ‖Z‖ := by
    dsimp only [T]
    rwa [SupportCont.opNorm_Ad_unitary (G.unitary _ (hU κ x))]
  have hEq (C : Form) :
      complexCurrent_test_gradient S U (AverageHolo.moveC U (aC S • C)) c i κ x Z =
      complexCurrent_test_gradient S U U c i κ x Z + SpaceStability.efun (a0 S) (C κ x) T := by
    change Dfw (aC S) (AverageHolo.moveC U (aC S • C)) κ B x =
      Dfw (aC S) U κ B x + _
    simp only [Dfw, AverageHolo.moveC, Pi.smul_apply, Ad_mul, SpaceStability.efun, aC, Complex.coe_smul,
      ← Complex.ofReal_inv, ← smul_add, T, z]
    congr 1
    abel
  rw [hEq A', hEq A, add_sub_add_left_eq_sub]
  refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
  have h := SpaceStability.efun_lipschitz (a0_pos S) hA hA' T T
  rw [sub_self, norm_zero, mul_zero, zero_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_)
  change 8 * ‖(A' - A) κ x‖ * (1280 * ‖Z‖) = _
  ring

private theorem complexCurrent_invNorm_le (W : GLN) (hW : ‖(W : Mat) - 1‖ ≤ 1 / 2) :
    ‖((W⁻¹ : GLN) : Mat)‖ ≤ 2 := by
  have h := (norm_inv_sub_one_le (W : Mat) hW).2.1
  rwa [Ring.inverse_unit] at h

/-- The imaginary part has a Lipschitz bound on the plaquette chart. -/
theorem complexCurrent_imW_sub_le (V W : GLN)
    (hV : ‖(V : Mat) - 1‖ ≤ 1 / 2) (hW : ‖(W : Mat) - 1‖ ≤ 1 / 2) :
    ‖imW V - imW W‖ ≤ 5 / 2 * ‖(V : Mat) - (W : Mat)‖ := by
  have hVi := complexCurrent_invNorm_le V hV
  have hWi := complexCurrent_invNorm_le W hW
  have he : ((V⁻¹ : GLN) : Mat) - ((W⁻¹ : GLN) : Mat) =
      ((V⁻¹ : GLN) : Mat) * ((W : Mat) - (V : Mat)) * ((W⁻¹ : GLN) : Mat) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
      Units.inv_mul, Matrix.one_mul]
  have hi : ‖((V⁻¹ : GLN) : Mat) - ((W⁻¹ : GLN) : Mat)‖ ≤ 4 * ‖(V : Mat) - (W : Mat)‖ := by
    rw [he]
    calc
      _ ≤ ‖((V⁻¹ : GLN) : Mat)‖ * ‖(W : Mat) - (V : Mat)‖ * ‖((W⁻¹ : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * ‖(W : Mat) - (V : Mat)‖ * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hVi (norm_nonneg _)) hWi (norm_nonneg _) (by positivity)
      _ = _ := by rw [norm_sub_rev]; ring
  have h : imW V - imW W = (1 / (2 * Complex.I) : ℂ) •
      (((V : Mat) - (W : Mat)) - (((V⁻¹ : GLN) : Mat) - ((W⁻¹ : GLN) : Mat))) := by
    unfold imW
    module
  rw [h, norm_smul, norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
  linarith only [hi]

/-- The physical curvature difference reads only the difference of its
two plaquettes and retains its inverse square fine-spacing factor. -/
theorem complexCurrent_curv_sub_le (hG : G.LieInput) (V W : Cfg)
    (μ ν : Fin 4) (x : Fine)
    (hV : ‖(plaq V μ ν x : Mat) - 1‖ ≤ 1 / 2)
    (hW : ‖(plaq W μ ν x : Mat) - 1‖ ≤ 1 / 2) :
    hs (curv (aC S) hG V μ ν x - curv (aC S) hG W μ ν x) ≤
      (5 / 2) * ((a0 S)⁻¹)^2 * ‖(plaq V μ ν x : Mat) - (plaq W μ ν x : Mat)‖ := by
  simp only [curv]
  rw [← smul_sub]
  change hs (((aC S)^2)⁻¹ •
    (piL hG (imW (plaq V μ ν x)) - piL hG (imW (plaq W μ ν x)))) ≤ _
  rw [← map_sub, RegularAverages.hs_smul, norm_inv, norm_pow, aC, Complex.norm_real,
    Real.norm_of_nonneg (a0_pos S).le, ← inv_pow]
  exact (mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans
    ((hs_le_opNorm (NeZero.pos N) _).trans (complexCurrent_imW_sub_le _ _ hV hW))) (by positivity)).trans_eq
    (by ring)

end

end CoreLean.RetainedVariational
