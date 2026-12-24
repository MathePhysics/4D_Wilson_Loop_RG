/-
`prop:pair-operators` of BALABAN_CORE.tex, the constants of (iii) and the number `B_b`, in abstract form:

* `H_bound` ("`H = G_πQ^*(QG_πQ^*)^{-1}` satisfies `‖Hν‖_ϖ ≤ C_H‖ϖν‖_{∞,(-1)}` with `C_H ≔ 32NC_QE_QB_gC_inv`"): from
  `‖G_πf‖_ϖ ≤ 2B_g‖ϖf‖_{∞,(-3)}`, `‖ϖQ^*ν‖ ≤ 16NC_QE_Q‖ϖν‖`, `‖ϖ𝒴^{-1}ν‖_{∞,(-3)} ≤ C_inv‖ϖν‖_{∞,(-1)}`;
* `HT_bound` ("`‖H^T𝐉‖_{∞,(-3)} ≤ C_mγ` with `C_m ≔ 4E_QB_gC_inv`"): `H^T𝐉 = 𝒴^{-1}QG_π𝐉` with `‖QG_π𝐉‖ ≤ 2E_Q·2B_gγ`;
* `Bb_def`, `Bb_ge`: `B_b` the largest of `2√Nγ_b^{-1}`, `C_inv`, `C_H`, `2C_m`, `C_Δ^{(2)}`, `2(C_𝒦 + C₂)B_g`.
-/
module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.MinMax

@[expose] public section

noncomputable section

namespace CoreLean
namespace PairOperators3

/-- **The bound of `H`.** -/
theorem H_bound {Bg N CQ EQ Cinv nν nH nQ nY : ℝ} (hBg : 0 ≤ Bg) (hN : 0 ≤ N) (hCQ : 0 ≤ CQ) (hEQ : 0 ≤ EQ)
    (h1 : nH ≤ 2 * Bg * nQ) (h2 : nQ ≤ 16 * N * CQ * EQ * nY) (h3 : nY ≤ Cinv * nν) :
    nH ≤ 32 * N * CQ * EQ * Bg * Cinv * nν := by
  have a : 0 ≤ 16 * N * CQ * EQ := by positivity
  have b := mul_le_mul_of_nonneg_left h3 a
  have c := mul_le_mul_of_nonneg_left (h2.trans (by linarith : 16 * N * CQ * EQ * nY ≤ 16 * N * CQ * EQ * (Cinv * nν)))
    (by positivity : (0 : ℝ) ≤ 2 * Bg)
  nlinarith

/-- **The bound of `H^T𝐉`.** -/
theorem HT_bound {Bg EQ Cinv γ nHT nQG : ℝ} (hCinv : 0 ≤ Cinv) (h1 : nHT ≤ Cinv * nQG) (h2 : nQG ≤ 2 * EQ * (2 * Bg * γ)) :
    nHT ≤ 4 * EQ * Bg * Cinv * γ := by
  have := mul_le_mul_of_nonneg_left h2 hCinv
  nlinarith

/-- `B_b`. -/
def Bb_def (sN γb Cinv CH Cm CΔ CK C2 Bg : ℝ) : ℝ :=
  max (2 * sN / γb) (max Cinv (max CH (max (2 * Cm) (max CΔ (2 * (CK + C2) * Bg)))))

/-- **`B_b` dominates each constant of the proof.** -/
theorem Bb_ge (sN γb Cinv CH Cm CΔ CK C2 Bg : ℝ) :
    2 * sN / γb ≤ Bb_def sN γb Cinv CH Cm CΔ CK C2 Bg ∧ Cinv ≤ Bb_def sN γb Cinv CH Cm CΔ CK C2 Bg ∧
      CH ≤ Bb_def sN γb Cinv CH Cm CΔ CK C2 Bg ∧ 2 * Cm ≤ Bb_def sN γb Cinv CH Cm CΔ CK C2 Bg ∧
      CΔ ≤ Bb_def sN γb Cinv CH Cm CΔ CK C2 Bg ∧ 2 * (CK + C2) * Bg ≤ Bb_def sN γb Cinv CH Cm CΔ CK C2 Bg := by
  unfold Bb_def
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

end PairOperators3
end CoreLean

end
