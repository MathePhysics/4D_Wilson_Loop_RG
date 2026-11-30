/-
The transports along the bonds at `𝐔 = e^{iA''}U₀` (BALABAN_CORE.tex, `lem:transports`, used in `eq:domain-difference-values`):
for `U₀` unitary and `|A''| ≤ ¼`, `|Ad_{𝐔(x, x + e_μ)}^{±1}Z| ≤ e^{2|A''|}|Z| ≤ 2|Z|`.

* `norm_Ad_le`, `Ad_bond_le`.
-/
import CoreLean.WalkTransLoc

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `|Ad_WZ| ≤ |W||Z||W⁻¹|`. -/
lemma norm_Ad_le (W : GLN) (Z : Mat) : ‖Ad W Z‖ ≤ ‖(W : Mat)‖ * ‖Z‖ * ‖((W⁻¹ : GLN) : Mat)‖ := by
  unfold Ad
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- `|e^{iA}| ≤ e^{|A|}`. -/
lemma norm_expU_le (A : Mat) : ‖((expU (Complex.I • A) : GLN) : Mat)‖ ≤ Real.exp ‖A‖ := by
  rw [expU_val]
  refine (norm_exp_le_of_one opNorm_one_le _).trans (le_of_eq ?_)
  rw [norm_smul, Complex.norm_I, one_mul]

/-- **The transports along the bonds**: `|Ad_{e^{iA}U₀}^{±1}Z| ≤ 2|Z|` for `U₀` unitary and `|A| ≤ ¼`. -/
lemma Ad_bond_le {U0 : GLN} (hU0 : (U0 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {A : Mat} (hA : ‖A‖ ≤ 1 / 4)
    (Z : Mat) :
    ‖Ad (expU (Complex.I • A) * U0) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (expU (Complex.I • A) * U0)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  have hinv : (expU (Complex.I • A))⁻¹ = expU (Complex.I • (-A)) := by rw [expU_inv, smul_neg]
  have h1 := norm_expU_le A
  have h2 : ‖((expU (Complex.I • A))⁻¹ : GLN).val‖ ≤ Real.exp ‖A‖ := by
    rw [hinv]; exact (norm_expU_le (-A)).trans (le_of_eq (by rw [norm_neg]))
  have hE : Real.exp ‖A‖ * Real.exp ‖A‖ ≤ 2 := by
    rw [← Real.exp_add]
    have hh : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he := Real.exp_one_lt_d9
    have hp := Real.exp_pos (1 / 2)
    have hm : Real.exp (‖A‖ + ‖A‖) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have : Real.exp (1 / 2) < 2 := by nlinarith
    linarith
  have hb : ∀ Y : Mat, ‖Ad (expU (Complex.I • A)) Y‖ ≤ 2 * ‖Y‖ ∧ ‖Ad (expU (Complex.I • A))⁻¹ Y‖ ≤ 2 * ‖Y‖ := by
    intro Y
    have hY := norm_nonneg Y
    have he0 := Real.exp_pos ‖A‖
    constructor
    · refine (norm_Ad_le _ Y).trans ?_
      calc ‖((expU (Complex.I • A) : GLN) : Mat)‖ * ‖Y‖ * ‖(((expU (Complex.I • A))⁻¹ : GLN) : Mat)‖
          ≤ Real.exp ‖A‖ * ‖Y‖ * Real.exp ‖A‖ := by gcongr
        _ = Real.exp ‖A‖ * Real.exp ‖A‖ * ‖Y‖ := by ring
        _ ≤ 2 * ‖Y‖ := mul_le_mul_of_nonneg_right hE hY
    · refine (norm_Ad_le _ Y).trans ?_
      rw [inv_inv]
      calc ‖(((expU (Complex.I • A))⁻¹ : GLN) : Mat)‖ * ‖Y‖ * ‖((expU (Complex.I • A) : GLN) : Mat)‖
          ≤ Real.exp ‖A‖ * ‖Y‖ * Real.exp ‖A‖ := by gcongr
        _ = Real.exp ‖A‖ * Real.exp ‖A‖ * ‖Y‖ := by ring
        _ ≤ 2 * ‖Y‖ := mul_le_mul_of_nonneg_right hE hY
  constructor
  · rw [Ad_mul]
    exact ((hb (Ad U0 Z)).1).trans (le_of_eq (by rw [SupportCont.opNorm_Ad_unitary hU0]))
  · rw [mul_inv_rev, Ad_mul]
    refine (le_of_eq (SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv hU0) _)).trans ?_
    exact (hb Z).2

end WalkLocal
end CoreLean

end
