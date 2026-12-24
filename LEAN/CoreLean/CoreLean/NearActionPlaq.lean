module

public import CoreLean.HessianExpansion
public import CoreLean.AverageHolo

@[expose] public section

/-! # The plaquettes of `e^{iaA}` and the summands of the action

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "The action terms": "the logarithm `Y_p` of the
holonomy of a plaquette with a corner in `X_z` is at most `Cα₂(a₀/a_j)²`, the sum of the four exponents being
`a₀²(∂𝐀)_p` and the rest of the second order, so that `|1 − tr cos Y_p| ⩽ Cα₂²(a₀/a_j)⁴`".

We bound the summand directly, without the logarithm: `1 − tr Re W = −½tr((W − 1)²W⁻¹)` (`one_sub_ntr_reW`), so that
`|1 − tr Re W| ⩽ ½|W − 1|²|W⁻¹|` (`norm_one_sub_ntr_reW_le`); the plaquettes of `e^{iaA}` are bounded by
`plaq_move_one_expansion`.
* `one_sub_ntr_reW`, `norm_one_sub_ntr_reW_le`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`1 − tr Re W = −½tr((W − 1)²W⁻¹)`.** -/
lemma one_sub_ntr_reW (W : GLN) :
    1 - ntr (reW W) = -(1 / 2 : ℂ) * ntr (((W : Mat) - 1) ^ 2 * ((W⁻¹ : GLN) : Mat)) := by
  have hWW : (W : Mat) * ((W⁻¹ : GLN) : Mat) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : ((W : Mat) - 1) ^ 2 * ((W⁻¹ : GLN) : Mat) = (W : Mat) + ((W⁻¹ : GLN) : Mat) - 2 • (1 : Mat) := by
    calc ((W : Mat) - 1) ^ 2 * ((W⁻¹ : GLN) : Mat) = (W : Mat) * ((W : Mat) * ((W⁻¹ : GLN) : Mat)) -
          2 • ((W : Mat) * ((W⁻¹ : GLN) : Mat)) + ((W⁻¹ : GLN) : Mat) := by noncomm_ring
      _ = _ := by rw [hWW, mul_one]; abel
  rw [e, reW]
  unfold ntr
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [smul_eq_mul, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **`|1 − tr Re W| ⩽ ½|W − 1|²|W⁻¹|`.** -/
lemma norm_one_sub_ntr_reW_le (W : GLN) :
    ‖1 - ntr (reW W)‖ ≤ 1 / 2 * (‖(W : Mat) - 1‖ ^ 2 * ‖((W⁻¹ : GLN) : Mat)‖) := by
  rw [one_sub_ntr_reW, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ((norm_ntr_le_opNorm _).trans ?_) (by norm_num)
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ 2) (norm_nonneg _))

end CoreLean

end
