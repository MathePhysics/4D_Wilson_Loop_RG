module

public import CoreLean.NearActionTerm
public import CoreLean.NearStep7

@[expose] public section

/-! # The bound of an action term at a field

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "The action terms": "If `a_j‖𝐀‖` and `a_j²‖∇_id𝐀‖` are
at most `α₂ ⩽ 1` near `X_z`, … `|1 − tr cos Y_p| ⩽ Cα₂²(a₀/a_j)⁴`; with the `6(2a_j/a₀)⁴` plaquettes, `|G_z(𝐀)| ⩽ Cα₂²`."

For a plaquette `p = p_{μν}(x)` of `e^{ia𝐀}` whose four bonds carry values of norm at most `M` and whose two differences
`𝐀_ν(x + e_μ) − 𝐀_ν(x)`, `𝐀_μ(x + e_ν) − 𝐀_μ(x)` have norm at most `|a|G`, `|W − 1| ⩽ 2|a|²G + (4|a|M)²` (`plaq_move_le`,
from `plaq_move_one_expansion`). If `|W − 1| ⩽ ½`, then `|W⁻¹| ⩽ 2` (`norm_inv_le_two`) and `|1 − tr Re W| ⩽ |W − 1|²`
(`one_sub_ntr_reW_le_sq`). Summing over the sites where `h ≠ 0`, `|A(h, e^{ia𝐀})| ⩽ 16#{h ≠ 0}(2|a|²G + (4|a|M)²)²`
(`actionW_moveC_le`).
* `norm_inv_le_two`, `one_sub_ntr_reW_le_sq`, `plaq_move_le`, `actionW_moveC_le`. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N m : ℕ} [NeZero N] [NeZero m]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`|W − 1| ⩽ ½` gives `|W⁻¹| ⩽ 2`.** -/
lemma norm_inv_le_two {W : GLN} (h : ‖(W : Mat) - 1‖ ≤ 1 / 2) : ‖((W⁻¹ : GLN) : Mat)‖ ≤ 2 := by
  have hWW : (W : Mat) * ((W⁻¹ : GLN) : Mat) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : ((W⁻¹ : GLN) : Mat) = 1 - ((W : Mat) - 1) * ((W⁻¹ : GLN) : Mat) := by
    rw [sub_mul, hWW, one_mul]; abel
  have h1 : ‖((W⁻¹ : GLN) : Mat)‖ ≤ 1 + 1 / 2 * ‖((W⁻¹ : GLN) : Mat)‖ := by
    calc ‖((W⁻¹ : GLN) : Mat)‖ = ‖1 - ((W : Mat) - 1) * ((W⁻¹ : GLN) : Mat)‖ := by rw [← e]
      _ ≤ ‖(1 : Mat)‖ + ‖((W : Mat) - 1) * ((W⁻¹ : GLN) : Mat)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 2 * ‖((W⁻¹ : GLN) : Mat)‖ := by
          rw [norm_one]
          exact add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  linarith

/-- **`|1 − tr Re W| ⩽ |W − 1|²`** for `|W − 1| ⩽ ½`. -/
lemma one_sub_ntr_reW_le_sq {W : GLN} (h : ‖(W : Mat) - 1‖ ≤ 1 / 2) :
    ‖1 - ntr (reW W)‖ ≤ ‖(W : Mat) - 1‖ ^ 2 := by
  refine (norm_one_sub_ntr_reW_le W).trans ?_
  have := norm_inv_le_two h
  nlinarith [sq_nonneg ‖(W : Mat) - 1‖]

omit [NeZero N] in
/-- **The plaquette of `e^{ia𝐀}`.** -/
lemma plaq_move_le (a : ℂ) (A : Form1 N m) (μ ν : Fin 4) (x : Site m) {M G : ℝ}
    (h1 : ‖A μ x‖ ≤ M) (h2 : ‖A ν (x + unit m μ)‖ ≤ M) (h3 : ‖A μ (x + unit m ν)‖ ≤ M) (h4 : ‖A ν x‖ ≤ M)
    (hd1 : ‖A ν (x + unit m μ) - A ν x‖ ≤ ‖a‖ * G) (hd2 : ‖A μ (x + unit m ν) - A μ x‖ ≤ ‖a‖ * G)
    (hs : ‖a‖ * (4 * M) ≤ 1) :
    ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x : GLN) : Mat) - 1‖ ≤
      2 * ‖a‖ ^ 2 * G + (‖a‖ * (4 * M)) ^ 2 := by
  have ha := norm_nonneg a
  have hsum : ‖a‖ * (‖A μ x‖ + ‖A ν (x + unit m μ)‖ + ‖A μ (x + unit m ν)‖ + ‖A ν x‖) ≤ ‖a‖ * (4 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hexp := RetainedSmallField.plaq_move_one_expansion a A μ ν x (hsum.trans hs)
  have hlin : ‖RetainedSmallField.plaqLin a A μ ν x‖ ≤ 2 * ‖a‖ ^ 2 * G := by
    unfold RetainedSmallField.plaqLin
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
    have e : A μ x + A ν (x + unit m μ) - A μ (x + unit m ν) - A ν x =
        (A ν (x + unit m μ) - A ν x) - (A μ (x + unit m ν) - A μ x) := by abel
    rw [e]
    have := norm_sub_le (A ν (x + unit m μ) - A ν x) (A μ (x + unit m ν) - A μ x)
    nlinarith
  have hsq : (‖a‖ * (‖A μ x‖ + ‖A ν (x + unit m μ)‖ + ‖A μ (x + unit m ν)‖ + ‖A ν x‖)) ^ 2 ≤
      (‖a‖ * (4 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
  calc ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x : GLN) : Mat) - 1‖
      ≤ ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x : GLN) : Mat) - 1 -
          RetainedSmallField.plaqLin a A μ ν x‖ + ‖RetainedSmallField.plaqLin a A μ ν x‖ := by
        have := norm_add_le (((plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x : GLN) : Mat) - 1 -
          RetainedSmallField.plaqLin a A μ ν x) (RetainedSmallField.plaqLin a A μ ν x)
        rwa [sub_add_cancel] at this
    _ ≤ 2 * ‖a‖ ^ 2 * G + (‖a‖ * (4 * M)) ^ 2 := by linarith

/-- **The bound of `A(h, e^{ia𝐀})`.** -/
lemma actionW_moveC_le (a : ℂ) (h : Site m → ℝ) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) (A : Form1 N m) {M G : ℝ}
    (hb : ∀ x, h x ≠ 0 → ∀ μ ν : Fin 4, ‖A μ x‖ ≤ M ∧ ‖A ν (x + unit m μ)‖ ≤ M ∧ ‖A μ (x + unit m ν)‖ ≤ M ∧
      ‖A ν x‖ ≤ M ∧ ‖A ν (x + unit m μ) - A ν x‖ ≤ ‖a‖ * G ∧ ‖A μ (x + unit m ν) - A μ x‖ ≤ ‖a‖ * G)
    (hs : ‖a‖ * (4 * M) ≤ 1) (hsmall : 2 * ‖a‖ ^ 2 * G + (‖a‖ * (4 * M)) ^ 2 ≤ 1 / 2) :
    ‖actionW h (AverageHolo.moveC RelativeAverage.oneC (a • A))‖ ≤
      16 * (Finset.univ.filter fun x : Site m => h x ≠ 0).card * (2 * ‖a‖ ^ 2 * G + (‖a‖ * (4 * M)) ^ 2) ^ 2 := by
  classical
  set E := 2 * ‖a‖ ^ 2 * G + (‖a‖ * (4 * M)) ^ 2 with hE
  have hterm : ∀ x μ ν, ‖(if μ < ν then (h x : ℂ) * actionTerm (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x
      else 0)‖ ≤ if h x ≠ 0 then E ^ 2 else 0 := fun x μ ν => by
    by_cases hx : h x = 0
    · simp [hx]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      split_ifs
      · obtain ⟨b1, b2, b3, b4, d1, d2⟩ := hb x hx μ ν
        have hW := plaq_move_le a A μ ν x b1 b2 b3 b4 d1 d2 hs
        have hW' : ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x : GLN) : Mat) - 1‖ ≤ 1 / 2 :=
          hW.trans hsmall
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh0 x)]
        have ht := one_sub_ntr_reW_le_sq hW'
        unfold actionTerm
        have hE0 : 0 ≤ ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x : GLN) : Mat) - 1‖ :=
          norm_nonneg _
        calc h x * ‖1 - ntr (reW (plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x))‖
            ≤ 1 * ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x : GLN) : Mat) - 1‖ ^ 2 :=
              mul_le_mul (hh1 x) ht (norm_nonneg _) zero_le_one
          _ ≤ E ^ 2 := by rw [one_mul]; exact pow_le_pow_left₀ hE0 hW 2
      · simp; positivity
  unfold actionW
  calc ‖∑ x : Site m, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (if μ < ν then (h x : ℂ) * actionTerm (AverageHolo.moveC RelativeAverage.oneC (a • A)) μ ν x else 0)‖
      ≤ ∑ x : Site m, ∑ μ : Fin 4, ∑ ν : Fin 4, (if h x ≠ 0 then E ^ 2 else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hterm x μ ν)))
    _ = 16 * (Finset.univ.filter fun x : Site m => h x ≠ 0).card * E ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        have e : ∀ x : Site m, (4 • 4 • (if h x ≠ 0 then E ^ 2 else 0) : ℝ) =
            16 * (if h x ≠ 0 then E ^ 2 else 0) := fun x => by
          rw [smul_smul, nsmul_eq_mul]; norm_num
        rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        ring

end CoreLean

end
