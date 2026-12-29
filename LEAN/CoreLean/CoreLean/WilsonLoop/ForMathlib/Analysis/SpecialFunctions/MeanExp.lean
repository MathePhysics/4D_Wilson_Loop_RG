module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The mean of exponentials with small imaginary parts — `lem:box-mean`

For a finite nonempty family of complex numbers `I_i` with `‖I_i‖ ≤ C` and `|Im I_i| ≤ π/3`, the
mean `w = 𝔼_i e^{I_i}` (`Finset.expect`) lies in the right half plane, `Re w ≥ e^{-C}/2`, and
its principal logarithm satisfies `‖log w‖ ≤ C + 3`.  Each term has
`Re e^{I_i} = e^{Re I_i} cos(Im I_i) ≥ e^{-C}/2`, and `|w| ≤ e^C`; so `log |w| ∈ [-C - log 2, C]`
and `|arg w| ≤ π/2`.  For exponents which depend holomorphically on a parameter, the logarithm of
the mean is then holomorphic.

This is the lemma `lem:box-mean` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), where
the family is indexed by the `384` isometries of `ℝ⁴` which permute and reflect the coordinates.

## Main statements

* `Complex.exp_neg_div_two_le_re_mean_exp`: `Re w ≥ e^{-C}/2`.
* `Complex.norm_log_mean_exp_le`: `‖log w‖ ≤ C + 3`.
* `Complex.re_mean_exp_pos`, `Complex.im_mean_exp_eq_zero`: the mean is in the right half plane,
  and it is real at real exponents.
* `Complex.differentiableOn_log_mean_exp`: the logarithm of the mean of holomorphic exponents is
  holomorphic.

## References

* Core, `lem:box-mean`.
-/

@[expose] public section

open Finset

open scoped BigOperators

namespace Complex

variable {ι : Type*} [Fintype ι] [Nonempty ι] {I : ι → ℂ} {C : ℝ}

/-- **`lem:box-mean`, the real part** (Core): if `‖I_i‖ ≤ C` and `|Im I_i| ≤ π/3`, the mean of
the `e^{I_i}` has the real part at least `e^{-C}/2`. -/
theorem exp_neg_div_two_le_re_mean_exp (hI : ∀ i, ‖I i‖ ≤ C)
    (him : ∀ i, |(I i).im| ≤ Real.pi / 3) :
    Real.exp (-C) / 2 ≤ (𝔼 i, exp (I i)).re := by
  have hterm (i : ι) : Real.exp (-C) / 2 ≤ (exp (I i)).re := by
    rw [exp_re]
    have hre : -C ≤ (I i).re := neg_le_of_abs_le ((abs_re_le_norm _).trans (hI i))
    have hcos : 1 / 2 ≤ Real.cos (I i).im := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (him i)
    calc Real.exp (-C) / 2 = Real.exp (-C) * (1 / 2) := by ring
      _ ≤ Real.exp (I i).re * Real.cos (I i).im :=
        mul_le_mul (Real.exp_le_exp.2 hre) hcos (by norm_num) (Real.exp_pos _).le
  rw [re_expect]
  exact le_expect univ_nonempty fun i _ ↦ hterm i

/-- The mean of the `e^{I_i}` has the norm at most `e^C` if `‖I_i‖ ≤ C`. -/
theorem norm_mean_exp_le (hI : ∀ i, ‖I i‖ ≤ C) : ‖𝔼 i, exp (I i)‖ ≤ Real.exp C := by
  refine RCLike.norm_expect_le (K := ℂ) |>.trans ?_
  calc 𝔼 i, ‖exp (I i)‖ ≤ 𝔼 _i : ι, Real.exp C := expect_le_expect fun i _ ↦ by
        rw [norm_exp]
        exact Real.exp_le_exp.2 ((re_le_norm _).trans (hI i))
    _ = Real.exp C := Fintype.expect_const _

/-- **`lem:box-mean`, the logarithm** (Core): if `‖I_i‖ ≤ C` and `|Im I_i| ≤ π/3`, the principal
logarithm of the mean of the `e^{I_i}` satisfies `‖log w‖ ≤ C + 3`. -/
theorem norm_log_mean_exp_le (hI : ∀ i, ‖I i‖ ≤ C) (him : ∀ i, |(I i).im| ≤ Real.pi / 3) :
    ‖log (𝔼 i, exp (I i))‖ ≤ C + 3 := by
  set w := 𝔼 i, exp (I i)
  have hwre : Real.exp (-C) / 2 ≤ w.re := exp_neg_div_two_le_re_mean_exp hI him
  have hpos : 0 < w.re := (by positivity : 0 < Real.exp (-C) / 2).trans_le hwre
  have hwpos : 0 < ‖w‖ := hpos.trans_le (re_le_norm w)
  -- the real part of the logarithm, `log |w|`, lies in `[-C - log 2, C]`
  have hlog : |Real.log ‖w‖| ≤ C + Real.log 2 := by
    have hC : 0 ≤ C := (norm_nonneg _).trans (hI (Classical.arbitrary ι))
    have hup : Real.log ‖w‖ ≤ C := by
      simpa using Real.log_le_log hwpos (norm_mean_exp_le hI)
    have hlow : -C - Real.log 2 ≤ Real.log ‖w‖ := by
      have := Real.log_le_log (by positivity) (hwre.trans (re_le_norm w))
      rwa [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at this
    exact abs_le.2 ⟨by linarith, by linarith [Real.log_pos one_lt_two]⟩
  -- the imaginary part, `arg w`, lies in `[-π/2, π/2]`
  have harg : |arg w| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 hpos.le
  calc ‖log w‖ ≤ |(log w).re| + |(log w).im| := norm_le_abs_re_add_abs_im _
    _ ≤ C + Real.log 2 + Real.pi / 2 := by
        rw [log_re, log_im]
        exact add_le_add hlog harg
    _ ≤ C + 3 := by linarith [Real.log_two_lt_d9, Real.pi_lt_d2]

/-- The mean of the `e^{I_i}` lies in the right half plane if `|Im I_i| ≤ π/3`. -/
theorem re_mean_exp_pos (him : ∀ i, |(I i).im| ≤ Real.pi / 3) : 0 < (𝔼 i, exp (I i)).re :=
  (by positivity : 0 < Real.exp (-∑ i, ‖I i‖) / 2).trans_le
    (exp_neg_div_two_le_re_mean_exp
      (fun i ↦ single_le_sum (fun j _ ↦ norm_nonneg (I j)) (mem_univ i)) him)

omit [Nonempty ι] in
/-- **`lem:box-mean` at real fields** (Core): the mean of the `e^{I_i}` is real at real
exponents. -/
theorem im_mean_exp_eq_zero (hI : ∀ i, (I i).im = 0) : (𝔼 i, exp (I i)).im = 0 := by
  simp [im_expect, exp_im, hI]

/-- **`lem:box-mean`, holomorphy** (Core): if the exponents `I_i` are holomorphic on a set `U` of
a complex normed space and `|Im I_i| ≤ π/3` there, the principal logarithm of the mean of the
`e^{I_i}` is holomorphic on `U`. -/
theorem differentiableOn_log_mean_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : ι → E → ℂ} {U : Set E} (hd : ∀ i, DifferentiableOn ℂ (I i) U)
    (him : ∀ z ∈ U, ∀ i, |(I i z).im| ≤ Real.pi / 3) :
    DifferentiableOn ℂ (fun z ↦ log (𝔼 i, exp (I i z))) U := by
  refine DifferentiableOn.clog ?_ fun z hz ↦ Or.inl (re_mean_exp_pos (him z hz))
  simp_rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  exact (DifferentiableOn.fun_sum fun i _ ↦ (hd i).cexp).mul_const _

end Complex
