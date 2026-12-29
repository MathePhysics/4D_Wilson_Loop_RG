module

public import CoreLean.WilsonLoop.Core.ComplexGaussianCutoff
public import CoreLean.WilsonLoop.Core.ComplexSecondOrderForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.LogNearOne
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Holomorphic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The integral of the box at complex outer fields

Core `prop:box-denominator`, "The extension": the integral `𝒥` of the exponential of the exponent
`F` with the cut-offs and the Haar densities is defined for complex `F`.  If the form of the second
order of `F` has a small phase, then `|𝒥/𝒢 - 1| ≤ 1/2` with the Gaussian integral
`𝒢 = ∫ e^{-H₂(x, x)/2} dx`, whose argument is small, so that `-log 𝒢 - log(𝒥/𝒢)` is a logarithm of
`𝒥⁻¹`, holomorphic in the parameters of `F`, with an imaginary part of at most `π/3`.

## Main definitions

* `CoreLean.WilsonLoop.exponentIntegral`: `𝒥`.
* `CoreLean.WilsonLoop.exponentNegLog`: `-log 𝒢 - log(𝒥/𝒢)`.

## Main statements

* `CoreLean.WilsonLoop.IsExponentCutoff.norm_exponentIntegral_mul_root_sub_one_le`:
  `|𝒥/𝒢 - 1| ≤ 1/2`.
* `CoreLean.WilsonLoop.IsExponentCutoff.norm_exponentNegLog_le`, `abs_im_exponentNegLog_le`: the
  bounds of the logarithm.
* `CoreLean.WilsonLoop.IsExponentCutoff.exponentNegLog_eq_neg_log`: where `𝒥` is real it is
  positive, and the function is `-log 𝒥`.
* `CoreLean.WilsonLoop.differentiableOn_exponentNegLog`: it is holomorphic in the outer field.

## Implementation notes

* `𝒢⁻¹` is `ProbabilityTheory.complexGaussianRoot`, the root of `det(H₂/2π)`.
* The bound of `log |𝒢|` is that of the real form `Re H₂`: the total variation of the complex
  Gaussian (`ProbabilityTheory.norm_complexGaussianRoot_mul_integral_reForm_le`) compares `|𝒢|` with
  `∫ e^{-Re H₂/2}`.

## References

* Core, `prop:box-denominator` ("The integral", "The extension"), `lem:complex-gaussian`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {ι : Type*} [Fintype ι]

/-- **The integral `𝒥` of the box for a complex exponent `F`** (Core `prop:box-denominator`, "The
integral" and "The extension"), with cut-offs of softness `κs` and radius `c`, in the rescaled
variable. -/
def exponentIntegral (hG : G.LieInput) (F : (ι → G.lieCSubmodule hG) → ℂ) (κs g c : ℝ) : ℂ :=
  ∫ x : ι → LieSpace hG, (exponentCutoff κs g c x : ℂ) *
    Complex.exp (-F (fun b ↦ LieSpace.toLieC hG (g • x b)) / (g : ℂ) ^ 2) *
      (∏ b, haarDensity hG (g • x b) / haarDensityZero hG : ℝ)

/-- **The function `-log 𝒢 - log(𝒥/𝒢)`** (Core `prop:box-denominator`, "The extension"), a logarithm
of `𝒥⁻¹` for the exponent `F`; `𝒢⁻¹` is the root of `det(H₂/2π)`. -/
def exponentNegLog (hG : G.LieInput) (F : (ι → G.lieCSubmodule hG) → ℂ) (κs g c : ℝ) : ℂ :=
  Complex.log (complexGaussianRoot volume (complexSecondOrderForm F (LieSpace.toLieC hG))) -
    Complex.log (exponentIntegral hG F κs g c *
      complexGaussianRoot volume (complexSecondOrderForm F (LieSpace.toLieC hG)))

variable {hG : G.LieInput} {r α C_G C κ κs g c η κ₂ C_H τ : ℝ}

omit [CompactSpace G.carrier] in
/-- **The bound of `log |𝒢|`** (Core `prop:box-denominator`, "The extension"): the modulus of the
complex Gaussian integral is that of the real form `Re H₂` up to the factor `e^{1/8}`. -/
theorem IsSmallPhaseForm.abs_log_norm_root_le
    {Q : (ι → LieSpace hG) →L[ℝ] (ι → LieSpace hG) →L[ℝ] ℂ} (hQ : IsSmallPhaseForm Q κ₂ C_H τ)
    (hκ₂ : 0 < κ₂) (hτ₀ : 0 ≤ τ) (hτ : finrank ℝ (ι → LieSpace hG) * (τ / 2) ≤ 1 / 8) :
    |Real.log ‖complexGaussianRoot volume Q‖| ≤
      1 / 2 * (finrank ℝ (LieSpace hG) : ℝ) * Fintype.card ι *
        (Real.log (2 * Real.pi) + max |Real.log κ₂| |Real.log C_H|) + 1 / 8 := by
  have hp := hQ.isRePosDef hκ₂
  have h₁ := norm_complexGaussianRoot_mul_integral_reForm_le volume hQ.isSymmForm hp hτ₀
    hQ.abs_im_le
  have h₂ := abs_log_integral_exp_neg_half_pi_le (Q := Q.reForm) hκ₂ hQ.le_re hQ.re_le
  have hI := hp.posDef_reForm.integral_exp_neg_half_pos (volume : Measure (ι → LieSpace hG))
  have hρ : 0 < ‖complexGaussianRoot volume Q‖ :=
    norm_pos_iff.2 (complexGaussianRoot_ne_zero volume hp)
  have h₃ : 1 ≤ ‖complexGaussianRoot volume Q‖ * ∫ x, Real.exp (-Q.reForm x / 2) := by
    have := norm_integral_le_integral_norm (μ := (volume : Measure (ι → LieSpace hG)))
      fun x ↦ Complex.exp (-Q x x / 2)
    simp only [Complex.norm_exp, Complex.div_ofNat_re, Complex.neg_re] at this
    rw [complexGaussianRoot, norm_inv, inv_mul_eq_div]
    have h0 : 0 < ‖∫ x, Complex.exp (-Q x x / 2)‖ := by
      rwa [complexGaussianRoot, norm_inv, inv_pos] at hρ
    exact (one_le_div h0).2 this
  have h₄ := Real.log_nonneg h₃
  have h₅ := (Real.log_le_log (by positivity) h₁).trans_eq (Real.log_exp _)
  rw [Real.log_mul hρ.ne' hI.ne'] at h₄ h₅
  have := abs_le.1 h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [DecidableEq ι] {Φ Ψ : (ι → G.lieCSubmodule hG) → ℂ}

namespace IsExponentCutoff

variable (h : IsExponentCutoff hG Φ Ψ r α C_G C κ κs g c η)
include h

/-- `𝒥` is a Gaussian integral of a function near `1`. -/
theorem exponentIntegral_eq :
    exponentIntegral hG (fun B ↦ Φ B - Ψ B) κs g c = ∫ x : ι → LieSpace hG,
      Complex.exp (-complexSecondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG) x x / 2) •
        ((exponentCutoff κs g c x : ℂ) *
          Complex.exp (exponentError (fun B ↦ Φ B - Ψ B) g c x)) := by
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  refine (h.exponentCutoff_mul_cexp_mul_prod_haarDensity x).trans ?_
  rw [Complex.exp_add]
  exact mul_left_comm _ _ _

theorem measurable_cutoff_mul_cexp : Measurable fun x : ι → LieSpace hG ↦
    (exponentCutoff κs g c x : ℂ) * Complex.exp (exponentError (fun B ↦ Φ B - Ψ B) g c x) :=
  (Complex.measurable_ofReal.comp (measurable_exponentCutoff κs g c)).mul
    (Complex.measurable_exp.comp h.measurable_exponentError)

variable (hQ : IsSmallPhaseForm
    (complexSecondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG)) κ₂ C_H τ)
  (hκ₂ : 0 < κ₂) (hτ₀ : 0 ≤ τ) (hτ : finrank ℝ (ι → LieSpace hG) * (τ / 2) ≤ 1 / 8)
include hQ hκ₂ hτ

variable (htail : 2 * (finrank ℝ (LieSpace hG) : ℝ) * Fintype.card ι *
  Real.exp (-(κ₂ * (c / g) ^ 2 / (2 * N * finrank ℝ (LieSpace hG)))) ≤ 1 / 16)
include htail hτ₀

/-- **`|𝒥/𝒢 - 1| ≤ 1/2`** (Core `prop:box-denominator`, "The extension"). -/
theorem norm_exponentIntegral_mul_root_sub_one_le :
    ‖exponentIntegral hG (fun B ↦ Φ B - Ψ B) κs g c * complexGaussianRoot volume
      (complexSecondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG)) - 1‖ ≤ 1 / 2 := by
  set Q := complexSecondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG)
  have hg := h.coupling_pos
  have hc := h.cutoff_pos
  have hA : MeasurableSet {x : ι → LieSpace hG | ∀ b, ‖LieSpace.val (x b)‖ ≤ c / g} := by
    simpa only [one_smul] using measurableSet_forall_norm_val_smul_le (hG := hG) (ι := ι) 1 (c / g)
  have hγ := (LieSpace.measureReal_compl_forall_norm_val_le_gaussianOfForm_le (Q := Q.reForm)
    hκ₂ hQ.le_re (div_nonneg hc.le hg.le)).trans htail
  have h₁ := norm_complexGaussianIntegral_cutoff_mul_cexp_sub_one_le volume hQ.isSymmForm
    (hQ.isRePosDef hκ₂) hτ₀ hQ.abs_im_le (k := exponentCutoff κs g c)
    h.measurable_cutoff_mul_cexp.aestronglyMeasurable hA (exponentCutoff_mem_Icc κs g c)
    (fun x hx ↦ exponentCutoff_eq_one h.softness_pos hg hc hx) (η := 1 / 4) (by norm_num)
    fun x _ ↦ h.norm_exponentError_le x
  rw [complexGaussianIntegral_def, smul_eq_mul, mul_comm, ← h.exponentIntegral_eq] at h₁
  refine h₁.trans ?_
  have he₁ : Real.exp (1 / 4) ≤ 1.285 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have he₂ : Real.exp (finrank ℝ (ι → LieSpace hG) * (τ / 2)) ≤ 1.1335 := by
    refine (Real.exp_le_exp.2 hτ).trans (le_of_pow_le_pow_left₀ (n := 8) (by norm_num)
      (by norm_num) ?_)
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have he₀ := Real.add_one_le_exp (1 / 4 : ℝ)
  calc
    _ ≤ (1.1335 : ℝ) * (1.285 - 1 + (1.285 + 1) * (1 / 16)) := by
      gcongr
      · have : (0 : ℝ) ≤ ((volume : Measure (ι → LieSpace hG)).tilted
          fun x ↦ -Q.reForm x / 2).real {x | ∀ b, ‖LieSpace.val (x b)‖ ≤ c / g}ᶜ :=
            measureReal_nonneg
        have := Real.exp_pos (1 / 4)
        nlinarith
      · exact hγ
    _ ≤ 1 / 2 := by norm_num

/-- `e^{log 𝒢 + log(𝒥/𝒢)} = 𝒥`. -/
theorem exp_neg_exponentNegLog : Complex.exp (-exponentNegLog hG (fun B ↦ Φ B - Ψ B) κs g c) =
    exponentIntegral hG (fun B ↦ Φ B - Ψ B) κs g c := by
  have hρ := complexGaussianRoot_ne_zero volume (hQ.isRePosDef hκ₂)
  have h₁ := h.norm_exponentIntegral_mul_root_sub_one_le hQ hκ₂ hτ₀ hτ htail
  rw [exponentNegLog, neg_sub, Complex.exp_sub, Complex.exp_log hρ, Complex.exp_log,
    mul_div_cancel_right₀ _ hρ]
  intro h0
  rw [h0] at h₁
  norm_num at h₁

/-- **`|Im(log 𝒢 + log(𝒥/𝒢))| ≤ π/3`** (Core `prop:box-denominator`, "The extension"). -/
theorem abs_im_exponentNegLog_le :
    |(exponentNegLog hG (fun B ↦ Φ B - Ψ B) κs g c).im| ≤ Real.pi / 3 := by
  have h₁ := Complex.abs_arg_le_pi_div_six_of_norm_sub_one_le
    (h.norm_exponentIntegral_mul_root_sub_one_le hQ hκ₂ hτ₀ hτ htail)
  have h₂ := (abs_arg_complexGaussianRoot_le volume hQ.isSymmForm (hQ.isRePosDef hκ₂)
    hQ.abs_im_le).trans hτ
  rw [exponentNegLog, Complex.sub_im, Complex.log_im, Complex.log_im]
  exact (abs_sub _ _).trans (by linarith [Real.pi_gt_three])

/-- **The bound of the logarithm** (Core `prop:box-denominator`, "The extension"), with `D` bonds
and `d = dim 𝔤`: `|log 𝒢 + log(𝒥/𝒢)| ≤ ½ d D (log 2π + max{|log κ₂|, |log C_H|}) + 1`, as in the
real case. -/
theorem norm_exponentNegLog_le :
    ‖exponentNegLog hG (fun B ↦ Φ B - Ψ B) κs g c‖ ≤
      1 / 2 * (finrank ℝ (LieSpace hG) : ℝ) * Fintype.card ι *
        (Real.log (2 * Real.pi) + max |Real.log κ₂| |Real.log C_H|) + 1 := by
  have h₁ := h.norm_exponentIntegral_mul_root_sub_one_le hQ hκ₂ hτ₀ hτ htail
  have h₂ := (abs_arg_complexGaussianRoot_le volume hQ.isSymmForm (hQ.isRePosDef hκ₂)
    hQ.abs_im_le).trans hτ
  have h₃ := hQ.abs_log_norm_root_le hκ₂ hτ₀ hτ
  have h₄ := Complex.norm_log_one_add_half_le_self h₁
  rw [add_sub_cancel] at h₄
  have h₅ := Complex.norm_le_abs_re_add_abs_im (Complex.log (complexGaussianRoot volume
    (complexSecondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG))))
  rw [Complex.log_re, Complex.log_im] at h₅
  exact (norm_sub_le _ _).trans (by linarith)

/-- **At a real value of `𝒥`** (Core `prop:box-denominator`, "The extension"): it is positive, and
the function is `-log 𝒥`. -/
theorem exponentNegLog_eq_neg_log {J : ℝ}
    (hJ : (J : ℂ) = exponentIntegral hG (fun B ↦ Φ B - Ψ B) κs g c) :
    0 < J ∧ exponentNegLog hG (fun B ↦ Φ B - Ψ B) κs g c = (-Real.log J : ℝ) :=
  Complex.eq_neg_log_of_exp_neg_eq_ofReal
    ((h.abs_im_exponentNegLog_le hQ hκ₂ hτ₀ hτ htail).trans_lt (by linarith [Real.pi_pos]))
    ((h.exp_neg_exponentNegLog hQ hκ₂ hτ₀ hτ htail).trans hJ.symm)

end IsExponentCutoff

/-! ### Holomorphy in the outer field -/

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {Φ Ψ : W → (ι → G.lieCSubmodule hG) → ℂ} {ε ρ : ℝ}
  (hF : DifferentiableOn ℂ (Function.uncurry fun w B ↦ Φ w B - Ψ w B) (ball 0 ε ×ˢ ball 0 r))
  (hρ : ρ ≤ ε)
  (h : ∀ w, ‖w‖ < ρ → IsExponentCutoff hG (Φ w) (Ψ w) r α C_G C κ κs g c η)
include hF hρ h

/-- The error `E` is holomorphic in the outer field. -/
theorem differentiableOn_exponentError (x : ι → LieSpace hG) :
    DifferentiableOn ℂ (fun w ↦ exponentError (fun B ↦ Φ w B - Ψ w B) g c x) (ball 0 ρ) := by
  by_cases hx : ∀ b, ‖LieSpace.val (g • x b)‖ ≤ 2 * c
  swap
  · refine (differentiableOn_const (0 : ℂ)).congr fun w _ ↦ ?_
    rw [exponentError, Set.indicator_of_notMem hx]
  intro w hw
  have h₀ := h w (mem_ball_zero_iff.1 hw)
  have hr := h₀.radius_pos
  have hy : (fun b ↦ LieSpace.toLieC hG (g • x b)) ∈ ball (0 : ι → G.lieCSubmodule hG) r :=
    mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 fun b ↦
      (hx b).trans_lt (by linarith [h₀.cutoff_pos, h₀.cutoff_le_radius]))
  have h₁ : DifferentiableOn ℂ (fun w ↦ Φ w (fun b ↦ LieSpace.toLieC hG (g • x b)) -
      Ψ w fun b ↦ LieSpace.toLieC hG (g • x b)) (ball 0 ρ) :=
    hF.comp (differentiableOn_id.prodMk (differentiableOn_const _))
      fun w hw ↦ ⟨ball_subset_ball hρ hw, hy⟩
  have h₂ := (differentiableOn_complexSecondOrderForm (j := LieSpace.toLieC hG) hr hF x x).mono
    (ball_subset_ball hρ)
  refine (((h₁.fun_neg.mul_const ((g : ℂ) ^ 2)⁻¹).fun_add (h₂.mul_const (2 : ℂ)⁻¹)).add_const
    ((∑ b, Real.log (haarDensity hG (g • x b) / haarDensityZero hG) : ℝ) : ℂ)).congr
      (fun w _ ↦ ?_) w hw
  rw [exponentError, Set.indicator_of_mem hx, div_eq_mul_inv, div_eq_mul_inv]

variable (hQ : ∀ w, ‖w‖ < ρ → IsSmallPhaseForm
    (complexSecondOrderForm (fun B ↦ Φ w B - Ψ w B) (LieSpace.toLieC hG)) κ₂ C_H τ)
  (hκ₂ : 0 < κ₂)
include hQ hκ₂

omit h [CompactSpace G.carrier] [DecidableEq ι] in
/-- The Gaussian integral of a bounded holomorphic family against the forms `H₂(w)`. -/
private theorem differentiableOn_integral_cexp_form (hr : 0 < r) {f : W → (ι → LieSpace hG) → ℂ}
    (hf : ∀ x, DifferentiableOn ℂ (fun w ↦ f w x) (ball 0 ρ))
    (hfm : ∀ w ∈ ball (0 : W) ρ, Measurable (f w)) {K : ℝ} (hK : ∀ w ∈ ball (0 : W) ρ, ∀ x,
      ‖f w x‖ ≤ K) :
    DifferentiableOn ℂ (fun w ↦ ∫ x : ι → LieSpace hG, Complex.exp
      (-complexSecondOrderForm (fun B ↦ Φ w B - Ψ w B) (LieSpace.toLieC hG) x x / 2) • f w x)
      (ball 0 ρ) := by
  have := differentiableOn_integral_cexp_neg_half_sub_smul (q := κ₂) (α := 0) volume
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ LieSpace hG).symm (w := fun _ ↦ 0) isOpen_ball
    (fun x ↦ (differentiableOn_complexSecondOrderForm (j := LieSpace.toLieC hG) hr hF x x).mono
      (ball_subset_ball hρ)) (fun _ ↦ differentiableOn_const _) hf hκ₂ fun _ _ ↦
    ⟨0, K, Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦
      { re_form_ge x := ?_
        norm_functional_le x := by simp
        aestronglyMeasurable := (hfm w hw).aestronglyMeasurable
        norm_integrand_le x := by simpa using hK w hw x }⟩
  · simpa using this
  · refine le_trans (le_of_eq ?_) ((hQ w (mem_ball_zero_iff.1 hw)).le_re x)
    rw [PiLp.norm_sq_eq_of_L2]
    rfl

/-- **The logarithm is holomorphic in the outer field** (Core `prop:box-denominator`, "The
extension"). -/
theorem differentiableOn_exponentNegLog (hτ₀ : 0 ≤ τ)
    (hτ : finrank ℝ (ι → LieSpace hG) * (τ / 2) ≤ 1 / 8)
    (htail : 2 * (finrank ℝ (LieSpace hG) : ℝ) * Fintype.card ι *
      Real.exp (-(κ₂ * (c / g) ^ 2 / (2 * N * finrank ℝ (LieSpace hG)))) ≤ 1 / 16) :
    DifferentiableOn ℂ (fun w ↦ exponentNegLog hG (fun B ↦ Φ w B - Ψ w B) κs g c)
      (ball 0 ρ) := by
  rcases le_or_gt ρ 0 with hρ₀ | hρ₀
  · rw [ball_eq_empty.2 hρ₀]
    exact differentiableOn_empty
  have hr : 0 < r := (h 0 (by simpa using hρ₀)).radius_pos
  have h₁ : DifferentiableOn ℂ (fun w ↦ exponentIntegral hG (fun B ↦ Φ w B - Ψ w B) κs g c)
      (ball 0 ρ) := by
    refine (differentiableOn_integral_cexp_form hF hρ hQ hκ₂ hr (K := Real.exp (1 / 4))
      (f := fun w x ↦ (exponentCutoff κs g c x : ℂ) *
        Complex.exp (exponentError (fun B ↦ Φ w B - Ψ w B) g c x))
      (fun x ↦ (differentiableOn_const _).mul (differentiableOn_exponentError hF hρ h x).cexp)
      (fun w hw ↦ (h w (mem_ball_zero_iff.1 hw)).measurable_cutoff_mul_cexp)
      fun w hw x ↦ ?_).congr fun w hw ↦ (h w (mem_ball_zero_iff.1 hw)).exponentIntegral_eq
    have hk := exponentCutoff_mem_Icc κs g c x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hk.2).trans
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))
    exact (h w (mem_ball_zero_iff.1 hw)).norm_exponentError_le x
  have hne (w : W) (hw : w ∈ ball 0 ρ) := complexGaussianRoot_ne_zero volume
    ((hQ w (mem_ball_zero_iff.1 hw)).isRePosDef hκ₂)
  have h₂ : DifferentiableOn ℂ (fun w ↦ complexGaussianRoot volume
      (complexSecondOrderForm (fun B ↦ Φ w B - Ψ w B) (LieSpace.toLieC hG))) (ball 0 ρ) := by
    have := differentiableOn_integral_cexp_form hF hρ hQ hκ₂ hr (K := 1) (f := fun _ _ ↦ 1)
      (fun _ ↦ differentiableOn_const _) (fun _ _ ↦ measurable_const) fun _ _ _ ↦ by simp
    simp only [smul_eq_mul, mul_one] at this
    exact this.inv fun w hw h0 ↦ hne w hw (inv_eq_zero.2 h0)
  refine (h₂.clog fun w hw ↦ ?_).sub ((h₁.fun_mul h₂).clog fun w hw ↦ ?_)
  · have hw' := mem_ball_zero_iff.1 hw
    have h₃ := (abs_arg_complexGaussianRoot_le volume (hQ w hw').isSymmForm
      ((hQ w hw').isRePosDef hκ₂) (hQ w hw').abs_im_le).trans hτ
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h0 ↦ ?_, hne w hw⟩
    rw [h0, abs_of_pos Real.pi_pos] at h₃
    linarith [Real.pi_gt_three]
  · have hw' := mem_ball_zero_iff.1 hw
    have h₃ := (h w hw').norm_exponentIntegral_mul_root_sub_one_le (hQ w hw') hκ₂ hτ₀ hτ htail
    refine Complex.mem_slitPlane_iff.2 (.inl ?_)
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans h₃)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [this.1]

end Family

end CoreLean.WilsonLoop
