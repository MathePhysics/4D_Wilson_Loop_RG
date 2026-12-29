module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.ComplexDiagonal
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The argument of the root of a complex Gaussian form

For a symmetric complex form `Q` on a finite-dimensional real space with positive definite real
part, `det(Q/2π)^{1/2} = (∫ e^{-Q(x, x)/2} dx)⁻¹` (`ProbabilityTheory.complexGaussianRoot`) is the
root which is continuous in `Q` and positive at the real forms.  In a basis which is orthonormal
for `Re Q` and orthogonal for `Im Q` the form is diagonal with the entries `1 + i t_k`
(`ContinuousLinearMap.IsSymmForm.exists_basis_diagonal`), so that the root is a positive multiple
of `∏_k (1 + i t_k)^{1/2}`, with the principal roots, and its argument is at most `½ ∑_k |t_k|`.
Hence, if `|Im Q(x, x)| ≤ τ Re Q(x, x)`, the argument of the root is at most `½ τ dim E`.

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:box-denominator`, "The extension") uses
this for the Gaussian integral of the box at a complex background, where `Q` is a small
perturbation of a real form.

## Main statements

* `ProbabilityTheory.exists_complexGaussianRoot_eq_norm_mul_cexp`,
  `ProbabilityTheory.abs_arg_complexGaussianRoot_le`: the bound of the argument of the root.
* `Complex.abs_im_le_mul_re_of_norm_sub_ofReal_le`: a complex number near a real number `m ≥ κ s`
  has a large real part and a small imaginary part.
* `ProbabilityTheory.abs_arg_complexGaussianRoot_le_of_near`: the bound for a perturbation of a
  real form.

A Mathlib candidate, with `ProbabilityTheory.complexGaussianRoot`.

## References

* Core, `prop:box-denominator` ("The extension"), `lem:complex-gaussian`.
-/

@[expose] public section

open MeasureTheory Complex Module

open scoped Real

noncomputable section

/-! ### Numbers near a positive real number -/

namespace Complex

/-- The argument of `1 + it` is at most `|t|`. -/
theorem abs_arg_one_add_mul_I_le (t : ℝ) : |arg (1 + t * I)| ≤ |t| := by
  have h : arg (1 + t * I) = Real.arctan t := by
    rw [arg_of_re_nonneg (by simp), Real.arctan_eq_arcsin]
    congr 1
    rw [norm_def, normSq_apply]
    simp [sq]
  rw [h]
  exact Real.abs_arctan_le_abs

/-- A complex number `z` with `‖z - m‖ ≤ η s`, for a real `m ≥ κ s` and `η ≤ κ/2`, `s ≥ 0`, has the
real part at least `(κ/2) s` and an imaginary part at most `2η/κ` times the real part. -/
theorem abs_im_le_mul_re_of_norm_sub_ofReal_le {z : ℂ} {m s κ η : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s)
    (hη : 0 ≤ η) (hηκ : η ≤ κ / 2) (hm : κ * s ≤ m) (h : ‖z - m‖ ≤ η * s) :
    κ / 2 * s ≤ z.re ∧ |z.im| ≤ 2 * η / κ * z.re := by
  have hre : κ / 2 * s ≤ z.re := by
    have h₁ := (abs_re_le_norm (z - m)).trans h
    rw [sub_re, ofReal_re, abs_le] at h₁
    nlinarith [mul_le_mul_of_nonneg_right hηκ hs]
  refine ⟨hre, ?_⟩
  have h₂ := (abs_im_le_norm (z - m)).trans h
  rw [sub_im, ofReal_im, sub_zero] at h₂
  calc |z.im| ≤ η * s := h₂
    _ = 2 * η / κ * (κ / 2 * s) := by field_simp
    _ ≤ 2 * η / κ * z.re := by gcongr

end Complex

/-! ### The argument of the root -/

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {Q : E →L[ℝ] E →L[ℝ] ℂ}

/-- **The root of a complex Gaussian form with a small imaginary part has a small argument**: if
`|Im Q(x, x)| ≤ τ Re Q(x, x)`, then `det(Q/2π)^{1/2} = |det(Q/2π)^{1/2}| e^{iθ}` with
`|θ| ≤ ½ τ dim E` (Core, `prop:box-denominator`, "The extension": `|arg det H₂| ≤ ∑_k |t_k|`, with
the branch which is continuous from the real points). -/
theorem exists_complexGaussianRoot_eq_norm_mul_cexp (hs : Q.IsSymmForm) (hp : Q.IsRePosDef) {τ : ℝ}
    (hτ : ∀ x, |(Q x x).im| ≤ τ * (Q x x).re) :
    ∃ θ : ℝ, |θ| ≤ finrank ℝ E * (τ / 2) ∧
      complexGaussianRoot μ Q = ‖complexGaussianRoot μ Q‖ * cexp (θ * I) := by
  obtain ⟨b, t, hb⟩ := hs.exists_basis_diagonal hp
  have ht : ∀ i, |t i| ≤ τ := fun i ↦ by simpa [hb i i] using hτ (b i)
  have hQ : ∀ y : Fin (finrank ℝ E) → ℝ, cexp (-Q (b.equivFun.symm y) (b.equivFun.symm y) / 2) =
      ∏ i, cexp (-((1 + t i * I) / 2) * (y i : ℂ) ^ 2) := fun y ↦ by
    rw [← Complex.exp_sum]
    congr 1
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, hb, Complex.real_smul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hroot : complexGaussianRoot μ Q = ((μ.real (parallelepiped b))⁻¹ : ℝ) *
      ∏ i, ((π / ((1 + t i * I) / 2)) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [complexGaussianRoot, b.integral_eq_smul_integral_equivFun_symm μ]
    simp_rw [hQ]
    rw [integral_fintype_prod_volume_eq_prod fun i (y : ℝ) ↦
      cexp (-((1 + t i * I) / 2) * (y : ℂ) ^ 2)]
    simp_rw [fun i ↦ integral_gaussian_complex (b := (1 + t i * I) / 2) (by simp)]
    rw [Complex.real_smul, mul_inv, ofReal_inv, Finset.prod_inv_distrib]
  -- the argument of each factor
  have hfac : ∀ i, ∃ θ : ℝ, |θ| ≤ τ / 2 ∧ ((π / ((1 + t i * I) / 2)) ^ (1 / 2 : ℂ))⁻¹ =
      ‖((π / ((1 + t i * I) / 2)) ^ (1 / 2 : ℂ))⁻¹‖ * cexp (θ * I) := fun i ↦ by
    set z : ℂ := π / ((1 + t i * I) / 2) with hz
    have h1 : (1 + t i * I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg re h
    have hz0 : z ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by simpa using h1)
    have hzi : z = ((2 * π : ℝ) : ℂ) * (1 + t i * I)⁻¹ := by
      rw [hz]
      push_cast
      field_simp
    have harg : |arg z| ≤ τ := by
      rw [hzi, arg_real_mul _ (by positivity), abs_arg_inv]
      exact (abs_arg_one_add_mul_I_le _).trans (ht i)
    refine ⟨-(arg z / 2), by rw [abs_neg, abs_div, abs_two]; linarith, ?_⟩
    rw [cpow_def_of_ne_zero hz0, ← Complex.exp_neg, norm_exp, ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [log_re, log_im]
    ring
  choose θ hθ hθe using hfac
  refine ⟨∑ i, θ i, ?_, ?_⟩
  · calc |∑ i, θ i| ≤ ∑ i, |θ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℝ E), τ / 2 := Finset.sum_le_sum fun i _ ↦ hθ i
      _ = finrank ℝ E * (τ / 2) := by simp
  · have hpos : 0 ≤ (μ.real (parallelepiped b))⁻¹ := by positivity
    rw [hroot, norm_mul, norm_real, Real.norm_of_nonneg hpos, norm_prod, ofReal_mul, ofReal_prod,
      ofReal_sum, Finset.sum_mul, Complex.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ hθe i)

/-- **The argument of the root** is at most `½ τ dim E` if `|Im Q(x, x)| ≤ τ Re Q(x, x)`. -/
theorem abs_arg_complexGaussianRoot_le (hs : Q.IsSymmForm) (hp : Q.IsRePosDef) {τ : ℝ}
    (hτ : ∀ x, |(Q x x).im| ≤ τ * (Q x x).re) :
    |arg (complexGaussianRoot μ Q)| ≤ finrank ℝ E * (τ / 2) := by
  obtain ⟨θ, hθ, he⟩ := exists_complexGaussianRoot_eq_norm_mul_cexp μ hs hp hτ
  rcases eq_or_ne (complexGaussianRoot μ Q) 0 with h0 | h0
  · rw [h0, arg_zero, abs_zero]
    exact (abs_nonneg θ).trans hθ
  rcases le_or_gt π |θ| with hπ | hπ
  · exact (abs_arg_le_pi _).trans (hπ.trans hθ)
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hπ
    rwa [he, arg_real_mul _ (norm_pos_iff.2 h0), arg_exp_mul_I, (toIocMod_eq_self _).2
      ⟨h₁, by linarith⟩]

/-- **The argument of the root of a perturbation of a real form** (Core, `prop:box-denominator`,
"The extension"): if `Q` differs from a real form `M ≥ κ N` by at most `η N` on the diagonal, for a
function `N ≥ 0` such as the square of a Euclidean norm, and `η ≤ κ/2`, then the root of `Q` has an
argument of at most `dim E · η/κ`. -/
theorem abs_arg_complexGaussianRoot_le_of_near (hs : Q.IsSymmForm) (hp : Q.IsRePosDef)
    {M : QuadraticForm ℝ E} {n : E → ℝ} (hn : ∀ x, 0 ≤ n x) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η)
    (hηκ : η ≤ κ / 2) (hM : ∀ x, κ * n x ≤ M x) (hQM : ∀ x, ‖Q x x - M x‖ ≤ η * n x) :
    |arg (complexGaussianRoot μ Q)| ≤ finrank ℝ E * (η / κ) := by
  have h := abs_arg_complexGaussianRoot_le μ hs hp (τ := 2 * η / κ) fun x ↦
    (abs_im_le_mul_re_of_norm_sub_ofReal_le hκ (hn x) hη hηκ (hM x) (hQM x)).2
  rwa [show 2 * η / κ / 2 = η / κ by ring] at h

end ProbabilityTheory
