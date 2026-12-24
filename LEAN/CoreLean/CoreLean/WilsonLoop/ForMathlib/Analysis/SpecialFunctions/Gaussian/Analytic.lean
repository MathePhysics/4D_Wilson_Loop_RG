module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Determinant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.QuadraticForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Determinant
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.PosDef
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# The Gaussian integral in coordinates, and its analytic dependence on the form

For a positive definite quadratic form `Q` on a finite-dimensional real vector space `V`, an
additive Haar measure `μ` on `V` and a basis `b` of `V`,

`∫ e^{-Q(x)/2} dμ(x) = μ(P_b) (2π)^{n/2} / √(det M_b(Q))`,

with `P_b` the parallelepiped of `b`, `n = dim V` and `M_b(Q)` the matrix of the polar form of
`Q` in the basis `b`.  As `det M_b(Q)` is a polynomial in the values of `Q`, the Gaussian
integral depends analytically on the form: if `t ↦ Q t x` is analytic at `t₀` for every `x` and
`Q t₀` is positive definite, then `t ↦ ∫ e^{-Q_t(x)/2} dμ(x)` is analytic at `t₀`.

## Main statements

* `Matrix.PosDef.integral_exp_neg_dotProduct_mulVec_div_two`: the Gaussian integral of a positive
  definite matrix on `ι → ℝ`, `(2π)^{|ι|/2} / √(det M)`.
* `QuadraticMap.PosDef.integral_exp_neg_div_two_eq`: the Gaussian integral in the coordinates of
  a basis.
* `analyticAt_integral_exp_neg_div_two`: the Gaussian integral is analytic in the form.
* `analyticAt_integral_exp_neg_inner_div_two`: so is `∫ e^{-⟪x, A x⟫/2} dμ(x)` in the operator `A`,
  through its form.

## Implementation notes

Upstream's vendored `Balaban.integral_cexp_quadratic_form`
(`CoreLean/Vendor/GaussianIntegral.lean`) is the complex form of the first statement, with a
linear term; the bridge between the two is `Matrix.PosDef.integral_cexp_quadratic_form_zero`
(`Core/GaussianFormBridge.lean`).  The basis-free closed form for an operator of an inner product
space is `LinearMap.IsPositive.integral_exp_neg_inner_div_two`; the form here needs no inner
product, which the spaces of functions on bonds with values in `𝔤` with their product measures
do not carry as their norm.

A Mathlib candidate, for `Mathlib/Analysis/SpecialFunctions/Gaussian/`.

## References

* [WL] `lem:zero-coupling-family`: `B ↦ log Z^{(k)}(U_{k+1}(e^{iB}))` is analytic, the Gaussian
  integral `∫ e^{-⟨A, Γ A⟩/2} dA` of `Z^{(k)}` depending analytically on the form `Γ`.
-/

open MeasureTheory Real Module Matrix Filter
open scoped Topology

/-! ### The Gaussian integral of a positive definite matrix -/

/-- **The Gaussian integral of a positive definite matrix** on `ι → ℝ`:
`∫ e^{-y ⬝ M y / 2} dy = (2π)^{|ι|/2} / √(det M)`.  Upstream's vendored
`Balaban.integral_cexp_quadratic_form` is the complex form with a linear term
(`Matrix.PosDef.integral_cexp_quadratic_form_zero`). -/
theorem Matrix.PosDef.integral_exp_neg_dotProduct_mulVec_div_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∫ y : ι → ℝ, exp (-(y ⬝ᵥ M *ᵥ y) / 2) =
      (2 * π) ^ ((Fintype.card ι : ℝ) / 2) / √M.det := by
  have hA : M.toEuclideanLin.IsPositive := isPositive_toEuclideanLin_iff.2 hM.posSemidef
  have hdet : LinearMap.det M.toEuclideanLin = M.det := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hU : IsUnit M.toEuclideanLin := by
    rw [LinearMap.isUnit_iff_isUnit_det, hdet]
    exact hM.det_pos.ne'.isUnit
  rw [← hdet, ← finrank_euclideanSpace (𝕜 := ℝ), ← hA.integral_exp_neg_inner_div_two hU,
    ← (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLpLin, toLin'_apply, star_trivial]
  rw [dotProduct_comm]

/-! ### The Gaussian integral in coordinates -/

namespace QuadraticMap.PosDef

variable {V ι : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The Gaussian integral in the coordinates of a basis**: for a positive definite form `Q`, an
additive Haar measure `μ` and a basis `b`,
`∫ e^{-Q(x)/2} dμ(x) = μ(P_b) (2π)^{n/2} / √(det M_b(Q))`, with `P_b` the parallelepiped of `b`
and `M_b(Q)` the matrix of the polar form of `Q` in `b`. -/
theorem integral_exp_neg_div_two_eq {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) (μ : Measure V)
    [μ.IsAddHaarMeasure] (b : Basis ι ℝ V) :
    ∫ x, exp (-Q x / 2) ∂μ = μ.real (parallelepiped b) *
      ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) /
        √(LinearMap.BilinForm.toMatrix b (QuadraticMap.associated Q)).det) := by
  have hQb := hQ.comp_of_injective b.equivFun.symm.injective
  rw [b.integral_eq_smul_integral_equivFun_symm μ, ← QuadraticForm.toMatrix'_comp_equivFun_symm,
    ← (QuadraticForm.posDef_toMatrix' hQb).integral_exp_neg_dotProduct_mulVec_div_two,
    smul_eq_mul]
  simp_rw [← QuadraticForm.apply_eq_dotProduct_toMatrix']
  rfl

end QuadraticMap.PosDef

/-! ### The analytic dependence on the form -/

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Gaussian integral is analytic in the form**: for quadratic forms `Q t` on a
finite-dimensional space such that `t ↦ Q t x` is analytic at `t₀` for every `x` and `Q t₀` is
positive definite, and an additive Haar measure `μ`, `t ↦ ∫ e^{-Q_t(x)/2} dμ(x)` is analytic at
`t₀`.  The forms `Q t` are positive definite for `t` near `t₀`
(`QuadraticMap.PosDef.eventually_nhds`), and there, in a basis, the integral is
`μ(P_b) (2π)^{n/2} e^{-log(det M_b(Q_t))/2}` (`QuadraticMap.PosDef.integral_exp_neg_div_two_eq`),
the determinant being a polynomial in the values of `Q t`. -/
theorem analyticAt_integral_exp_neg_div_two {Q : E → QuadraticForm ℝ V} {t₀ : E}
    (hQ : ∀ x, AnalyticAt ℝ (fun t ↦ Q t x) t₀) (h : (Q t₀).PosDef) (μ : Measure V)
    [μ.IsAddHaarMeasure] :
    AnalyticAt ℝ (fun t ↦ ∫ x, exp (-Q t x / 2) ∂μ) t₀ := by
  have hpos := QuadraticMap.PosDef.eventually_nhds (fun x ↦ (hQ x).continuousAt) h
  set b := Module.finBasis ℝ V
  set M : E → Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
    fun t ↦ LinearMap.BilinForm.toMatrix b (QuadraticMap.associated (Q t))
  have hM : AnalyticAt ℝ (fun t ↦ (M t).det) t₀ := AnalyticAt.matrix_det fun i j ↦ by
    simp only [M, LinearMap.BilinForm.toMatrix_apply, QuadraticMap.associated_apply]
    exact analyticAt_const.mul (((hQ _).sub (hQ _)).sub (hQ _))
  have hdet : 0 < (M t₀).det := (h.posDef_toMatrix_associated b).det_pos
  have hlog : AnalyticAt ℝ (fun t ↦ Real.log (M t).det) t₀ :=
    (analyticAt_log hdet).comp (f := fun t ↦ (M t).det) hM
  set K := μ.real (parallelepiped b) * (2 * π) ^ ((Fintype.card (Fin (finrank ℝ V)) : ℝ) / 2)
  have h : AnalyticAt ℝ (fun t ↦ K * exp (-Real.log (M t).det / 2)) t₀ := by fun_prop
  refine h.congr ?_
  filter_upwards [hpos] with t ht
  rw [ht.integral_exp_neg_div_two_eq μ b, sqrt_eq_rpow, rpow_def_of_pos
    (ht.posDef_toMatrix_associated b).det_pos, div_eq_mul_inv ((2 * π) ^ _), ← exp_neg,
    show -Real.log (M t).det / 2 = -(Real.log (M t).det * (1 / 2)) by ring, mul_assoc]

/-! ### The Gaussian integral of an operator -/

section Inner

open scoped RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **The Gaussian integral of an operator is analytic in it**: for operators `A t` of a
finite-dimensional inner product space whose forms `t ↦ ⟪x, A t x⟫` are analytic at `t₀`, the
form at `t₀` being positive definite, `t ↦ ∫ e^{-⟪x, A t x⟫/2} dμ(x)` is analytic at `t₀`
(`analyticAt_integral_exp_neg_div_two` for the forms `x ↦ ⟪x, A t x⟫`).  Only the forms enter:
the operators need not be symmetric, nor analytic. -/
theorem analyticAt_integral_exp_neg_inner_div_two {A : E → V →ₗ[ℝ] V} {t₀ : E}
    (hA : ∀ x, AnalyticAt ℝ (fun t ↦ ⟪x, A t x⟫) t₀) (h : ∀ x ≠ 0, 0 < ⟪x, A t₀ x⟫)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    AnalyticAt ℝ (fun t ↦ ∫ x, exp (-⟪x, A t x⟫ / 2) ∂μ) t₀ :=
  analyticAt_integral_exp_neg_div_two
    (Q := fun t ↦ LinearMap.BilinMap.toQuadraticMap ((innerₗ V).compl₂ (A t))) hA h μ

end Inner
