module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# The matrix exponential: `det (exp A) = exp (Tr A)`, and `exp` of a skew-Hermitian matrix

This is the first item of the `TODO` list of `Mathlib.Analysis.Normed.Algebra.MatrixExponential`.

## Main statements

* `Matrix.hasDerivAt_det_one_add_smul`: Jacobi's formula at the identity along a line,
  `d/dr det (1 + r M) = Tr M` at `r = 0`.
* `Matrix.hasDerivAt_det_exp_smul`: `d/du det (exp (u A)) = Tr A · det (exp (u A))`.
* `Matrix.det_exp`: **`det (exp A) = exp (Tr A)`** for a square matrix over `ℝ` or `ℂ`, and
  `Matrix.det_exp_complex` with `Complex.exp`.
* `Matrix.exp_mem_unitaryGroup_of_mem_skewAdjoint`: `exp X` is unitary for skew-Hermitian `X`.

## Implementation notes

The function `u ↦ det (exp (u A)) · exp (-u Tr A)` has derivative zero, hence is constant.  The
argument follows `Balaban.det_exp_eq_exp_trace` of `balaban-lean` (Scott Armstrong, Apache-2.0,
`Balaban/Analysis/MatrixDetExp.lean`), here over any `RCLike` field.  No norm on matrices appears
in the statements: as in `Mathlib.Analysis.Normed.Algebra.MatrixExponential`, the `ℓ^∞` operator
norm is a local instance only in a section of private lemmas behind
`Matrix.hasDerivAt_det_exp_smul`.  Jacobi's formula `Matrix.hasDerivAt_det_one_add_smul` holds
over any nontrivially normed field.
-/

open NormedSpace Polynomial

namespace Matrix

variable {𝕂 n : Type*} [Fintype n] [DecidableEq n]

/-- **Jacobi's formula at the identity**, along a line: `d/dr det (1 + r M) = Tr M` at `r = 0`. -/
theorem hasDerivAt_det_one_add_smul [NontriviallyNormedField 𝕂] (M : Matrix n n 𝕂) :
    HasDerivAt (fun r : 𝕂 ↦ (1 + r • M).det) M.trace 0 := by
  set q := (det (1 + (X : 𝕂[X]) • M.map C)).divX.divX
  have h := (((hasDerivAt_id (0 : 𝕂)).const_mul M.trace).const_add 1).add
    ((q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : 𝕂)))
  convert h using 1
  · ext r
    exact det_one_add_smul r M
  · simp

variable [RCLike 𝕂]

section LinftyOpNorm

/-! The `ℓ^∞` operator norm on matrices, used only to differentiate. -/

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The determinant is differentiable (for the `ℓ^∞` operator norm). -/
private theorem differentiable_det : Differentiable 𝕂 (fun X : Matrix n n 𝕂 ↦ X.det) := by
  have he (i j : n) : Differentiable 𝕂 (fun X : Matrix n n 𝕂 ↦ X i j) :=
    (LinearMap.toContinuousLinearMap (entryLinearMap 𝕂 𝕂 i j)).differentiable
  simp only [det_apply, Units.smul_def, zsmul_eq_mul]
  exact Differentiable.fun_sum fun σ _ ↦ (differentiable_const _).mul fun X ↦
    (HasFDerivAt.finsetProd fun i _ ↦ (he (σ i) i X).hasFDerivAt).differentiableAt

/-- The derivative of the determinant at the identity is the trace (for the `ℓ^∞` operator
norm). -/
private theorem fderiv_det_one_apply (M : Matrix n n 𝕂) :
    fderiv 𝕂 (fun X : Matrix n n 𝕂 ↦ X.det) 1 M = M.trace := by
  have hl : HasDerivAt (fun r : 𝕂 ↦ (1 : Matrix n n 𝕂) + r • M) M 0 := by
    have := ((hasDerivAt_id (0 : 𝕂)).smul_const M).const_add (1 : Matrix n n 𝕂)
    rwa [one_smul] at this
  exact ((differentiable_det 1).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique
    (hasDerivAt_det_one_add_smul M)

/-- The derivative of `u ↦ det (exp (u A))`, for the `ℓ^∞` operator norm; see
`Matrix.hasDerivAt_det_exp_smul`. -/
private theorem hasDerivAt_det_exp_smul_linftyOp (A : Matrix n n 𝕂) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 ↦ (exp (u • A)).det) (A.trace * (exp (t • A)).det) t := by
  -- the derivative at `0`
  have h0 : HasDerivAt (fun u : 𝕂 ↦ (exp (u • A)).det) A.trace 0 := by
    have h := (differentiable_det 1).hasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕂)
      (hasDerivAt_exp_smul_const A (0 : 𝕂)) (by simp)
    simp only [zero_smul, exp_zero, one_mul] at h
    exact h.congr_deriv (fderiv_det_one_apply A)
  -- translate by `t`, with `exp (u A) = exp (t A) exp ((u - t) A)`
  have h1 : HasDerivAt (fun u : 𝕂 ↦ (exp ((u - t) • A)).det) A.trace t := by
    have h0' : HasDerivAt (fun u : 𝕂 ↦ (exp (u • A)).det) A.trace (t - t) := by
      rwa [sub_self]
    exact h0'.comp_sub_const t t
  refine ((h1.const_mul (exp (t • A)).det).congr_deriv (mul_comm _ _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hc : Commute (t • A) ((u - t) • A) := ((Commute.refl A).smul_left t).smul_right (u - t)
  simp only [← det_mul, ← exp_add_of_commute _ _ hc, ← add_smul, add_sub_cancel]

end LinftyOpNorm

/-- **The derivative of `u ↦ det (exp (u A))`** is `Tr A · det (exp (u A))`. -/
theorem hasDerivAt_det_exp_smul (A : Matrix n n 𝕂) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 ↦ (exp (u • A)).det) (A.trace * (exp (t • A)).det) t :=
  hasDerivAt_det_exp_smul_linftyOp A t

/-- **`det (exp A) = exp (Tr A)`** for a square matrix over `ℝ` or `ℂ`. -/
theorem det_exp (A : Matrix n n 𝕂) : (exp A).det = exp A.trace := by
  let g : 𝕂 → 𝕂 := fun u ↦ (exp (u • A)).det * exp (u • -A.trace)
  have hg (u : 𝕂) : HasDerivAt g 0 u := by
    have := (hasDerivAt_det_exp_smul A u).mul (hasDerivAt_exp_smul_const (𝕂 := 𝕂) (-A.trace) u)
    convert this using 1
    simp only [smul_eq_mul]
    ring
  have hc : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt) (fun u ↦ (hg u).deriv) 1 0
  simp only [g, one_smul, zero_smul, exp_zero, det_one, mul_one] at hc
  calc (exp A).det = (exp A).det * exp (-A.trace) * exp A.trace := by
        rw [mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
          neg_add_cancel, exp_zero, mul_one]
    _ = exp A.trace := by rw [hc, one_mul]

/-- **`det (exp A) = e^{Tr A}`** for a complex square matrix. -/
theorem det_exp_complex (A : Matrix n n ℂ) : (exp A).det = Complex.exp A.trace := by
  rw [det_exp, Complex.exp_eq_exp_ℂ]

/-- **`exp X` is unitary for a skew-Hermitian matrix `X`**: `exp X (exp X)^* = exp X exp (-X) = 1`.
This is `exp_mem_unitary_of_mem_skewAdjoint` without a choice of norm on matrices. -/
theorem exp_mem_unitaryGroup_of_mem_skewAdjoint {X : Matrix n n 𝕂}
    (hX : X ∈ skewAdjoint (Matrix n n 𝕂)) : exp X ∈ unitaryGroup n 𝕂 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← exp_conjTranspose, ← star_eq_conjTranspose,
    skewAdjoint.mem_iff.1 hX, ← exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)),
    add_neg_cancel, exp_zero]

end Matrix
