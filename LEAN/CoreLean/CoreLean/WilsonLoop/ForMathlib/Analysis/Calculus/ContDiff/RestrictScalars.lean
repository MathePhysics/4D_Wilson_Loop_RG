module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The second derivative over a subfield

For a function of class `C²` over `𝕜'` at `x`, the second derivative over a subfield `𝕜` (for
instance over `ℝ` of a holomorphic map) is that over `𝕜'`, restricted to the vectors:
`D²_𝕜 f(x)(u, v) = D²_𝕜' f(x)(u, v)`.  This is the case `n = 2` of Mathlib's
`ContDiffAt.restrictScalars_iteratedFDeriv`, read on `fderiv`.

## Main statements

* `ContDiffAt.fderiv_fderiv_restrictScalars_apply`.
* `ContDiffAt.fderiv_fderiv_re_comp_apply`: the second derivative of `y ↦ re F(β y)` for a
  holomorphic `F` and a real map `β`, by the chain rule of the second order.
-/

@[expose] public section

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜' E] [NormedSpace 𝕜 E]
  [IsScalarTower 𝕜 𝕜' E] [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F]
  [IsScalarTower 𝕜 𝕜' F]

/-- **The second derivative over a subfield** of a function of class `C²` over `𝕜'` at `x` is
the second derivative over `𝕜'`: `D²_𝕜 f(x)(u, v) = D²_𝕜' f(x)(u, v)`
(`ContDiffAt.restrictScalars_iteratedFDeriv`, `iteratedFDeriv_two_apply`). -/
theorem ContDiffAt.fderiv_fderiv_restrictScalars_apply {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜' 2 f x) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 f) x u v = fderiv 𝕜' (fderiv 𝕜' f) x u v := by
  have h₁ := iteratedFDeriv_two_apply (𝕜 := 𝕜) f x ![u, v]
  have h₂ := iteratedFDeriv_two_apply (𝕜 := 𝕜') f x ![u, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  rw [← h₁, ← h₂, ← hf.restrictScalars_iteratedFDeriv (𝕜 := 𝕜)]
  rfl

/-- **The second derivative of the real part of a holomorphic map along a real map**: for `F`
holomorphic of class `C²` at `β x` and `β` real of class `C²` at `x`,
`D²(re ∘ F ∘ β)(x)(u, v) = re (D²F(β x)(Dβ u, Dβ v) + DF(β x)(D²β(u, v)))`, the derivatives of
`F` being the complex ones (`fderiv_fderiv_comp_apply`,
`ContDiffAt.fderiv_fderiv_restrictScalars_apply`). -/
theorem ContDiffAt.fderiv_fderiv_re_comp_apply {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E']
    [IsScalarTower ℝ ℂ E'] {F : E' → ℂ} {β : E → E'} {x : E} (hF : ContDiffAt ℂ 2 F (β x))
    (hβ : ContDiffAt ℝ 2 β x) (u v : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ (F (β y)).re) x u v =
      (fderiv ℂ (fderiv ℂ F) (β x) (fderiv ℝ β x u) (fderiv ℝ β x v) +
        fderiv ℂ F (β x) (fderiv ℝ (fderiv ℝ β) x u v)).re := by
  have hFr : ContDiffAt ℝ 2 F (β x) := hF.restrict_scalars ℝ
  rw [show (fun y ↦ (F (β y)).re) = fun y ↦ Complex.reCLM ((F ∘ β) y) from rfl,
    Complex.reCLM.fderiv_fderiv_comp_left_apply (hFr.comp x hβ), fderiv_fderiv_comp_apply hFr hβ,
    hF.fderiv_fderiv_restrictScalars_apply,
    (hF.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
  simp
