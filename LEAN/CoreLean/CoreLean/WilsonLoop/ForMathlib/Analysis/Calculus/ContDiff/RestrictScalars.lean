module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# The second derivative over a subfield

For a function of class `C²` over `𝕜'` at `x`, the second derivative over a subfield `𝕜` (for
instance over `ℝ` of a holomorphic map) is that over `𝕜'`, restricted to the vectors:
`D²_𝕜 f(x)(u, v) = D²_𝕜' f(x)(u, v)`.  This is the case `n = 2` of Mathlib's
`ContDiffAt.restrictScalars_iteratedFDeriv`, read on `fderiv`.

## Main statements

* `ContDiffAt.fderiv_fderiv_restrictScalars_apply`.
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
