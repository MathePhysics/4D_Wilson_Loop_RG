module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The second derivative over a subfield

For a function of class `C²` over `𝕜'` at `x`, the second derivative over a subfield `𝕜` (for
instance over `ℝ` of a holomorphic map) is that over `𝕜'`, restricted to the vectors:
`D²_𝕜 f(x)(u, v) = D²_𝕜' f(x)(u, v)`.  This is how the second derivative of a real-analytic
composite of a holomorphic map with a real-linear map is computed from the holomorphic one.

## Main statements

* `ContDiffAt.fderiv_fderiv_restrictScalars_apply`.
-/

@[expose] public section

open Filter
open scoped Topology

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜' E] [NormedSpace 𝕜 E]
  [IsScalarTower 𝕜 𝕜' E] [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F]
  [IsScalarTower 𝕜 𝕜' F]

/-- **The second derivative over a subfield** of a function of class `C²` over `𝕜'` at `x` is
the second derivative over `𝕜'`: `D²_𝕜 f(x)(u, v) = D²_𝕜' f(x)(u, v)`. -/
theorem ContDiffAt.fderiv_fderiv_restrictScalars_apply {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜' 2 f x) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 f) x u v = fderiv 𝕜' (fderiv 𝕜' f) x u v := by
  -- near `x`, `D_𝕜 f = D_𝕜' f` restricted to `𝕜`
  have hD : fderiv 𝕜 f =ᶠ[𝓝 x] fun y ↦ (fderiv 𝕜' f y).restrictScalars 𝕜 := by
    filter_upwards [(hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)]
      with y hy
    exact hy.fderiv_restrictScalars 𝕜
  have h₂ : HasFDerivAt (fderiv 𝕜' f) (fderiv 𝕜' (fderiv 𝕜' f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h := ((ContinuousLinearMap.restrictScalarsL 𝕜' E F 𝕜 𝕜).hasFDerivAt.comp x
    (h₂.restrictScalars 𝕜))
  rw [hD.fderiv_eq, show (fun y ↦ (fderiv 𝕜' f y).restrictScalars 𝕜) =
    ⇑(ContinuousLinearMap.restrictScalarsL 𝕜' E F 𝕜 𝕜) ∘ fderiv 𝕜' f from rfl, h.fderiv]
  rfl
