module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The derivative of a composite of families of linear maps over a larger field

`HasFDerivAt.clm_comp` differentiates `x ↦ A(x) ∘ B(x)` for maps which are linear over the field of
the derivatives.  Here the maps are linear over an algebra `𝕜'` over the field `𝕜` of the
derivatives, for example families of complex operators which depend on real parameters.

## Main statements

* `DifferentiableAt.clm_comp_restrictScalars`, `fderiv_clm_comp_restrictScalars_apply`,
  `norm_fderiv_clm_comp_restrictScalars_apply_le`.
-/

@[expose] public section

variable {𝕜 𝕜' V E F G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup E]
  [NormedSpace 𝕜' E] [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F]
  [IsScalarTower 𝕜 𝕜' F] [NormedAddCommGroup G] [NormedSpace 𝕜' G] [NormedSpace 𝕜 G]
  [IsScalarTower 𝕜 𝕜' G] {A : V → F →L[𝕜'] G} {B : V → E →L[𝕜'] F} {x : V}

/-- The composite of differentiable families of maps which are linear over a larger field is
differentiable. -/
theorem DifferentiableAt.clm_comp_restrictScalars (hA : DifferentiableAt 𝕜 A x)
    (hB : DifferentiableAt 𝕜 B x) : DifferentiableAt 𝕜 (fun y ↦ A y ∘L B y) x :=
  (((ContinuousLinearMap.compL 𝕜' E F G).bilinearRestrictScalars 𝕜).hasFDerivAt_of_bilinear
    hA.hasFDerivAt hB.hasFDerivAt).differentiableAt

/-- **The product rule** `(A B)' = A B' + A' B` for families of maps which are linear over a larger
field. -/
theorem fderiv_clm_comp_restrictScalars_apply (hA : DifferentiableAt 𝕜 A x)
    (hB : DifferentiableAt 𝕜 B x) (v : V) :
    fderiv 𝕜 (fun y ↦ A y ∘L B y) x v = A x ∘L fderiv 𝕜 B x v + fderiv 𝕜 A x v ∘L B x :=
  congr($((((ContinuousLinearMap.compL 𝕜' E F G).bilinearRestrictScalars 𝕜).hasFDerivAt_of_bilinear
    hA.hasFDerivAt hB.hasFDerivAt).fderiv) v)

/-- `‖(A B)'‖ ≤ ‖A‖ ‖B'‖ + ‖A'‖ ‖B‖`. -/
theorem norm_fderiv_clm_comp_restrictScalars_apply_le (hA : DifferentiableAt 𝕜 A x)
    (hB : DifferentiableAt 𝕜 B x) (v : V) :
    ‖fderiv 𝕜 (fun y ↦ A y ∘L B y) x v‖ ≤
      ‖A x‖ * ‖fderiv 𝕜 B x v‖ + ‖fderiv 𝕜 A x v‖ * ‖B x‖ := by
  rw [fderiv_clm_comp_restrictScalars_apply hA hB]
  exact (norm_add_le _ _).trans
    (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))
