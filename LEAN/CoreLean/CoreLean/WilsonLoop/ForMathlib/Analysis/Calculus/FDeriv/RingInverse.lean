module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The norm of the derivative of an inverse

## Main statements

* `norm_fderiv_ringInverse_le`: `‖(A⁻¹)'‖ ≤ ‖A⁻¹‖² ‖A'‖`.
-/

@[expose] public section

variable {𝕜 V R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R] {A : V → R} {x : V}

/-- **The norm of the derivative of an inverse**: the derivative of `A⁻¹` is `-A⁻¹ A' A⁻¹`. -/
theorem norm_fderiv_ringInverse_le (hA : DifferentiableAt 𝕜 A x) (hu : IsUnit (A x)) :
    ‖fderiv 𝕜 (fun y ↦ Ring.inverse (A y)) x‖ ≤ ‖Ring.inverse (A x)‖ ^ 2 * ‖fderiv 𝕜 A x‖ := by
  rw [(hA.hasFDerivAt.ringInverse hu).fderiv, sq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_neg]
  gcongr
  exact ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le _ _ _ _
