module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The derivative of a constrained minimiser

The minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of the form of `T` under the constraint `Q`
(`LinearMap.constrainedMinimiser`) is a differentiable function of `(T, Q)` where the two inverses
exist.

## Main statements

* `DifferentiableAt.constrainedMinimiser`.
-/

@[expose] public section

open ContinuousLinearMap
open scoped Ring

noncomputable section

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The constrained minimiser as a product of continuous linear maps. -/
theorem toContinuousLinearMap_constrainedMinimiser (T : E →L[ℝ] E) (Q : E →L[ℝ] F) :
    LinearMap.toContinuousLinearMap
        (LinearMap.constrainedMinimiser (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F)) =
      T⁻¹ʳ ∘L adjoint Q ∘L (Q ∘L T⁻¹ʳ ∘L adjoint Q)⁻¹ʳ := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [LinearMap.coe_toContinuousLinearMap, toLinearMap_comp, toLinearMap_comp, coe_ringInverse,
    coe_ringInverse, toLinearMap_comp, toLinearMap_comp, coe_ringInverse, ← adjoint_toLinearMap]
  rfl

variable {T : Z → E →L[ℝ] E} {Q : Z → E →L[ℝ] F} {x : Z}

/-- The constrained minimisers of a differentiable family are differentiable where the two inverses
exist. -/
theorem DifferentiableAt.constrainedMinimiser (hT : DifferentiableAt ℝ T x)
    (hQ : DifferentiableAt ℝ Q x) (hTu : IsUnit (T x))
    (hC : IsUnit ((T x : E →ₗ[ℝ] E).averageCovariance (Q x : E →ₗ[ℝ] F))) :
    DifferentiableAt ℝ (fun z ↦ LinearMap.toContinuousLinearMap
      (LinearMap.constrainedMinimiser (T z : E →ₗ[ℝ] E) (Q z : E →ₗ[ℝ] F))) x := by
  have hG : DifferentiableAt ℝ (fun z ↦ (T z)⁻¹ʳ) x :=
    (hT.hasFDerivAt.ringInverse hTu).differentiableAt
  have hC' : IsUnit (Q x ∘L (T x)⁻¹ʳ ∘L ContinuousLinearMap.adjoint (Q x)) := by
    rw [isUnit_iff_isUnit_toLinearMap, toLinearMap_comp, toLinearMap_comp, coe_ringInverse,
      ← adjoint_toLinearMap]
    exact hC
  have hS := hQ.clm_comp (hG.clm_comp hQ.adjoint)
  simp only [toContinuousLinearMap_constrainedMinimiser]
  exact hG.clm_comp (hQ.adjoint.clm_comp
    (hS.hasFDerivAt.ringInverse hC').differentiableAt)

