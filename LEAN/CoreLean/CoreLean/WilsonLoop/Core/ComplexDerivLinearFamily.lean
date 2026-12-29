module

public import CoreLean.WilsonLoop.Core.VertexChainRule

/-!
# The derivatives of a linear family of operators at the complex fields

A family of operators `M(z)` which is linear in the field `z` has the complex extension of `M` as
its first derivative at the complex fields, and no second derivative.  Composed with a map `Φ` of
fields (`Core/VertexChainRule.lean`) its vertices are the values of `M` at the Taylor coefficients
of `Φ`.

## Main statements

* `complexDerivMap_linearFamily`: the derivative of `z ↦ M z` at the complex fields is the complex
  extension of `M`.
* `complexDeriv₂Map_linearFamily`: its second derivative vanishes.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:top-level` (c).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

section LinearFamily

variable {Z Vz V W V₁ W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup Vz] [Module ℂ Vz] (ez : RealForm Z Vz) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₁] [Module ℂ W₁] (e : RealForm V V₁) (e' : RealForm W W₁) (M : Z →ₗ[ℝ] V →ₗ[ℝ] W)

/-- A linear family of operators as a continuous linear map. -/
private def linearFamilyCLM : Z →L[ℝ] V →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] W) ≃ₗ[ℝ] V →L[ℝ] W).toLinearMap ∘ₗ M)

/-- **The derivative of a linear family of operators at the complex fields** is its extension. -/
theorem complexDerivMap_linearFamily :
    complexDerivMap ez e e' (fun z ↦ LinearMap.toContinuousLinearMap (M z)) =
      ez.extendLinear (e.extendHom e' ∘ₗ M) := by
  refine ez.ext_incl fun z ↦ ?_
  have h : fderiv ℝ (fun z ↦ LinearMap.toContinuousLinearMap (M z)) 0 z =
      LinearMap.toContinuousLinearMap (M z) :=
    congrArg (· z) (linearFamilyCLM M).fderiv
  rw [complexDerivMap_incl, h, RealForm.extendLinear_incl]
  rfl

/-- **A linear family of operators has no second derivative.** -/
theorem complexDeriv₂Map_linearFamily :
    complexDeriv₂Map ez e e' (fun z ↦ LinearMap.toContinuousLinearMap (M z)) = 0 := by
  refine ez.ext_incl fun z ↦ ez.ext_incl fun z' ↦ ?_
  have h : fderiv ℝ (fun z ↦ LinearMap.toContinuousLinearMap (M z)) = fun _ ↦ linearFamilyCLM M :=
    funext fun _ ↦ (linearFamilyCLM M).fderiv
  rw [complexDeriv₂Map_incl_incl, h, fderiv_fun_const]
  simp

/-- A linear family of operators is smooth. -/
theorem contDiff_linearFamily {k : WithTop ℕ∞} :
    ContDiff ℝ k fun z ↦ LinearMap.toContinuousLinearMap (M z) :=
  (linearFamilyCLM M).contDiff

end LinearFamily

end CoreLean.WilsonLoop
