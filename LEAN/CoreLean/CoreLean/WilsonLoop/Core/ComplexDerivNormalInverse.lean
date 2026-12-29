module

public import CoreLean.WilsonLoop.Core.ComplexDerivCalculus
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.BorderedInverse

/-!
# The derivative of the solution operator of a normal equation

For a family `D(x)` of linear maps and a fixed `P` the operators `φ(x) = (DᵀD + P)⁻¹ Dᵀ` solve
`(DᵀD + P) φ = Dᵀ`.  The derivative of this equation gives
`φ̃₁[z] = (DᵀD + P)⁻¹ (D̃₁ᵀ[z] (1 - Dφ) - Dᵀ D̃₁[z] φ)`
(`complexDerivMap_ringInverse_comp_adjoint`): the second term is the solution at the source
`D̃₁[z] φ`, and in the first the source is projected off the range of `D`.

## References

* Supplement `S-prop:top-level` (c), "First order in `J` and in `U`" (the variation of the gauge
  parameter of the Hessian difference); `S-eq:hessian-difference`.
-/

@[expose] public section

open scoped Ring

noncomputable section

namespace CoreLean.WilsonLoop

variable {Z Vz V W V₁ W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz]
  [Module ℂ Vz] (ez : RealForm Z Vz) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (e : RealForm V V₁) (e' : RealForm W W₁)

open ContinuousLinearMap in
/-- The derivative of `(DᵀD + P)⁻¹ Dᵀ` for continuous linear maps. -/
private theorem complexDerivMap_inverse_comp_adjoint {D : Z → V →L[ℝ] W}
    (hD : DifferentiableAt ℝ D 0) (P : V →L[ℝ] V)
    (h₀ : (adjoint (D 0) ∘L D 0 + P).IsInvertible) (z : Vz) (a : W₁) :
    complexDerivMap ez e' e (fun x ↦ (adjoint (D x) ∘L D x + P).inverse ∘L adjoint (D x)) z a =
      e.extendHom e ((adjoint (D 0) ∘L D 0 + P).inverse : V →ₗ[ℝ] V)
        (e.adjoint e' (complexDerivMap ez e e' D (ez.conjₛₗ z))
            (a - e.extendHom e' (D 0 : V →ₗ[ℝ] W) (e'.extendHom e
              ((adjoint (D 0) ∘L D 0 + P).inverse ∘L adjoint (D 0) : W →L[ℝ] V) a)) -
          e'.extendHom e (adjoint (D 0) : W →ₗ[ℝ] V) (complexDerivMap ez e e' D z (e'.extendHom e
            ((adjoint (D 0) ∘L D 0 + P).inverse ∘L adjoint (D 0) : W →L[ℝ] V) a))) := by
  have hD' : DifferentiableAt ℝ (fun x ↦ adjoint (D x)) 0 := hD.adjoint
  have hA : DifferentiableAt ℝ (fun x ↦ adjoint (D x) ∘L D x + P) 0 :=
    (hD'.clm_comp hD).add_const P
  have hA' : DifferentiableAt ℝ (fun x ↦ (adjoint (D x) ∘L D x + P).inverse) 0 :=
    ((h₀.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).fun_comp' 0 hA
  have h₁ : complexDerivMap ez e e (fun x ↦ adjoint (D x) ∘L D x + P) z =
      complexDerivMap ez e e (fun x ↦ adjoint (D x) ∘L D x) z := by
    rw [complexDerivMap, complexDerivMap, fderiv_add_const]
  rw [complexDerivMap_comp ez e' e e hA' hD', complexDerivMap_inverse ez e e hA h₀, h₁,
    complexDerivMap_comp ez e e' e hD' hD, complexDerivMap_adjoint, RealForm.conjAdjoint_apply,
    toLinearMap_comp, e'.extendHom_comp (e' := e) e]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_sub, map_add]
  abel

/-- **The derivative of `φ(x) = (DᵀD + P)⁻¹ Dᵀ`** at the complex fields:
`φ̃₁[z] a = (DᵀD + P)⁻¹ ((D̃₁[z̄])^* (a - Dφ a)) - φ (D̃₁[z] φ a)`, the operators without a
derivative taken at `0`. -/
theorem complexDerivMap_ringInverse_comp_adjoint {D : Z → V →ₗ[ℝ] W} {φ : Z → W →ₗ[ℝ] V}
    (hD : DifferentiableAt ℝ (fun x ↦ LinearMap.toContinuousLinearMap (D x)) 0)
    (P : Module.End ℝ V)
    (hφ : ∀ x, φ x = ((D x).adjoint ∘ₗ D x + P)⁻¹ʳ ∘ₗ (D x).adjoint)
    (h₀ : IsUnit ((D 0).adjoint ∘ₗ D 0 + P)) (z : Vz) (a : W₁) :
    complexDerivMap ez e' e (fun x ↦ LinearMap.toContinuousLinearMap (φ x)) z a =
      e.extend ((D 0).adjoint ∘ₗ D 0 + P)⁻¹ʳ
          (e.adjoint e' (complexDerivMap ez e e' (fun x ↦ LinearMap.toContinuousLinearMap (D x))
              (ez.conjₛₗ z))
            (a - e.extendHom e' (D 0) (e'.extendHom e (φ 0) a))) -
        e'.extendHom e (φ 0) (complexDerivMap ez e e'
          (fun x ↦ LinearMap.toContinuousLinearMap (D x)) z (e'.extendHom e (φ 0) a)) := by
  have hA (x : Z) : LinearMap.toContinuousLinearMap ((D x).adjoint ∘ₗ D x + P) =
      ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (D x)) ∘L
        LinearMap.toContinuousLinearMap (D x) + LinearMap.toContinuousLinearMap P := rfl
  have hφ' (x : Z) : LinearMap.toContinuousLinearMap (φ x) =
      (LinearMap.toContinuousLinearMap ((D x).adjoint ∘ₗ D x + P)).inverse ∘L
        ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (D x)) := by
    rw [← LinearMap.toContinuousLinearMap_ringInverse_eq_inverse, hφ]
    rfl
  have h := complexDerivMap_inverse_comp_adjoint ez e e' hD (LinearMap.toContinuousLinearMap P)
    (hA 0 ▸ LinearMap.isInvertible_toContinuousLinearMap h₀) z a
  simp only [← hA, ← hφ'] at h
  have hφ₀ (y : W₁) : e'.extendHom e (φ 0) y =
      e.extendHom e ((D 0).adjoint ∘ₗ D 0 + P)⁻¹ʳ (e'.extendHom e (D 0).adjoint y) := by
    rw [hφ 0, e'.extendHom_comp (e' := e) e, LinearMap.comp_apply]
  rw [h, map_sub, ← LinearMap.toContinuousLinearMap_ringInverse_eq_inverse,
    ← RealForm.extendHom_self]
  exact congrArg₂ (· - ·) rfl (hφ₀ _).symm

end CoreLean.WilsonLoop
