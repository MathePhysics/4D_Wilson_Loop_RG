module

public import CoreLean.WilsonLoop.Core.ComplexDerivCalculus
public import CoreLean.WilsonLoop.Core.ComplexDerivLinear

/-!
# The derivatives of a quadratic family at the complex fields

For a family `A(z)` of operators with `A(0) = 0` and a fixed operator `C`, the family
`A(z)ᵀ C A(z)` has no derivative of the first order at `0`, and its second derivative at the complex
fields `z`, `z'` is `Ã(z̄)^* C̃ Ã(z') + Ã(z̄')^* C̃ Ã(z)`, with the derivative `Ã` of `A` at the
complex fields.  For `C` positive, the two terms are values of the form of `C`.

## Main statements

* `complexDerivMap_adjoint_comp_comp`, `complexDeriv₂Map_adjoint_comp_comp`: the derivatives.
* `contDiffAt_adjoint_comp_comp`: the family is as smooth as `A`.
* `complexVertex_neg_adjoint_comp_comp`, `complexVertex₂_neg_adjoint_comp_comp`: the vertices of the
  family along a map of the fields.

## References

* Supplement `S-prop:top-level` (c), the term `H^*K'C_GK'H`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {Z Vz V W V₁ W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [AddCommGroup Vz] [Module ℂ Vz] (ez : RealForm Z Vz)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) {A : Z → V →L[ℝ] W} (C : W →L[ℝ] W)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem complexDerivMap_const_comp (hA : DifferentiableAt ℝ A 0) (z : Vz) :
    complexDerivMap ez e e' (fun x ↦ C.comp (A x)) z =
      e'.extendHom e' (C : W →ₗ[ℝ] W) ∘ₗ complexDerivMap ez e e' A z := by
  have h := complexDerivMap_comp ez e e' e' (differentiableAt_const C) hA z
  have h₀ : complexDerivMap ez e' e' (fun _ : Z ↦ C) = 0 := ez.ext_incl fun x ↦ by
    rw [complexDerivMap_incl, fderiv_fun_const]
    exact map_zero _
  rwa [h₀, LinearMap.zero_apply, LinearMap.zero_comp, zero_add] at h

private theorem differentiableAt_adjoint (hA : DifferentiableAt ℝ A 0) :
    DifferentiableAt ℝ (fun x ↦ ContinuousLinearMap.adjoint (A x)) 0 :=
  ((ContinuousLinearMap.realAdjoint (V := V) (W := W)).toContinuousLinearMap.differentiableAt).comp
    0 hA

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A quadratic family is as smooth as its factor. -/
theorem contDiffAt_adjoint_comp_comp [CompleteSpace V] [CompleteSpace W] {k : WithTop ℕ∞}
    (hA : ContDiffAt ℝ k A 0) :
    ContDiffAt ℝ k (fun x ↦ (ContinuousLinearMap.adjoint (A x)).comp (C.comp (A x))) 0 :=
  (ContDiffAt.comp (g := ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)) 0
    (ContinuousLinearEquiv.contDiff _).contDiffAt hA).clm_comp (contDiffAt_const.clm_comp hA)

variable (h₀ : A 0 = 0)
include h₀

private theorem fderiv_adjoint_comp_comp (hA : DifferentiableAt ℝ A 0) :
    fderiv ℝ (fun x ↦ (ContinuousLinearMap.adjoint (A x)).comp (C.comp (A x))) 0 = 0 := by
  rw [(((differentiableAt_adjoint hA).hasFDerivAt).clm_comp
    (((differentiableAt_const C).clm_comp hA).hasFDerivAt)).fderiv, h₀]
  ext z : 1
  simp

/-- **A quadratic family has no first derivative** where its factor vanishes. -/
theorem complexDerivMap_adjoint_comp_comp (hA : DifferentiableAt ℝ A 0) :
    complexDerivMap ez e e (fun x ↦ (ContinuousLinearMap.adjoint (A x)).comp (C.comp (A x))) =
      0 := by
  refine ez.ext_incl fun z ↦ ?_
  rw [complexDerivMap_incl, fderiv_adjoint_comp_comp C h₀ hA]
  exact map_zero _

/-- **The second derivative of a quadratic family at the complex fields**, where its factor `A`
vanishes: `Ã(z̄)^* C̃ Ã(z') + Ã(z̄')^* C̃ Ã(z)`. -/
theorem complexDeriv₂Map_adjoint_comp_comp (hA : ContDiffAt ℝ 2 A 0) (z z' : Vz) :
    complexDeriv₂Map ez e e
        (fun x ↦ (ContinuousLinearMap.adjoint (A x)).comp (C.comp (A x))) z z' =
      e.adjoint e' (complexDerivMap ez e e' A (ez.conjₛₗ z)) ∘ₗ
          e'.extendHom e' (C : W →ₗ[ℝ] W) ∘ₗ complexDerivMap ez e e' A z' +
        e.adjoint e' (complexDerivMap ez e e' A (ez.conjₛₗ z')) ∘ₗ
          e'.extendHom e' (C : W →ₗ[ℝ] W) ∘ₗ complexDerivMap ez e e' A z := by
  have hA' := hA.differentiableAt two_ne_zero
  have hd : ContDiffAt ℝ 2 (fun x ↦ ContinuousLinearMap.adjoint (A x)) 0 :=
    ContDiffAt.comp (g := ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)) 0
      (ContinuousLinearEquiv.contDiff _).contDiffAt hA
  rw [complexDeriv₂Map_comp ez e e' e hd (contDiffAt_const.clm_comp hA), h₀,
    complexDerivMap_const_comp ez e e' C hA', complexDerivMap_const_comp ez e e' C hA',
    complexDerivMap_adjoint]
  simp

/-! ### The vertices of a quadratic family along a map of the fields -/

variable {β E : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : (β → E) → Z} (hΦ₀ : Φ 0 = 0)
include hΦ₀

/-- **The first vertices of a quadratic family vanish**, along a map `Φ` of the fields with
`Φ(0) = 0`. -/
theorem complexVertex_neg_adjoint_comp_comp (hA : DifferentiableAt ℝ A 0)
    (hΦ : DifferentiableAt ℝ Φ 0) (X : E) (w : β → ℂ) :
    complexVertex e e (fun b ↦ -((ContinuousLinearMap.adjoint (A (Φ b))).comp
      (C.comp (A (Φ b))))) X w = 0 := by
  have hAΦ : DifferentiableAt ℝ (fun b ↦ A (Φ b)) 0 :=
    DifferentiableAt.comp 0 (by rwa [hΦ₀]) hΦ
  rw [complexVertex, fderiv_fun_neg, fderiv_adjoint_comp_comp C (by rw [hΦ₀, h₀]) hAΦ, neg_zero,
    LinearMap.extendSingle_apply]
  simp

/-- **The second vertices of a quadratic family** along a map `Φ` of the fields with `Φ(0) = 0`:
`-(Ã(z̄)^* C̃ Ã(z') + Ã(z̄')^* C̃ Ã(z))` at the first Taylor coefficients `z`, `z'` of `Φ`; the
second coefficient of `Φ` does not enter. -/
theorem complexVertex₂_neg_adjoint_comp_comp (hA : ContDiffAt ℝ 2 A 0) (hΦ : ContDiffAt ℝ 2 Φ 0)
    (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e (fun b ↦ -((ContinuousLinearMap.adjoint (A (Φ b))).comp
      (C.comp (A (Φ b))))) X w w' =
      -(e.adjoint e' (complexDerivMap ez e e' A (ez.conjₛₗ (complexFieldDeriv ez Φ X w))) ∘ₗ
          e'.extendHom e' (C : W →ₗ[ℝ] W) ∘ₗ
            complexDerivMap ez e e' A (complexFieldDeriv ez Φ X w') +
        e.adjoint e' (complexDerivMap ez e e' A (ez.conjₛₗ (complexFieldDeriv ez Φ X w'))) ∘ₗ
          e'.extendHom e' (C : W →ₗ[ℝ] W) ∘ₗ
            complexDerivMap ez e e' A (complexFieldDeriv ez Φ X w)) := by
  rw [complexVertex₂_comp_complexFieldDeriv ez e e
    (G := fun z ↦ -((ContinuousLinearMap.adjoint (A z)).comp (C.comp (A z)))) .rfl
    (contDiffAt_adjoint_comp_comp C hA).neg hΦ hΦ₀, complexDerivMap_neg,
    complexDerivMap_adjoint_comp_comp ez e C h₀ (hA.differentiableAt two_ne_zero), neg_zero,
    LinearMap.zero_apply, add_zero, complexDeriv₂Map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
    complexDeriv₂Map_adjoint_comp_comp ez e e' C h₀ hA]

end CoreLean.WilsonLoop
