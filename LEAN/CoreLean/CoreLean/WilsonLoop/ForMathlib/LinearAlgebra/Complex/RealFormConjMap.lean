module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormConj
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The conjugation of a real form and the extensions of real maps

## Main statements

* `RealForm.extendHom_conjₛₗ`: the complex extension of a real map commutes with the conjugations.
* `RealForm.sesqExtend_inner_extendHom_adjoint_comp_comp`: the sesquilinear extension of the form of
  `Tᵀ K T` from a complex bilinear extension of the form of `K`.
-/

@[expose] public section

namespace RealForm

/-- **The complex extension of a real map commutes with the conjugations.** -/
theorem extendHom_conjₛₗ {E V E' V' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E'] [Module ℝ E'] [AddCommGroup V'] [Module ℂ V']
    (e : RealForm E V) (e' : RealForm E' V') (T : E →ₗ[ℝ] E') (v : V) :
    e.extendHom e' T (e.conjₛₗ v) = e'.conjₛₗ (e.extendHom e' T v) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  simp only [conjₛₗ_equiv, extendHom_equiv, map_neg]

/-- **The form of a compressed operator at the complex vectors**: if a complex bilinear form `β`
extends the form `⟪b, K a⟫` of a real operator, then the sesquilinear extension of the form of
`Tᵀ K T` is `β` at the values of `T`, the second conjugated. -/
theorem sesqExtend_inner_extendHom_adjoint_comp_comp {V W V₁ W₁ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₁] [Module ℂ W₁] (e : RealForm V V₁) (e' : RealForm W W₁) (T : V →ₗ[ℝ] W)
    {K : Module.End ℝ W} {β : W₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    (hβ : ∀ a b, β (e'.incl a) (e'.incl b) = (inner ℝ b (K a) : ℝ)) (x y : V₁) :
    e.sesqExtend (innerₗ V) (e.extendHom e (T.adjoint ∘ₗ K ∘ₗ T) x) y =
      β (e.extendHom e' T x) (e'.conjₛₗ (e.extendHom e' T y)) := by
  have h : e.sesqExtend (innerₗ V) ∘ₗ e.extendHom e (T.adjoint ∘ₗ K ∘ₗ T) =
      (β ∘ₗ e.extendHom e' T).compl₂ (e'.conjₛₗ.comp (e.extendHom e' T)) :=
    e.sesq_ext e fun a b ↦ by
      simp only [LinearMap.comp_apply, RealForm.extendHom_incl, RealForm.sesqExtend_incl_incl,
        LinearMap.compl₂_apply, RealForm.conjₛₗ_incl, hβ, innerₗ_apply_apply,
        LinearMap.adjoint_inner_left, real_inner_comm (T b)]
  exact DFunLike.congr_fun (LinearMap.congr_fun h x) y

end RealForm
