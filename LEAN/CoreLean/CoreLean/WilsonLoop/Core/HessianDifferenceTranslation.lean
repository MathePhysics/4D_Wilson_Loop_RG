module

public import CoreLean.WilsonLoop.Core.CosetOperatorTranslation
public import CoreLean.WilsonLoop.Core.HessianDifference
public import CoreLean.WilsonLoop.Core.HessianTranslation
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHom
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# The Hessian difference commutes with the translations

The current, the gauge defect and the operator `M_j(U)` of the defect form are covariant under all
the translations of the torus, at every configuration.  At `U = 1`, which every translation fixes,
the Hessian difference with an independent current is a map of the current which commutes with
them.

## Main statements

* `projForm1L2_current_translate`: the current commutes with the translations.
* `gaugeDefectL2_translate`, `hessianDefect_translate`: so do the gauge defect and `M_j(U)`.
* `isIntertwiningMap_hessianDefect_one`: `j ↦ M_j(1)` commutes with the translations.
* `isIntertwiningMap_hessianDifferenceOperator`: `M ↦ K` commutes with the symmetries of the gauge
  derivative and of the gauge parameter.

## References

* Supplement `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-sec:symbols`; Core
  `eq:gauge-defect`, `def:current`.
-/

@[expose] public section

open LinearMap Representation
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.PairConcrete

open _root_.CoreLean.StraightExtension

/-- **The gauge defect commutes with the translations** (Core `eq:gauge-defect`). -/
theorem defect1_translate {N n : ℕ} [NeZero n] (U : Config N n) (t : Site n) (l : Form0 N n)
    (A : Form1 N n) : defect1 (translate U t) (fun x ↦ l (x - t)) (translateForm t A) =
      translateForm t (defect1 U l A) := by
  funext μ x
  simp only [defect1, LinearMap.mk₂_apply, translateForm_apply, StraightExtension.translate,
    sub_add_eq_add_sub]

end CoreLean.PairConcrete

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

section Translations

variable {H : Type*} [AddCommGroup H] {φ : H →+ Site n}

omit [NeZero n] in
private theorem valForm1L2_bondTranslationRep_eq_translateForm (g : Multiplicative H)
    (A : LieSpace.L2 hG (Fin 4 × Site n)) :
    LieSpace.valForm1L2 hG n (bondTranslationRep φ hG g A) =
      translateForm (-φ g.toAdd) (LieSpace.valForm1L2 hG n A) :=
  funext fun μ ↦ funext fun x ↦ by
    rw [translateForm_apply, sub_neg_eq_add, add_comm]
    rfl

omit [NeZero n] in
private theorem projForm1L2_translateForm (g : Multiplicative H) (A : Form1 N n) :
    LieSpace.projForm1L2 hG n (translateForm (-φ g.toAdd) A) =
      bondTranslationRep φ hG g (LieSpace.projForm1L2 hG n A) := by
  refine WithLp.ofLp_injective 2 (funext fun b ↦ ?_)
  rw [LieSpace.ofLp_projForm1L2_apply, translateForm_apply, sub_neg_eq_add, add_comm]
  rfl

/-- **The current commutes with the translations** (`current_translate`), on the `𝔤`-valued
forms. -/
theorem projForm1L2_current_translate (a : ℂ) (U : Config N n) (g : Multiplicative H) :
    LieSpace.projForm1L2 hG n (current a hG (translate U (-φ g.toAdd))) =
      bondTranslationRep φ hG g (LieSpace.projForm1L2 hG n (current a hG U)) := by
  rw [current_translate, projForm1L2_translateForm]

/-- **The gauge defect commutes with the translations**, on the `𝔤`-valued forms. -/
theorem gaugeDefectL2_translate (U : Config N n) (g : Multiplicative H)
    (l : LieSpace.L2 hG (Site n)) (A : LieSpace.L2 hG (Fin 4 × Site n)) :
    gaugeDefectL2 hG (translate U (-φ g.toAdd)) (siteTranslationRep φ hG g l)
        (bondTranslationRep φ hG g A) =
      bondTranslationRep φ hG g (gaugeDefectL2 hG U l A) := by
  have hl : LieSpace.valL2 hG (Site n) (siteTranslationRep φ hG g l) =
      fun x ↦ LieSpace.valL2 hG (Site n) l (x - -φ g.toAdd) := funext fun x ↦ by
    rw [sub_neg_eq_add, add_comm]
    rfl
  rw [gaugeDefectL2_apply, hl, valForm1L2_bondTranslationRep_eq_translateForm,
    PairConcrete.defect1_translate, gaugeDefectL2_apply, projForm1L2_translateForm]

/-- **The operator of the defect form commutes with the translations** (Supplement
`S-eq:hessian-defect`): `M_{θj}(θU) = θ M_j(U) θ⁻¹`. -/
theorem hessianDefect_translate (U : Config N n) (g : Multiplicative H)
    (J : LieSpace.L2 hG (Fin 4 × Site n)) :
    hessianDefect hG (translate U (-φ g.toAdd)) (bondTranslationRep φ hG g J) =
      (siteTranslationRep φ hG).linHom (bondTranslationRep φ hG) g (hessianDefect hG U J) := by
  refine eq_linHom_apply_iff.2 (LinearMap.ext fun l ↦ ext_inner_left ℝ fun A ↦ ?_)
  obtain ⟨A, rfl⟩ : ∃ A', bondTranslationRep φ hG g A' = A :=
    ⟨bondTranslationRep φ hG g⁻¹ A, Representation.self_inv_apply _ _ _⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inner_hessianDefect, gaugeDefectL2_translate,
    isUnitary_bondTranslationRep, isUnitary_bondTranslationRep, inner_hessianDefect]

/-- **At `U = 1` the operator of the defect form commutes with the translations.** -/
theorem isIntertwiningMap_hessianDefect_one :
    (bondTranslationRep φ hG).IsIntertwiningMap
      ((siteTranslationRep φ hG).linHom (bondTranslationRep φ hG))
      (hessianDefect hG (1 : Config N n)) :=
  ⟨fun g J ↦ hessianDefect_translate hG 1 g J⟩

end Translations

/-- **The Hessian difference commutes with the symmetries of its data**: if the gauge derivative
`D` and the gauge parameter `φ` intertwine two unitary representations, so does `M ↦ K`. -/
theorem isIntertwiningMap_hessianDifferenceOperator {K E F : Type*} [Group K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ρ : Representation ℝ K E}
    {σ : Representation ℝ K F} (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) {D : F →ₗ[ℝ] E}
    {φ : E →ₗ[ℝ] F} (hD : σ.IsIntertwiningMap ρ D) (hφ : ρ.IsIntertwiningMap σ φ) :
    (σ.linHom ρ).IsIntertwiningMap (ρ.linHom ρ) (hessianDifferenceOperator D φ) := by
  refine ⟨fun g M ↦ ?_⟩
  have h₁ := hφ.linHom_apply_eq g
  have h₂ := (hφ.adjoint hρ hσ).linHom_apply_eq g
  have h₃ := hD.linHom_apply_eq g
  have h₄ := (hD.adjoint hσ hρ).linHom_apply_eq g
  have h₅ := hσ.adjoint_linHom_apply hρ g M
  simp only [hessianDifferenceOperator_apply, map_sub, map_add, map_smul,
    linHom_comp (σ := σ), linHom_comp (σ := ρ), h₁, h₂, h₃, h₄, h₅]

end CoreLean.WilsonLoop
