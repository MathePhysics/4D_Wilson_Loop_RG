import CoreLean.WilsonLoop.Core.BareFibreIntegrand
import CoreLean.WilsonLoop.Core.TranslationCovariance

/-!
# The families of the bare torus are covariant under all the translations

Supplement `S-sec:symbols`, "Symbols": the one-loop integrand of a family `b ↦ A(e^{ib})` of the
bare torus is read through the Bloch fibres of its derivatives
(`blochFibreIntegrand_apply_eq_trace_blochFibre`) when the family is covariant under all the
translations of the fields `b`.  The configuration `e^{i τ_g b}` of a translated field is the
translate of `e^{ib}` (`toConfig_expField_translation`), so that the family of an operator of the
configurations covariant under the translations (`IsTranslationCovariant`) is covariant
(`IsTranslationCovariant.bareFamily_translation`), and its value at `b = 0`, with its inverse,
commutes with the translations
(`IsTranslationCovariant.isIntertwiningMap_ringInverse_bareFamily_zero`).

The translations of the complex forms of the bare torus (`complexBondTranslationRep`,
`complexSiteTranslationRep` through `id`) are the translations `Representation.translation` of the
functions on the bonds (`AddAction.prodSnd`) and on the sites (`complexBondTranslationRep_id`,
`complexSiteTranslationRep_id`), which have the fundamental charts
`(AddAction.FundamentalChart.self _).prodSnd (Fin 4)` and `AddAction.FundamentalChart.self _`.

## Main statements

* `toConfig_expField_translation`: `e^{i τ_g b} = θ_{-g} e^{ib}`.
* `IsTranslationCovariant.bareFamily_translation`: `A(e^{i τ_g b}) = ρ(g) A(e^{ib}) ρ(g)⁻¹`.
* `IsTranslationCovariant.isIntertwiningMap_ringInverse_bareFamily_zero`: `A(1)⁻¹` commutes with
  the translations.
* `complexBondTranslationRep_id`, `complexSiteTranslationRep_id`,
  `isComplexification_bondTranslationRep_id`, `isComplexification_siteTranslationRep_id`: the
  translations of the complex forms are `Representation.translation`.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols").
-/

open Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ}

/-- **The configuration of a translated field is the translated configuration**:
`e^{i τ_g b} = θ_{-g} e^{ib}`, `(τ_g b)(μ, x) = b(μ, g + x)` the translation of the fields of the
bonds and `θ_t U = U(· - t)` that of the configurations. -/
theorem toConfig_expField_translation (g : Multiplicative (Site K))
    (b : Fin 4 × Site K → LieSpace hG) :
    (expField hG 1 (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b)).toConfig =
      translate (expField hG 1 b).toConfig (-g.toAdd) := by
  funext μ x
  simp only [GField.toConfig_apply, expField_apply, StraightExtension.translate,
    translation_apply, AddAction.prodSnd_vadd, vadd_eq_add, sub_neg_eq_add, add_comm x,
    Pi.one_apply]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ (Multiplicative (Site K)) V} {A : Config N K → Module.End ℝ V}

/-- **The family of a covariant operator on the bare torus is covariant under all the translations
of the fields**: `A(e^{i τ_g b}) = ρ(g) A(e^{ib}) ρ(g)⁻¹` (`toConfig_expField_translation`). -/
theorem IsTranslationCovariant.bareFamily_translation
    (hA : IsTranslationCovariant (AddMonoidHom.id (Site K)) ρ ρ A) (g : Multiplicative (Site K))
    (b : Fin 4 × Site K → LieSpace hG) :
    (bareFamily hG A (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : V →ₗ[ℝ] V) =
      ρ.linHom ρ g (bareFamily hG A b) := by
  simp only [bareFamily, LinearMap.coe_toContinuousLinearMap, toConfig_expField_translation]
  exact hA.apply_translate g _

/-- **The inverse of the value at `b = 0` of a covariant family commutes with the translations**:
`A(1)` does, `1` being fixed by them (`IsTranslationCovariant.isIntertwiningMap_apply`). -/
theorem IsTranslationCovariant.isIntertwiningMap_ringInverse_bareFamily_zero
    (hA : IsTranslationCovariant (AddMonoidHom.id (Site K)) ρ ρ A) :
    ρ.IsIntertwiningMap ρ ((Ring.inverse (bareFamily hG A 0) : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  have h : ((Ring.inverse (bareFamily hG A 0) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      Ring.inverse (bareFamily hG A 0 : V →ₗ[ℝ] V) :=
    map_ringInverse (Module.End.toContinuousLinearMap V).symm _
  rw [h, bareFamily_zero, LinearMap.coe_toContinuousLinearMap]
  exact (hA.isIntertwiningMap_apply fun _ ↦ rfl).ringInverse

variable (K)

/-- **The translations of the complex `1`-forms of the bare torus are the translations of the
functions on the bonds** (`AddAction.prodSnd`), which have the fundamental chart
`(AddAction.FundamentalChart.self _).prodSnd (Fin 4)`. -/
theorem complexBondTranslationRep_id :
    complexBondTranslationRep (AddMonoidHom.id (Site K)) hG =
      translation ℂ (G.lieCSubmodule hG) (Site K) (Fin 4 × Site K) :=
  rfl

/-- **The translations of the complex `0`-forms of the bare torus are the translations of the
functions on the sites**, which have the fundamental chart `AddAction.FundamentalChart.self _`. -/
theorem complexSiteTranslationRep_id :
    complexSiteTranslationRep (AddMonoidHom.id (Site K)) hG =
      translation ℂ (G.lieCSubmodule hG) (Site K) (Site K) :=
  rfl

/-- The real `ℓ²` `1`-forms of the bare torus with their translations are a real form of the
complex functions on the bonds with the translations of `Representation.translation`
(`isComplexification_bondTranslationRep`, `complexBondTranslationRep_id`). -/
theorem isComplexification_bondTranslationRep_id :
    (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).IsComplexification
      (bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (translation ℂ (G.lieCSubmodule hG) (Site K) (Fin 4 × Site K)) :=
  complexBondTranslationRep_id hG K ▸ isComplexification_bondTranslationRep _ hG

/-- The real `ℓ²` `0`-forms of the bare torus with their translations are a real form of the
complex functions on the sites with the translations of `Representation.translation`
(`isComplexification_siteTranslationRep`, `complexSiteTranslationRep_id`). -/
theorem isComplexification_siteTranslationRep_id :
    (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).IsComplexification
      (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (translation ℂ (G.lieCSubmodule hG) (Site K) (Site K)) :=
  complexSiteTranslationRep_id hG K ▸ isComplexification_siteTranslationRep _ hG

end CoreLean.WilsonLoop
