module

public import CoreLean.WilsonLoop.Core.BareFibreIntegrand
public import CoreLean.WilsonLoop.Core.ConfigFamily
public import CoreLean.WilsonLoop.Core.CosetOperatorTranslation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant

/-!
# The families of the bare torus are covariant under all the translations

Supplement `S-sec:symbols`, "Symbols": the one-loop integrand of a family `b ↦ A(e^{ib})` of the
bare torus is read through the Bloch fibres of its derivatives
(`blochFibreIntegrand_apply_eq_trace_blochFibre`) when the family is covariant under all the
translations of the fields `b`.  The configuration `e^{i τ_g b}` of a field translated through a
homomorphism `φ : H →+ T` (for instance the top lattice `T^{(n+1)}` acting on a finer lattice of
the tower by the centres of its cells) is the translate `θ_{-φ g} e^{ib}`
(`toConfig_expField_translation_hom`), and the configurations `e^{ib}` have their values in `G`.
So the family of a map of the configurations covariant at the gauge fields
(`IsGaugeTranslationCovariant`), such as a map built from the data of a step, is covariant
(`IsGaugeTranslationCovariant.bareMapFamily_translation`).  The case `φ = id` of a map covariant
at every configuration (`IsTranslationCovariant`) is
`IsTranslationCovariant.bareFamily_translation`; the value at `b = 0` of such a family, with its
inverse, commutes with the translations (`isIntertwiningMap_ringInverse_bareFamily_zero`).

The translations of the complex forms of the bare torus (`complexBondTranslationRep`,
`complexSiteTranslationRep` through `id`) are the translations `Representation.translation` of the
functions on the bonds (`AddAction.prodSnd`) and on the sites (`complexBondTranslationRep_id`,
`complexSiteTranslationRep_id`), which have the fundamental charts
`(AddAction.FundamentalChart.self _).prodSnd (Fin 4)` and `AddAction.FundamentalChart.self _`.

## Main statements

* `IsTranslationCovariant.isCovariantNear_configFamily`: the family `x ↦ A(c(x))` of a covariant
  map along a map `c` into the configurations which carries the translations of the fields to
  those of the configurations near `x₀` is covariant near `x₀`.
* `LatticeSymm.fieldEquiv_translation_neg_toAdd`: the translations `τ_g` of the fields are the
  lattice symmetries `θ_{-g}`.
* `toConfig_expField_translation_hom`: `e^{i τ_g b} = θ_{-φ g} e^{ib}`;
  `toConfig_expField_translation`: the case `φ = id`.
* `IsGaugeTranslationCovariant.bareMapFamily_translation`,
  `IsGaugeTranslationCovariant.isCovariantNear_bareMapFamily`: the family of a map covariant at the
  gauge fields is covariant under the translations through `φ`.
* `IsTranslationCovariant.bareMapFamily_translation`,
  `IsTranslationCovariant.bareFamily_translation`: `A(e^{i τ_g b}) = σ(g) A(e^{ib}) ρ(g)⁻¹`;
  `IsTranslationCovariant.isCovariantNear_bareMapFamily`,
  `IsTranslationCovariant.isCovariantNear_bareFamily`: the same as `IsCovariantNear` at `b = 0`.
* `isIntertwiningMap_ringInverse_bareFamily_zero`: `A(1)⁻¹` commutes with the translations if
  `A(1)` does.
* `complexBondTranslationRep_id`, `complexSiteTranslationRep_id`,
  `isComplexification_bondTranslationRep_id`, `isComplexification_siteTranslationRep_id`: the
  translations of the complex forms are `Representation.translation`.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension
open scoped LieSpace

/-! ### Families along covariant maps into the configurations -/

section Family

variable {N n : ℕ} {H : Type*} [AddCommGroup H] {φ : H →+ Site n} {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {τ : Representation ℝ (Multiplicative H) E} {ρ : Representation ℝ (Multiplicative H) V}
  {σ : Representation ℝ (Multiplicative H) W}

/-- **The family of a covariant map along a covariant map into the configurations is covariant**
(`Representation.IsCovariantNear`): if `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` and
`c(τ_g x) = θ_{-φ g} c(x)` near `x₀`, then `x ↦ A(c(x))` (`configFamily`) is covariant near
`x₀`. -/
theorem IsTranslationCovariant.isCovariantNear_configFamily {A : Config N n → V →ₗ[ℝ] W}
    (hA : IsTranslationCovariant φ ρ σ A) {c : E → Config N n} {x₀ : E}
    (hc : ∀ g, ∀ᶠ x in nhds x₀, c (τ g x) = translate (c x) (-φ g.toAdd)) :
    τ.IsCovariantNear ρ σ (configFamily c A) x₀ :=
  fun g ↦ (hc g).mono fun x hx ↦ by
    rw [coe_configFamily, coe_configFamily, hx]
    exact hA.apply_translate g _

end Family

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ}

/-! ### The families of the bare torus under the translations through a homomorphism -/

section Hom

variable {H : Type*} [AddCommGroup H] (φ : H →+ Site K)

/-- **The configuration of a field translated through `φ` is the translated configuration**:
`e^{i τ_g b} = θ_{-φ g} e^{ib}`, `(τ_g b)(μ, x) = b(μ, φ g + x)` the translation of the fields of
the bonds through `φ` (`bondAddAction`) and `θ_t U = U(· - t)` that of the configurations. -/
theorem toConfig_expField_translation_hom (g : Multiplicative H)
    (b : Fin 4 × Site K → LieSpace hG) :
    (expField hG 1 (letI := bondAddAction φ
      translation ℝ (LieSpace hG) H (Fin 4 × Site K) g b)).toConfig =
      translate (expField hG 1 b).toConfig (-φ g.toAdd) := by
  funext μ x
  simp only [GField.toConfig_apply, expField_apply, StraightExtension.translate,
    translation_apply, AddAction.prodSnd_vadd, AddAction.compHom_vadd_def, vadd_eq_add,
    sub_neg_eq_add, add_comm x, Pi.one_apply]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {A : Config N K → V →ₗ[ℝ] W}

/-- **The family of a map covariant at the gauge fields is covariant under the translations of
the fields through `φ`**: if `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` at the configurations `U` with
values in `G` (`IsGaugeTranslationCovariant`), then `A(e^{i τ_g b}) = σ(g) A(e^{ib}) ρ(g)⁻¹`
(`toConfig_expField_translation_hom`): the configurations `e^{ib}` have their values in `G`. -/
theorem IsGaugeTranslationCovariant.bareMapFamily_translation
    (hA : IsGaugeTranslationCovariant G φ ρ σ A) (g : Multiplicative H)
    (b : Fin 4 × Site K → LieSpace hG) :
    (bareMapFamily hG A (letI := bondAddAction φ
      translation ℝ (LieSpace hG) H (Fin 4 × Site K) g b) : V →ₗ[ℝ] W) =
      ρ.linHom σ g (bareMapFamily hG A b) := by
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap,
    toConfig_expField_translation_hom]
  exact hA.apply_translate g fun μ x ↦ (expField hG 1 b μ x).2

/-- **The family of a map covariant at the gauge fields is covariant near `0`**
(`Representation.IsCovariantNear`, `IsGaugeTranslationCovariant.bareMapFamily_translation`),
under the translations of the fields through `φ`. -/
theorem IsGaugeTranslationCovariant.isCovariantNear_bareMapFamily [NeZero K]
    (hA : IsGaugeTranslationCovariant G φ ρ σ A) :
    letI := bondAddAction φ
    (translation ℝ (LieSpace hG) H (Fin 4 × Site K)).IsCovariantNear ρ σ (bareMapFamily hG A) 0 :=
  fun g ↦ .of_forall (hA.bareMapFamily_translation hG φ g)

end Hom

/-! ### The families of the bare torus under all the translations -/

attribute [local instance] AddAction.prodSnd

/-- **The translations of the fields of the bonds are those of the lattice symmetries**:
`(τ_g b)(μ, x) = b(μ, g + x)` is the action `θ_{-g}` of the translation by `-g`
(`LatticeSymm.fieldEquiv`). -/
theorem LatticeSymm.fieldEquiv_translation_neg_toAdd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Multiplicative (Site K)) (b : Fin 4 × Site K → E) :
    (LatticeSymm.translation (-g.toAdd)).fieldEquiv E b =
      Representation.translation ℝ E (Site K) (Fin 4 × Site K) g b := by
  funext c
  rw [LatticeSymm.fieldEquiv_translation]
  change (1 : ℝ) • b (c.1, -(-g.toAdd) + c.2) = b (g.toAdd +ᵥ c)
  rw [one_smul, neg_neg]
  rfl

/-- **The configuration of a translated field is the translated configuration**:
`e^{i τ_g b} = θ_{-g} e^{ib}`, `(τ_g b)(μ, x) = b(μ, g + x)` the translation of the fields of the
bonds and `θ_t U = U(· - t)` that of the configurations (`toConfig_expField_translation_hom` for
`φ = id`). -/
theorem toConfig_expField_translation (g : Multiplicative (Site K))
    (b : Fin 4 × Site K → LieSpace hG) :
    (expField hG 1 (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b)).toConfig =
      translate (expField hG 1 b).toConfig (-g.toAdd) :=
  toConfig_expField_translation_hom hG (AddMonoidHom.id (Site K)) g b

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ (Multiplicative (Site K)) V} {A : Config N K → Module.End ℝ V}

/-- **The family of a covariant map on the bare torus is covariant under all the translations of
the fields**: `A(e^{i τ_g b}) = σ(g) A(e^{ib}) ρ(g)⁻¹`
(`IsGaugeTranslationCovariant.bareMapFamily_translation` for `φ = id`). -/
theorem IsTranslationCovariant.bareMapFamily_translation {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {σ : Representation ℝ (Multiplicative (Site K)) W}
    {A : Config N K → V →ₗ[ℝ] W} (hA : IsTranslationCovariant (AddMonoidHom.id (Site K)) ρ σ A)
    (g : Multiplicative (Site K)) (b : Fin 4 × Site K → LieSpace hG) :
    (bareMapFamily hG A (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) :
        V →ₗ[ℝ] W) = ρ.linHom σ g (bareMapFamily hG A b) :=
  hA.isGaugeTranslationCovariant.bareMapFamily_translation hG (AddMonoidHom.id (Site K)) g b

/-- The family of a covariant map on the bare torus is covariant near `b = 0`
(`Representation.IsCovariantNear`; `IsGaugeTranslationCovariant.isCovariantNear_bareMapFamily`
for `φ = id`). -/
theorem IsTranslationCovariant.isCovariantNear_bareMapFamily [NeZero N] [NeZero K] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {σ : Representation ℝ (Multiplicative (Site K)) W} {A : Config N K → V →ₗ[ℝ] W}
    (hA : IsTranslationCovariant (AddMonoidHom.id (Site K)) ρ σ A) :
    (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ
      (bareMapFamily hG A) 0 :=
  hA.isGaugeTranslationCovariant.isCovariantNear_bareMapFamily hG (AddMonoidHom.id (Site K))

/-- **The family of a covariant operator on the bare torus is covariant under all the translations
of the fields**: `A(e^{i τ_g b}) = ρ(g) A(e^{ib}) ρ(g)⁻¹` (`toConfig_expField_translation`). -/
theorem IsTranslationCovariant.bareFamily_translation
    (hA : IsTranslationCovariant (AddMonoidHom.id (Site K)) ρ ρ A) (g : Multiplicative (Site K))
    (b : Fin 4 × Site K → LieSpace hG) :
    (bareFamily hG A (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : V →ₗ[ℝ] V) =
      ρ.linHom ρ g (bareFamily hG A b) :=
  hA.bareMapFamily_translation hG g b

/-- The family of a covariant operator on the bare torus is covariant near `b = 0`
(`Representation.IsCovariantNear`). -/
theorem IsTranslationCovariant.isCovariantNear_bareFamily [NeZero N] [NeZero K]
    (hA : IsTranslationCovariant (AddMonoidHom.id (Site K)) ρ ρ A) :
    (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K)).IsCovariantNear ρ ρ
      (bareFamily hG A) 0 :=
  hA.isCovariantNear_bareMapFamily hG

/-- **The inverse of the value at `b = 0` of a family is the inverse of `A(1)`**, as a linear map
(`bareFamily_zero`, `ContinuousLinearMap.coe_ringInverse`). -/
theorem coe_ringInverse_bareFamily_zero (A : Config N K → Module.End ℝ V) :
    ((Ring.inverse (bareFamily hG A 0) : V →L[ℝ] V) : V →ₗ[ℝ] V) = Ring.inverse (A 1) := by
  rw [bareFamily_zero]
  exact ContinuousLinearMap.coe_ringInverse _

/-- **The inverse of the value at `b = 0` of a family commutes with the translations if `A(1)`
does** (`coe_ringInverse_bareFamily_zero`, `IsIntertwiningMap.ringInverse`); for a covariant
family, `A(1)` does (`IsTranslationCovariant.isIntertwiningMap_apply_one`). -/
theorem isIntertwiningMap_ringInverse_bareFamily_zero {Γ : Type*} [Monoid Γ]
    {ρ : Representation ℝ Γ V} (hA : ρ.IsIntertwiningMap ρ (A 1)) :
    ρ.IsIntertwiningMap ρ ((Ring.inverse (bareFamily hG A 0) : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  rw [coe_ringInverse_bareFamily_zero]
  exact hA.ringInverse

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
  isComplexification_bondTranslationRep _ hG

/-- The real `ℓ²` `0`-forms of the bare torus with their translations are a real form of the
complex functions on the sites with the translations of `Representation.translation`
(`isComplexification_siteTranslationRep`, `complexSiteTranslationRep_id`). -/
theorem isComplexification_siteTranslationRep_id :
    (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).IsComplexification
      (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (translation ℂ (G.lieCSubmodule hG) (Site K) (Site K)) :=
  isComplexification_siteTranslationRep _ hG

end CoreLean.WilsonLoop
