module

public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHom

/-!
# Families of maps of the configurations covariant under the translations

Supplement `S-sec:symbols`, "Cosets" and "Symbols": the operators of the levels at a
configuration `U` are covariant under the translations of the torus,
`A(θ_{-t} U) = θ_t A(U) θ_t⁻¹` for every `t` and every `U`.  At a configuration fixed by some
translations this is the commutation with them that the coset machinery uses; along the family
`b ↦ A(e^{ib})` of the bare torus (`IsTranslationCovariant.bareFamily_translation`) it is the
covariance under all the translations which puts the one-loop integrand in the Bloch form of its
fibres (`blochFibreIntegrand_apply_eq_trace_blochFibre`).

A family `A` of maps indexed by the configurations is **covariant** (`IsTranslationCovariant`) if
`A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` for all `g` and `U`, `θ_t U = U(· - t)` the translation of the
configurations (`StraightExtension.translate`).  Covariant families are closed under the
operations by which the operators of the cosets are built: sums, composites, adjoints (for
unitary translations), `Ring.inverse`, and the constant maps which commute with the translations
(`Representation.linHom_comp`, `Representation.ringInverse_linHom_apply`, …).  The operators of
the levels and of the cosets are covariant (`Core/CosetOperatorTranslation.lean`).

## Main definitions

* `IsTranslationCovariant φ ρ σ A`: `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹`.
* `IsGaugeTranslationCovariant G φ ρ σ A`: the same at the configurations with values in `G`;
  `IsTranslationCovariant.isGaugeTranslationCovariant`.

## Main statements

* `compressL2_comp_translationL2`, `compressForm1L2_comp_bondTranslationRep`,
  `compressForm01L2_comp_siteTranslationRep`: the compressions of maps which commute with the
  translations commute with them.
* `isIntertwiningMap_siteTranslationRep_id`, `isIntertwiningMap_bondTranslationRep_id`: the
  translations of the torus commute with those through `φ`.
* `IsTranslationCovariant.const`, `.add`, `.sub`, `.comp`, `.ringInverse`,
  `IsTranslationCovariant.adjoint`: the closure properties.
* `IsTranslationCovariant.isIntertwiningMap_apply`,
  `IsTranslationCovariant.isIntertwiningMap_apply_one`: at a configuration fixed by the
  translations, such as `1`, a covariant family commutes with them.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Function LinearMap Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {H : Type*} [AddCommGroup H]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The compressions of covariant maps -/

section Compress

/-- **The compressions of two maps intertwined by a translation are intertwined by it**: if
`T' (A(g +ᵥ ·)) = (T A)(g +ᵥ ·)`, then `proj ∘ T' ∘ val` and `proj ∘ T ∘ val` are intertwined by
the translation `g` of the `𝔤`-valued `ℓ²` functions (`Representation.translationL2`). -/
theorem compressL2_comp_translationL2 {X Y : Type*} [instX : AddAction H X] [instY : AddAction H Y]
    {T T' : (X → Mat) →ₗ[ℝ] (Y → Mat)} (g : Multiplicative H)
    (hT : ∀ A, T' (fun x ↦ A (g.toAdd +ᵥ x)) = fun y ↦ T A (g.toAdd +ᵥ y)) :
    LieSpace.compressL2 hG T' ∘ₗ translationL2 ℝ (LieSpace hG) H X g =
      translationL2 ℝ (LieSpace hG) H Y g ∘ₗ LieSpace.compressL2 hG T :=
  LinearMap.ext fun f ↦ WithLp.ofLp_injective 2 <| funext fun y ↦ by
    change LieSpace.proj hG (T' (fun x ↦ LieSpace.valL2 hG X f (g.toAdd +ᵥ x)) y) =
      LieSpace.proj hG (T (LieSpace.valL2 hG X f) (g.toAdd +ᵥ y))
    rw [hT]

variable {n' : ℕ} (φ : H →+ Site n) (φ' : H →+ Site n')

/-- **The compressions of two maps of the `1`-forms intertwined by a translation are intertwined
by it** (`compressL2_comp_translationL2` for the translations of the bonds). -/
theorem compressForm1L2_comp_bondTranslationRep {T T' : Form1 N n →ₗ[ℝ] Form1 N n'}
    (g : Multiplicative H)
    (hT : ∀ B, T' (fun μ x ↦ B μ (φ g.toAdd + x)) = fun μ x ↦ T B μ (φ' g.toAdd + x)) :
    LieSpace.compressForm1L2 hG T' ∘ₗ bondTranslationRep φ hG g =
      bondTranslationRep φ' hG g ∘ₗ LieSpace.compressForm1L2 hG T := by
  rw [LieSpace.compressForm1L2_eq_compressL2, LieSpace.compressForm1L2_eq_compressL2]
  exact compressL2_comp_translationL2 (instX := bondAddAction φ) (instY := bondAddAction φ') g
    fun A ↦ congrArg Function.uncurry (hT (Function.curry A))

/-- **The compressions of two maps from the `0`-forms to the `1`-forms intertwined by a
translation are intertwined by it** (`compressL2_comp_translationL2`). -/
theorem compressForm01L2_comp_siteTranslationRep {T T' : Form0 N n →ₗ[ℝ] Form1 N n'}
    (g : Multiplicative H)
    (hT : ∀ l, T' (fun x ↦ l (φ g.toAdd + x)) = fun μ x ↦ T l μ (φ' g.toAdd + x)) :
    LieSpace.compressForm01L2 hG T' ∘ₗ siteTranslationRep φ hG g =
      bondTranslationRep φ' hG g ∘ₗ LieSpace.compressForm01L2 hG T := by
  rw [LieSpace.compressForm01L2_eq_compressL2, LieSpace.compressForm01L2_eq_compressL2]
  exact compressL2_comp_translationL2 (instX := siteAddAction φ) (instY := bondAddAction φ') g
    fun l ↦ congrArg Function.uncurry (hT l)

end Compress

/-! ### The translations of the torus commute with those through `φ` -/

section Commute

variable (hG) (φ : H →+ Site n)

/-- **The translations of the torus commute with the translations through `φ`** on the `0`-forms
(the torus is commutative). -/
theorem isIntertwiningMap_siteTranslationRep_id (g : Multiplicative (Site n)) :
    (siteTranslationRep φ hG).IsIntertwiningMap (siteTranslationRep φ hG)
      (siteTranslationRep (.id (Site n)) hG g) :=
  ⟨fun k v ↦ by
    change siteTranslationRep (.id _) hG g (siteTranslationRep (.id _) hG (.ofAdd (φ k.toAdd)) v) =
      siteTranslationRep (.id _) hG (.ofAdd (φ k.toAdd)) (siteTranslationRep (.id _) hG g v)
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]⟩

/-- **The translations of the torus commute with the translations through `φ`** on the `1`-forms
(the torus is commutative). -/
theorem isIntertwiningMap_bondTranslationRep_id (g : Multiplicative (Site n)) :
    (bondTranslationRep φ hG).IsIntertwiningMap (bondTranslationRep φ hG)
      (bondTranslationRep (.id (Site n)) hG g) :=
  ⟨fun k v ↦ by
    change bondTranslationRep (.id _) hG g (bondTranslationRep (.id _) hG (.ofAdd (φ k.toAdd)) v) =
      bondTranslationRep (.id _) hG (.ofAdd (φ k.toAdd)) (bondTranslationRep (.id _) hG g v)
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]⟩

end Commute

/-! ### Covariant families -/

section Covariant

variable {W W' W'' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
  [AddCommGroup W''] [Module ℝ W''] (φ : H →+ Site n) (ρ : Representation ℝ (Multiplicative H) W)
  (σ : Representation ℝ (Multiplicative H) W') {τ : Representation ℝ (Multiplicative H) W''}

/-- **A family of maps of the configurations covariant under the translations through `φ`**
(Supplement `S-sec:symbols`, "Cosets"): `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` for all `g` and `U`,
`θ_t U = U(· - t)` the translation of the configurations (`StraightExtension.translate`).  For
`ρ`, `σ` the translations of the forms, `(σ(g) B)(x) = B(φ g + x)`, this is
`A(θ_t U) θ_t = θ_t A(U)` for the translations `θ_t` of the forms, as for `D_U` and `Δ(U)`. -/
@[mk_iff]
structure IsTranslationCovariant (A : Config N n → W →ₗ[ℝ] W') : Prop where
  /-- `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹`. -/
  apply_translate (g : Multiplicative H) (U : Config N n) :
    A (translate U (-φ g.toAdd)) = ρ.linHom σ g (A U)

variable {φ ρ σ} {A B : Config N n → W →ₗ[ℝ] W'}

namespace IsTranslationCovariant

/-- A map which commutes with the translations is a covariant constant family. -/
theorem const {f : W →ₗ[ℝ] W'} (hf : ρ.IsIntertwiningMap σ f) :
    IsTranslationCovariant φ ρ σ fun _ : Config N n ↦ f :=
  ⟨fun g _ ↦ (hf.linHom_apply_eq g).symm⟩

variable (φ ρ) in
/-- The identity is a covariant family. -/
theorem one : IsTranslationCovariant φ ρ ρ fun _ : Config N n ↦ (1 : Module.End ℝ W) :=
  IsTranslationCovariant.const (isIntertwiningMap_id ρ)

theorem add (hA : IsTranslationCovariant φ ρ σ A) (hB : IsTranslationCovariant φ ρ σ B) :
    IsTranslationCovariant φ ρ σ (A + B) :=
  ⟨fun g U ↦ by simp only [Pi.add_apply, hA.apply_translate, hB.apply_translate, map_add]⟩

theorem sub (hA : IsTranslationCovariant φ ρ σ A) (hB : IsTranslationCovariant φ ρ σ B) :
    IsTranslationCovariant φ ρ σ (A - B) :=
  ⟨fun g U ↦ by simp only [Pi.sub_apply, hA.apply_translate, hB.apply_translate, map_sub]⟩

/-- The composite of covariant families is covariant (`Representation.linHom_comp`). -/
theorem comp {A' : Config N n → W' →ₗ[ℝ] W''} (hA' : IsTranslationCovariant φ σ τ A')
    (hA : IsTranslationCovariant φ ρ σ A) :
    IsTranslationCovariant φ ρ τ fun U ↦ A' U ∘ₗ A U :=
  ⟨fun g U ↦ by rw [hA'.apply_translate, hA.apply_translate, linHom_comp]⟩

/-- `Ring.inverse` of a covariant family of endomorphisms is covariant
(`Representation.ringInverse_linHom_apply`). -/
theorem ringInverse {A : Config N n → Module.End ℝ W} (hA : IsTranslationCovariant φ ρ ρ A) :
    IsTranslationCovariant φ ρ ρ fun U ↦ Ring.inverse (A U) :=
  ⟨fun g U ↦ by rw [hA.apply_translate, ringInverse_linHom_apply]⟩

/-- **At a configuration fixed by the translations, a covariant family commutes with them**. -/
theorem isIntertwiningMap_apply (hA : IsTranslationCovariant φ ρ σ A) {U : Config N n}
    (hU : ∀ g : H, translate U (φ g) = U) : ρ.IsIntertwiningMap σ (A U) :=
  ⟨fun g v ↦ by
    have h := eq_linHom_apply_iff.1 (hA.apply_translate g U)
    rw [← map_neg, hU] at h
    exact LinearMap.congr_fun h v⟩

/-- **At the configuration `U = 1` a covariant family commutes with the translations.** -/
theorem isIntertwiningMap_apply_one (hA : IsTranslationCovariant φ ρ σ A) :
    ρ.IsIntertwiningMap σ (A 1) :=
  hA.isIntertwiningMap_apply fun _ ↦ rfl

end IsTranslationCovariant

/-- The covariance of the adjoints, for unitary translations
(`Representation.IsUnitary.adjoint_linHom_apply`). -/
theorem IsTranslationCovariant.adjoint {V V' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {ρ : Representation ℝ (Multiplicative H) V}
    {σ : Representation ℝ (Multiplicative H) V'} {A : Config N n → V →ₗ[ℝ] V'}
    (hA : IsTranslationCovariant φ ρ σ A) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    IsTranslationCovariant φ σ ρ fun U ↦ (A U).adjoint :=
  ⟨fun g U ↦ by rw [hA.apply_translate, hρ.adjoint_linHom_apply hσ]⟩

variable (G φ ρ σ) in
/-- **A family of maps of the configurations covariant at the gauge fields under the translations
through `φ`** (Core `thm:unit-lattice`(iv); Supplement `S-sec:symbols`, "Cosets"):
`A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` for all `g` and the configurations `U` with values in `G`
(`LatticeKappa.IsGField`).  This is the covariance of the maps built from the data of a step,
which are defined at the gauge fields only; a covariant family (`IsTranslationCovariant`) is
covariant at the gauge fields (`IsTranslationCovariant.isGaugeTranslationCovariant`). -/
structure IsGaugeTranslationCovariant (A : Config N n → W →ₗ[ℝ] W') : Prop where
  /-- `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` at the gauge fields `U`. -/
  apply_translate (g : Multiplicative H) {U : Config N n} (hU : LatticeKappa.IsGField G U) :
    A (translate U (-φ g.toAdd)) = ρ.linHom σ g (A U)

/-- **A covariant family is covariant at the gauge fields.** -/
theorem IsTranslationCovariant.isGaugeTranslationCovariant (hA : IsTranslationCovariant φ ρ σ A) :
    IsGaugeTranslationCovariant G φ ρ σ A :=
  ⟨fun g U _ ↦ hA.apply_translate g U⟩

end Covariant


end CoreLean.WilsonLoop
