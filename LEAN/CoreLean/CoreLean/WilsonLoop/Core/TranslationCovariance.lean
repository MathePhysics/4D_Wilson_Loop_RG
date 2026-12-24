module

public import CoreLean.WilsonLoop.Core.CosetFeynmanGauge
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHom

@[expose] public section

/-!
# The covariance of the operators of the configurations under all the translations

Supplement `S-sec:symbols`, "Cosets" and "Symbols": the operators of the levels at a
configuration `U` (the covariant derivative `D_U`, the Hessian `𝐇 = Δ(U)`) are covariant under the
translations of the torus, `D_{θ_{-t} U} = θ_t D_U θ_t⁻¹` for every `t` and every `U` (Core
`def:differences`, `def:hessian`: `D0L_translate`, `hessLin_translate`), and so are the operators
of the cosets built from them (`cosetGhostOperator`, `cosetFeynmanOperator`,
`cosetFeynmanGaugeOperator`, `cosetSchurHessian`, `cosetFeynmanGaugeFactor`).  At a
configuration fixed by some translations this is the commutation with them that the coset
machinery uses; along the family `b ↦ A(e^{ib})` of the bare torus
(`IsTranslationCovariant.bareFamily_translation`) it is the covariance under all the translations
which puts the one-loop integrand in the Bloch form of its fibres
(`blochFibreIntegrand_apply_eq_trace_blochFibre`).

A family `A` of maps indexed by the configurations is **covariant** (`IsTranslationCovariant`) if
`A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` for all `g` and `U`, `θ_t U = U(· - t)` the translation of the
configurations (`StraightExtension.translate`).  Covariant families are closed under the
operations by which the operators of the cosets are built: sums, composites, adjoints (for
unitary translations), `Ring.inverse`, and the constant maps which commute with the translations
(`Representation.linHom_comp`, `Representation.ringInverse_linHom_apply`, …).

## Main definitions

* `IsTranslationCovariant φ ρ σ A`: `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹`.

## Main statements

* `isTranslationCovariant_covariantDerivative`, `isTranslationCovariant_levelHessian`: `D_U` and
  `𝐇 = Δ(U)` are covariant.
* `isTranslationCovariant_cosetGhostOperator`, `isTranslationCovariant_cosetFeynmanOperator`,
  `isTranslationCovariant_cosetFeynmanGaugeOperator`, `isTranslationCovariant_cosetSchurHessian`,
  `isTranslationCovariant_cosetFeynmanGaugeFactor`: so are the operators of the cosets.
* `IsTranslationCovariant.isIntertwiningMap_apply`,
  `IsTranslationCovariant.isIntertwiningMap_apply_one`: at a configuration fixed by the
  translations, such as `1`, a covariant family commutes with them.
* `IsTranslationCovariant.bareFamily_translation`: on the bare torus, the family
  `b ↦ A(e^{ib})` is covariant under the translations of the fields `b`.
* `complexBondTranslationRep_id`, `complexSiteTranslationRep_id`: the translations of the complex
  forms through `id` are `Representation.translation` for the translations of the bonds
  (`AddAction.prodSnd`) and of the sites.

## References

* Core `def:differences`, `def:hessian`; Supplement `S-sec:symbols` ("Cosets", "Symbols").
-/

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

end Covariant

/-! ### The operators of the levels and of the cosets -/

section Operators

variable (hG) (φ : H →+ Site n)

/-- **The covariant derivative is covariant under all the translations** (Core
`def:differences`; `D0L_translate`): `D_{θ_{-t} U} = θ_t D_U θ_t⁻¹`. -/
theorem isTranslationCovariant_covariantDerivative (a : ℂ) :
    IsTranslationCovariant φ (siteTranslationRep φ hG) (bondTranslationRep φ hG)
      (covariantDerivative hG a (n := n)) :=
  ⟨fun g U ↦ eq_linHom_apply_iff.2 <| compressForm01L2_comp_siteTranslationRep φ φ g fun l ↦ by
    have hl : (fun x ↦ l (φ g.toAdd + x)) = fun x ↦ l (x - -φ g.toAdd) :=
      funext fun x ↦ by rw [sub_neg_eq_add, add_comm]
    change SequenceOperators.D0L a _ _ = fun μ x ↦ SequenceOperators.D0L a U l μ _
    rw [hl, D0L_translate]
    funext μ x
    rw [translateForm_apply, sub_neg_eq_add, add_comm]⟩

variable [NeZero n] [Fintype H] (ψ₀ : AddChar H ℂ)

/-- **The ghost operator of the cosets `Dᵀ D + P₀` is covariant under all the translations**:
`D` is covariant, and `P₀` commutes with the translations. -/
theorem isTranslationCovariant_cosetGhostOperator :
    IsTranslationCovariant φ (siteTranslationRep φ hG) (siteTranslationRep φ hG)
      (cosetGhostOperator hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp hD).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The projection of the cosets `Π̃ = D (Dᵀ D + P₀)⁻¹ Dᵀ` is covariant under all the
translations.** -/
theorem isTranslationCovariant_cosetRangeProj :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetRangeProj hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  hD.comp ((isTranslationCovariant_cosetGhostOperator hG φ ψ₀).ringInverse.comp
    (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))

/-- `1 - Π̃` is covariant under all the translations. -/
theorem isTranslationCovariant_one_sub_cosetRangeProj :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      fun U : Config N n ↦ 1 - cosetRangeProj hG φ ψ₀ U :=
  (IsTranslationCovariant.one φ _).sub (isTranslationCovariant_cosetRangeProj hG φ ψ₀)

variable [NeZero N]

omit [Fintype H] in
/-- **The Hessian is covariant under all the translations** (Core `def:hessian`;
`hessLin_translate`): `Δ(θ_{-t} U) = θ_t Δ(U) θ_t⁻¹`. -/
theorem isTranslationCovariant_levelHessian :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (levelHessian hG (n := n)) :=
  ⟨fun g U ↦ eq_linHom_apply_iff.2 <| compressForm1L2_comp_bondTranslationRep φ φ g fun B ↦ by
    have hB : (fun μ x ↦ B μ (φ g.toAdd + x)) = translateForm (-φ g.toAdd) B :=
      funext fun μ ↦ funext fun x ↦ by rw [translateForm_apply, sub_neg_eq_add, add_comm]
    change hessLin 1 hG one_ne_zero _ _ = fun μ x ↦ hessLin 1 hG one_ne_zero U B μ _
    rw [hB, hessLin_translate]
    funext μ x
    rw [translateForm_apply, sub_neg_eq_add, add_comm]⟩

/-- **The Feynman operator of the cosets `(1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` is covariant under
all the translations.** -/
theorem isTranslationCovariant_cosetFeynmanOperator :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetFeynmanOperator hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  have hP := isTranslationCovariant_one_sub_cosetRangeProj hG φ ψ₀
  (((hP.adjoint isUnitary_bondTranslationRep isUnitary_bondTranslationRep).comp
    ((isTranslationCovariant_levelHessian hG φ).comp hP)).add
    (hD.comp (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The Feynman gauge operator of the cosets `𝐇 + D Dᵀ + Q₀` is covariant under all the
translations.** -/
theorem isTranslationCovariant_cosetFeynmanGaugeOperator :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetFeynmanGaugeOperator hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  ((isTranslationCovariant_levelHessian hG φ).add
    (hD.comp (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The Schur Hessian of the cosets `𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ 𝐇` is covariant under all the
translations.** -/
theorem isTranslationCovariant_cosetSchurHessian :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetSchurHessian hG φ ψ₀ (n := n)) :=
  have hH := isTranslationCovariant_levelHessian hG φ
  have hP := isTranslationCovariant_one_sub_cosetRangeProj hG φ ψ₀
  hH.sub (hH.comp (hP.comp ((isTranslationCovariant_cosetFeynmanOperator hG φ ψ₀).ringInverse.comp
    ((hP.adjoint isUnitary_bondTranslationRep isUnitary_bondTranslationRep).comp hH))))

/-- **The factor `1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D` of the Feynman gauge determinant on the `0`-forms is
covariant under all the translations.** -/
theorem isTranslationCovariant_cosetFeynmanGaugeFactor :
    IsTranslationCovariant φ (siteTranslationRep φ hG) (siteTranslationRep φ hG)
      (cosetFeynmanGaugeFactor hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  have hΓ := (isTranslationCovariant_cosetGhostOperator hG φ ψ₀).ringInverse
  (IsTranslationCovariant.one φ _).add (hΓ.comp (hΓ.comp
    ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp
      ((isTranslationCovariant_cosetSchurHessian hG φ ψ₀).comp hD))))

end Operators

end CoreLean.WilsonLoop
