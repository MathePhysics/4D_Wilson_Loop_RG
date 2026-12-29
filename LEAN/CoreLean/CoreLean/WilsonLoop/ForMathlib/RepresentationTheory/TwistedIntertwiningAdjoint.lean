module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationTranslation
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TwistedIntertwining

/-!
# The adjoints of twisted intertwining maps

Let `σ`, `σ'` be complexifications of unitary representations of a finite abelian group `H`.  If
a complex linear map `T` shifts the isotypic components by the character `ψ`
(`Representation.IsTwistedIntertwiningMap`), its adjoint for the extended inner products
(`RealForm.adjoint`) shifts them by `-ψ`, the conjugate character
(`Representation.IsTwistedIntertwiningMap.realFormAdjoint`): taking adjoints in
`σ'(-h) T = ψ(-h) T σ(-h)` gives `T^* σ'(h) = conj ψ(-h) σ(h) T^*`, and `|ψ(-h)| = 1`.  For the
translations of the `ℓ²` fields of finite sets this is
`Representation.IsTwistedIntertwiningMap.realFormAdjoint_translation`.

This is the twisted case of `Representation.IsIntertwiningMap.realFormAdjoint`: the adjoint of a
map which shifts the quasi-momenta by `p` shifts them by `-p` (Supplement `S-sec:symbols`,
"Symbols").

## Main statements

* `AddChar.mul_conj_apply`: the values of a character of a finite group are unitary.
* `Representation.IsTwistedIntertwiningMap.realFormAdjoint`: the adjoint of a `ψ`-twisted map
  between complexifications of unitary representations is `-ψ`-twisted.
* `Representation.IsTwistedIntertwiningMap.realFormAdjoint_translation`: the same for the complex
  translations of the fields.
-/

@[expose] public section

open scoped ComplexConjugate

/-- **The values of a character of a finite group are unitary**: `ψ(x) ψ̄(x) = 1`. -/
theorem AddChar.mul_conj_apply {G : Type*} [Finite G] [AddCommGroup G] (ψ : AddChar G ℂ) (x : G) :
    ψ x * conj (ψ x) = 1 := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

namespace Representation.IsTwistedIntertwiningMap

open RealForm

variable {H E E' V V' : Type*} [AddCommGroup H] [Finite H] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {e : RealForm E V} {e' : RealForm E' V'} {σ : Representation ℂ (Multiplicative H) V}
  {σ' : Representation ℂ (Multiplicative H) V'} {ψ : AddChar H ℂ} {T : V →ₗ[ℂ] V'}

/-- **The adjoint of a twisted map between representations unitary for the extended inner products
is twisted by the conjugate character**: `σ'(-h) T = ψ(-h) T σ(-h)` gives
`T^* σ'(h) = conj ψ(-h) σ(h) T^*` by taking adjoints (`RealForm.adjoint_comp`,
`RealForm.adjoint_smul`, `RealForm.IsUnitary`), and `ψ(-h) conj ψ(-h) = 1` on a finite group.
The complexifications of unitary real representations are unitary
(`RealForm.IsComplexification.isUnitary`). -/
theorem realFormAdjoint (hT : σ.IsTwistedIntertwiningMap σ' ψ T) (h : e.IsUnitary σ)
    (h' : e'.IsUnitary σ') :
    σ'.IsTwistedIntertwiningMap σ (-ψ) (e.adjoint e' T) := by
  refine ⟨fun g w ↦ ?_⟩
  have hc : σ' (Multiplicative.ofAdd (-g)) ∘ₗ T =
      ψ (-g) • (T ∘ₗ σ (Multiplicative.ofAdd (-g))) :=
    LinearMap.ext fun v ↦ hT.isTwistedIntertwining (-g) v
  have ha := congrArg (e.adjoint e') hc
  rw [adjoint_comp e e' e', adjoint_smul, adjoint_comp e e e', h, h', ← ofAdd_neg, neg_neg] at ha
  have hw := LinearMap.congr_fun ha w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hw
  rw [AddChar.neg_apply, hw, smul_smul, AddChar.mul_conj_apply, one_smul]

variable {X Y E₀ E₁ V₀ V₁ : Type*} [AddAction H X] [AddAction H Y] [Fintype X] [Fintype Y]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (e₀ : RealForm E₀ V₀) (e₁ : RealForm E₁ V₁)

/-- **The adjoint of a map which shifts the quasi-momenta of the fields by `ψ` shifts them by
`-ψ`**, for the extended `ℓ²` inner products of the fields (`realFormAdjoint`): the translations
of the real `ℓ²` fields are unitary (`isUnitary_translationL2`). -/
theorem realFormAdjoint_translation {T : (X → V₀) →ₗ[ℂ] (Y → V₁)}
    (hT : (translation ℂ V₀ H X).IsTwistedIntertwiningMap (translation ℂ V₁ H Y) ψ T) :
    (translation ℂ V₁ H Y).IsTwistedIntertwiningMap (translation ℂ V₀ H X) (-ψ)
      ((piLp (fun _ : X ↦ e₀) 2).adjoint (piLp (fun _ : Y ↦ e₁) 2) T) :=
  hT.realFormAdjoint (isUnitary_translation H X e₀) (isUnitary_translation H Y e₁)

end Representation.IsTwistedIntertwiningMap
