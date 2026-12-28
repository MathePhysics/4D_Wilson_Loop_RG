module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormInner
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# Complex extensions of maps commuting with the translations

A real linear map `f` between the `ℓ²` functions `X → E₀` and `Y → E₁` on two sets acted on by a
group of translations `H`, valued in real inner product spaces, which commutes with the
translations (`Representation.translationL2`) has a complex linear extension along real forms
`E₀ ⊆ V₀`, `E₁ ⊆ V₁` which commutes with the translations of the complex functions
(`Representation.translation`), and so does the extension of its transpose `fᵀ`
(`LinearMap.adjoint`), the translations being unitary (`Representation.isUnitary_translationL2`).
On the fields of a lattice with values in `𝔤` and `𝔤^c` these are the operators at `U = 1` and
their transposes, whose Bloch fibres are their symbols (Supplement `S-sec:symbols`, "Symbols").

More generally, a complex representation `σ` on a complexification is *unitary for the extended
inner product* when `(σ g)^* = σ g⁻¹` (`RealForm.IsUnitary`), as the complexifications of unitary
real representations are (`RealForm.IsComplexification.isUnitary`), the translations among them
(`RealForm.isUnitary_translation`).  The adjoint `RealForm.adjoint` of a complex linear map
intertwining such representations intertwines them in the other direction
(`Representation.IsIntertwiningMap.realFormAdjoint`); for the translations,
`Representation.IsIntertwiningMap.realFormAdjoint_translation`.

## Main definitions

* `RealForm.IsUnitary e σ`: `σ` is unitary for the extended inner product.

## Main statements

* `RealForm.isUnitary_iff`: it is unitarity on the inner product space `RealForm.WithInner`.
* `RealForm.IsComplexification.isUnitary`: the complexification of a unitary representation is
  unitary for the extended inner product; `RealForm.isUnitary_translation`: so are the
  translations of the complex fields.
* `Representation.IsIntertwiningMap.realFormAdjoint`,
  `Representation.IsIntertwiningMap.realFormAdjoint_translation`: the adjoint of a complex map
  intertwining representations unitary for the extended inner products, or the complex
  translations, is intertwining.
* `Representation.IsIntertwiningMap.extendHom_translationL2`: the extension of `f` commutes with
  the complex translations.
* `Representation.IsIntertwiningMap.extendHom_adjoint_translationL2`: so does the extension of
  `fᵀ`.

## Implementation notes

Goes with `RealForm` (`LinearAlgebra/Complex/RealForm.lean`), and with it a Mathlib candidate,
next to the complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

namespace RealForm

section Unitary

variable {G E V : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V] {e : RealForm E V}
  {ρ : Representation ℝ G E} {σ : Representation ℂ G V}

/-- **A complex representation unitary for the extended inner product** of a complexification:
`(σ g)^* = σ g⁻¹`, with the adjoint `RealForm.adjoint`.  It is `Representation.IsUnitary` for the
extended inner product (`RealForm.isUnitary_iff`), written without transporting `σ` to
`RealForm.WithInner`. -/
def IsUnitary (e : RealForm E V) (σ : Representation ℂ G V) : Prop :=
  ∀ g, e.adjoint e (σ g) = σ g⁻¹

/-- **Unitarity for the extended inner product is unitarity on the inner product space
`RealForm.WithInner`** of the transported representation. -/
theorem isUnitary_iff : e.IsUnitary σ ↔ (σ.transport e.toWithInner).IsUnitary := by
  refine ⟨fun h g v w ↦ ?_, fun h g ↦ e.toWithInner.conj.injective ?_⟩
  · have hg : (σ.transport e.toWithInner g).adjoint = σ.transport e.toWithInner g⁻¹ := by
      rw [Representation.transport_apply, Representation.transport_apply, ← h g,
        linearMap_adjoint_conj]
    rw [← LinearMap.adjoint_inner_right, hg, Representation.inv_self_apply]
  · rw [← linearMap_adjoint_conj, ← Representation.transport_apply, h.adjoint_eq,
      Representation.transport_apply]

/-- **The complexification of a unitary representation is unitary for the extended inner
product**: `σ g` is the extension of `ρ g` (`RealForm.isComplexification_iff_extend`), whose
adjoint is the extension of `(ρ g)ᵀ = ρ g⁻¹` (`RealForm.adjoint_extendHom`,
`Representation.IsUnitary.adjoint_eq`). -/
theorem IsComplexification.isUnitary (h : e.IsComplexification ρ σ) (hρ : ρ.IsUnitary) :
    e.IsUnitary σ := fun g ↦ by
  rw [← isComplexification_iff_extend.1 h, ← isComplexification_iff_extend.1 h, ← extendHom_self,
    adjoint_extendHom, hρ.adjoint_eq, extendHom_self]

end Unitary

/-- **The translations of the complex fields are unitary** for the extended `ℓ²` inner product:
they are the complexification of the translations of the real `ℓ²` fields
(`RealForm.isComplexification_translationL2`), which are unitary
(`Representation.isUnitary_translationL2`). -/
theorem isUnitary_translation (H X : Type*) [AddCommGroup H] [AddAction H X] [Fintype X]
    {E₀ V₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [AddCommGroup V₀] [Module ℂ V₀] (e₀ : RealForm E₀ V₀) :
    (piLp (fun _ : X ↦ e₀) 2).IsUnitary (Representation.translation ℂ V₀ H X) :=
  (isComplexification_translationL2 H X e₀).isUnitary Representation.isUnitary_translationL2

end RealForm

namespace Representation.IsIntertwiningMap

open RealForm

section Complexification

variable {G E E' V V' : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {e : RealForm E V}
  {e' : RealForm E' V'} {σ : Representation ℂ G V} {σ' : Representation ℂ G V'} {T : V →ₗ[ℂ] V'}

/-- **The adjoint of a complex map intertwining representations unitary for the extended inner
products is intertwining**: it is the adjoint of the transported map on the inner product spaces
(`RealForm.isUnitary_iff`, `Representation.IsIntertwiningMap.adjoint`,
`Representation.isIntertwiningMap_transport_iff`).  The complexifications of
unitary real representations are unitary (`RealForm.IsComplexification.isUnitary`). -/
theorem realFormAdjoint (hT : σ.IsIntertwiningMap σ' T) (h : e.IsUnitary σ)
    (h' : e'.IsUnitary σ') :
    σ'.IsIntertwiningMap σ (e.adjoint e' T) := by
  have hT' := ((isIntertwiningMap_transport_iff e.toWithInner e'.toWithInner).2 hT).adjoint
    (isUnitary_iff.1 h) (isUnitary_iff.1 h')
  rw [linearMap_adjoint_arrowCongr] at hT'
  exact (isIntertwiningMap_transport_iff _ _).1 hT'

end Complexification

variable {H X Y E₀ E₁ V₀ V₁ : Type*} [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [NormedAddCommGroup E₁]
  [InnerProductSpace ℝ E₁] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (e₀ : RealForm E₀ V₀) (e₁ : RealForm E₁ V₁)
  {f : PiLp 2 (fun _ : X ↦ E₀) →ₗ[ℝ] PiLp 2 (fun _ : Y ↦ E₁)}

/-- **The complex extension of a map commuting with the translations commutes with the complex
translations** (`RealForm.isComplexification_translationL2`,
`RealForm.IsComplexification.isIntertwiningMap_extendHom`). -/
theorem extendHom_translationL2
    (hf : (translationL2 ℝ E₀ H X).IsIntertwiningMap (translationL2 ℝ E₁ H Y) f) :
    (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₁ H Y)
      ((piLp (fun _ : X ↦ e₀) 2).extendHom (piLp (fun _ : Y ↦ e₁) 2) f) :=
  (isComplexification_translationL2 H X e₀).isIntertwiningMap_extendHom
    (isComplexification_translationL2 H Y e₁) hf

/-- **The complex extension of the transpose of a map commuting with the translations commutes
with the complex translations**: the translations are unitary (`isUnitary_translationL2`), so the
transpose commutes with them (`Representation.IsIntertwiningMap.adjoint`). -/
theorem extendHom_adjoint_translationL2 [Fintype X] [Fintype Y] [FiniteDimensional ℝ E₀]
    [FiniteDimensional ℝ E₁]
    (hf : (translationL2 ℝ E₀ H X).IsIntertwiningMap (translationL2 ℝ E₁ H Y) f) :
    (translation ℂ V₁ H Y).IsIntertwiningMap (translation ℂ V₀ H X)
      ((piLp (fun _ : Y ↦ e₁) 2).extendHom (piLp (fun _ : X ↦ e₀) 2) f.adjoint) :=
  extendHom_translationL2 e₁ e₀ (hf.adjoint isUnitary_translationL2 isUnitary_translationL2)

/-- **The adjoint of a complex map commuting with the translations commutes with them**, for the
extended `ℓ²` inner products of the fields (`IsIntertwiningMap.realFormAdjoint`,
`RealForm.isUnitary_translation`). -/
theorem realFormAdjoint_translation [Fintype X] [Fintype Y] [FiniteDimensional ℝ E₀]
    [FiniteDimensional ℝ E₁] {T : (X → V₀) →ₗ[ℂ] (Y → V₁)}
    (hT : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₁ H Y) T) :
    (translation ℂ V₁ H Y).IsIntertwiningMap (translation ℂ V₀ H X)
      ((piLp (fun _ : X ↦ e₀) 2).adjoint (piLp (fun _ : Y ↦ e₁) 2) T) :=
  hT.realFormAdjoint (isUnitary_translation H X e₀) (isUnitary_translation H Y e₁)

end Representation.IsIntertwiningMap
