module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# Complexifications of real representations

Let `E` be a real form of a complex vector space `V` (`RealForm`).  A complex representation `σ`
on `V` *complexifies* a real representation `ρ` on `E` if the inclusion `E → V` intertwines them
(`RealForm.IsComplexification`); equivalently, each `σ g` is the complex linear extension of
`ρ g` (`RealForm.isComplexification_iff_extend`).  The translations of the functions `X → V` (the
complex fields of a torus) complexify those of the functions `X → E` (the real fields), and those
of the `ℓ²` functions (`RealForm.isComplexification_translation`,
`RealForm.isComplexification_translationL2`).  This is the setting in which the traces of the real
Bloch blocks are sums of complex fibre traces (`Representation.fibreTrace`,
`ForMathlib/RepresentationTheory/BlochTrace.lean`; Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `RealForm.IsComplexification e ρ σ`: the inclusion `E → V` intertwines `ρ` and `σ`.

## Main statements

* `RealForm.isComplexification_iff_extend`: `σ g` is the extension of `ρ g` for every `g`.
* `RealForm.IsComplexification.ofLinearEquiv`: a complexification along `e` is one along
  `e.ofLinearEquiv f`, for the representation transported along `f`.
* `RealForm.IsComplexification.isIntertwiningMap_extendHom`: the complex extension of an
  intertwining map is intertwining, and `isIntertwiningMap_extendHom_iff` is the equivalence.
* `RealForm.isComplexification_translation`, `RealForm.isComplexification_translationL2`: the
  translations of the complex functions complexify those of the real functions, and those of the
  real `ℓ²` functions.
* `RealForm.IsComplexification.unique`: a complex representation complexifies at most one real
  representation along a real form.
* `RealForm.IsComplexification.eq_translationL2`,
  `RealForm.IsComplexification.isUnitary_of_translation`: a real representation complexified to
  the translations of the complex functions is the translation of the real `ℓ²` functions, so it
  is unitary.

## Implementation notes

Goes with `RealForm` (`LinearAlgebra/Complex/RealForm.lean`), and with it a Mathlib candidate,
next to the complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

namespace RealForm

section IsComplexification

variable {G E V : Type*} [Monoid G] [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]

/-- **`σ` complexifies the real representation `ρ`** along the real form `e`: the inclusion
`E → V` intertwines them, `incl (ρ g v) = σ g (incl v)`; equivalently `σ g` is the complex linear
extension of `ρ g` (`isComplexification_iff_extend`).  On a torus: the translations of the real
fields and of the complex fields (`isComplexification_translation`). -/
def IsComplexification (e : RealForm E V) (ρ : Representation ℝ G E)
    (σ : Representation ℂ G V) : Prop :=
  ∀ g v, e.incl (ρ g v) = σ g (e.incl v)

variable {e : RealForm E V} {ρ : Representation ℝ G E} {σ : Representation ℂ G V}

/-- `σ` complexifies `ρ` exactly when each `σ g` is the complex extension of `ρ g`. -/
theorem isComplexification_iff_extend : e.IsComplexification ρ σ ↔ ∀ g, e.extend (ρ g) = σ g :=
  ⟨fun h g ↦ (e.eq_extend_of_incl fun v ↦ (h g v).symm).symm,
    fun h g v ↦ by rw [← h, extend_incl]⟩

/-- **A complexification through a real linear equivalence**: if `σ` complexifies `ρ` along `e`,
it complexifies the representation `ρ` transported to `E'` along `e.ofLinearEquiv f`. -/
theorem IsComplexification.ofLinearEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (h : e.IsComplexification ρ σ) (f : E' ≃ₗ[ℝ] E) :
    (e.ofLinearEquiv f).IsComplexification (ρ.transport f.symm) σ := fun g v ↦ by
  simp [Representation.transport_apply, LinearEquiv.conj_apply, h g]

/-- **The complex extension of an intertwining map is intertwining**: if `σ` and `σ'` complexify
`ρ` and `ρ'` along `e` and `e'`, and `f` intertwines `ρ` and `ρ'`, its complex linear extension
`f̃` (`RealForm.extendHom`) intertwines `σ` and `σ'`.  At `U = 1` the operators of the levels
commute with all the translations, and so do their extensions to the complex fields. -/
theorem IsComplexification.isIntertwiningMap_extendHom {E' V' : Type*} [AddCommGroup E']
    [Module ℝ E'] [AddCommGroup V'] [Module ℂ V'] {e' : RealForm E' V'}
    {ρ' : Representation ℝ G E'} {σ' : Representation ℂ G V'} (h : e.IsComplexification ρ σ)
    (h' : e'.IsComplexification ρ' σ') {f : E →ₗ[ℝ] E'} (hf : ρ.IsIntertwiningMap ρ' f) :
    σ.IsIntertwiningMap σ' (e.extendHom e' f) := by
  refine Representation.isIntertwiningMap_iff_comp.2 fun g ↦ e.ext_incl fun a ↦ ?_
  simp only [LinearMap.comp_apply, ← h g a, extendHom_incl, ← h' g, hf.isIntertwining]

/-- **A real map intertwines exactly when its complex extension does**, for complexified
representations: the inclusion is injective. -/
theorem IsComplexification.isIntertwiningMap_extendHom_iff {E' V' : Type*} [AddCommGroup E']
    [Module ℝ E'] [AddCommGroup V'] [Module ℂ V'] {e' : RealForm E' V'}
    {ρ' : Representation ℝ G E'} {σ' : Representation ℂ G V'} (h : e.IsComplexification ρ σ)
    (h' : e'.IsComplexification ρ' σ') {f : E →ₗ[ℝ] E'} :
    σ.IsIntertwiningMap σ' (e.extendHom e' f) ↔ ρ.IsIntertwiningMap ρ' f :=
  ⟨fun hf ↦ ⟨fun g v ↦ e'.incl_injective (by
    rw [← extendHom_incl e, h, hf.isIntertwining, extendHom_incl, h'])⟩,
    h.isIntertwiningMap_extendHom h'⟩

/-- **The complex extension of an operator which commutes with `ρ` commutes with `σ`**
(`IsComplexification.isIntertwiningMap_extendHom`). -/
theorem IsComplexification.isIntertwiningMap_extend (h : e.IsComplexification ρ σ)
    {f : E →ₗ[ℝ] E} (hf : ρ.IsIntertwiningMap ρ f) : σ.IsIntertwiningMap σ (e.extend f) := by
  simpa using h.isIntertwiningMap_extendHom h hf

/-- **A real operator commutes with `ρ` exactly when its complex extension commutes with `σ`**
(`IsComplexification.isIntertwiningMap_extendHom_iff`). -/
theorem IsComplexification.isIntertwiningMap_extend_iff (h : e.IsComplexification ρ σ)
    {f : E →ₗ[ℝ] E} : σ.IsIntertwiningMap σ (e.extend f) ↔ ρ.IsIntertwiningMap ρ f := by
  simpa using h.isIntertwiningMap_extendHom_iff h

/-- **A complex representation complexifies at most one real representation** along a given real
form: the inclusion is injective. -/
theorem IsComplexification.unique {ρ' : Representation ℝ G E} (h : e.IsComplexification ρ σ)
    (h' : e.IsComplexification ρ' σ) : ρ = ρ' :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ e.incl_injective (by rw [h, h'])

end IsComplexification

section Translation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (H X : Type*) [AddCommGroup H] [AddAction H X]

/-- **The translations of the complex functions complexify those of the real functions**:
`Representation.translation ℂ V H X` complexifies `Representation.translation ℝ E H X` along
`RealForm.pi`. -/
theorem isComplexification_translation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : RealForm E V) :
    (pi fun _ : X ↦ e).IsComplexification (Representation.translation ℝ E H X)
      (Representation.translation ℂ V H X) :=
  fun _ _ ↦ rfl

/-- **The translations of the complex functions complexify those of the real `ℓ²` functions**:
`Representation.translation ℂ V H X` complexifies `Representation.translationL2 ℝ E H X` along
`RealForm.piLp`. -/
theorem isComplexification_translationL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : RealForm E V) :
    (piLp (fun _ : X ↦ e) 2).IsComplexification (Representation.translationL2 ℝ E H X)
      (Representation.translation ℂ V H X) :=
  fun _ _ ↦ rfl

/-- **A real representation complexified to the translations of the complex functions is the
translation of the real `ℓ²` functions** (`isComplexification_translationL2`,
`IsComplexification.unique`). -/
theorem IsComplexification.eq_translationL2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : RealForm E V}
    {ρ : Representation ℝ (Multiplicative H) (PiLp 2 fun _ : X ↦ E)}
    (h : (piLp (fun _ : X ↦ e) 2).IsComplexification ρ (Representation.translation ℂ V H X)) :
    ρ = Representation.translationL2 ℝ E H X :=
  h.unique (isComplexification_translationL2 H X e)

/-- **A real representation complexified to the translations of the complex functions is
unitary** on the `ℓ²` functions on a finite set: it is the translation of the real `ℓ²` functions
(`IsComplexification.eq_translationL2`, `Representation.isUnitary_translationL2`). -/
theorem IsComplexification.isUnitary_of_translation [Fintype X] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : RealForm E V}
    {ρ : Representation ℝ (Multiplicative H) (PiLp 2 fun _ : X ↦ E)}
    (h : (piLp (fun _ : X ↦ e) 2).IsComplexification ρ (Representation.translation ℂ V H X)) :
    ρ.IsUnitary := by
  rw [h.eq_translationL2]
  exact Representation.isUnitary_translationL2

end Translation

end RealForm
