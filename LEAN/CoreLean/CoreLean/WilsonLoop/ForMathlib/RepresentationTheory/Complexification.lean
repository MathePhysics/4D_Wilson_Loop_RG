import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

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
* `RealForm.isComplexification_translation`, `RealForm.isComplexification_translationL2`: the
  translations of the complex functions complexify those of the real functions, and those of the
  real `ℓ²` functions.
-/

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

end Translation

end RealForm
