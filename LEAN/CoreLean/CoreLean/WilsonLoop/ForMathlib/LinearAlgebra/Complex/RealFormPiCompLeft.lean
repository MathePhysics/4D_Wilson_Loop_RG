module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap

/-!
# Complex extensions of pointwise maps of functions

For real forms `e` of `V` and `e'` of `V'`, the map `a ↦ g ∘ a` of the functions on `X` given
pointwise by `g : E → E'` (`LinearMap.compLeft`) extends to the pointwise map of the extension
`g̃` (`RealForm.pi_extendHom_compLeft`).  A map into the `ℓᵖ` functions, read as a map into the
functions, has the same extension (`RealForm.extendHom_pi_linearEquiv_comp`), the real forms
`pi e` and `piLp e p` having the same complex space.

## Main statements

* `RealForm.pi_extendHom_compLeft`: the extension of a pointwise map is pointwise.
* `RealForm.extendHom_pi_linearEquiv_comp`: maps into the `ℓᵖ` functions.

## Implementation notes

These belong next to `RealForm.pi_extendHom_funLeft` (`RealFormPiFunLeft.lean`) and
`RealForm.piLp_extendHom` (`RealFormPiMap.lean`); they are kept in this small file to spare the
rebuild of the many modules that import those, until a batch rebuilds them anyway.
-/

@[expose] public section

namespace RealForm

section CompLeft

variable {X E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V)
  (e' : RealForm E' V')

/-- **The extension of a pointwise map is pointwise**: the map `a ↦ g ∘ a` of the functions on `X`
extends to `u ↦ g̃ ∘ u`. -/
@[simp]
theorem pi_extendHom_compLeft (g : E →ₗ[ℝ] E') :
    (pi fun _ : X ↦ e).extendHom (pi fun _ : X ↦ e') (LinearMap.compLeft g X) =
      LinearMap.compLeft (e.extendHom e' g) X :=
  ((pi fun _ : X ↦ e).eq_extendHom_of_incl _ fun a ↦ funext fun x ↦ by simp).symm

end CompLeft

section WithLp

open scoped ENNReal

variable {X E₁ V₁ : Type*} {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  {W : X → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [AddCommGroup E₁]
  [Module ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁] (e₁ : RealForm E₁ V₁)
  (e : ∀ x, RealForm (F x) (W x))

/-- **A map into the `ℓᵖ` functions read as a map into the functions has the same extension**: the
real forms `pi e` and `piLp e p` have the same complex space (`piLp_extendHom` for the source). -/
@[simp]
theorem extendHom_pi_linearEquiv_comp (p : ℝ≥0∞) (T : E₁ →ₗ[ℝ] WithLp p (∀ x, F x)) :
    e₁.extendHom (pi e) ((WithLp.linearEquiv p ℝ (∀ x, F x)).toLinearMap ∘ₗ T) =
      e₁.extendHom (piLp e p) T :=
  (e₁.eq_extendHom_of_incl _ fun a ↦ by rw [extendHom_incl]; rfl).symm

end WithLp

end RealForm
