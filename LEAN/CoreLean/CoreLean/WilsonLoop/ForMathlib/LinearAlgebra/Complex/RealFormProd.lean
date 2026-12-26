module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap

/-!
# Products of real forms

Real forms `E` of `V` and `F` of `W` give the real form `E × F` of `V × W`, componentwise
(`RealForm.prod`): `(a + i b) = (a.1 + i b.1, a.2 + i b.2)`.  The complex extensions of the
inclusions and projections of the product are those of `V × W` (`RealForm.extendHom_inl`, …), and
the extension of a map of the functions given pointwise by a linear map, `LinearMap.compLeft`, is
given pointwise by the extension (`RealForm.pi_extendHom_compLeft`); a map into the `ℓᵖ`
functions, read as a map into the functions, has the same extension
(`RealForm.pi_extendHom_linearEquiv_comp`).  The pairs `(z, w)` of fields
on which the second-order part of the averages is read are fields with values in such a product.

## Main definitions

* `RealForm.prod e f`: `E × F` as a real form of `V × W`.

## Main statements

* `RealForm.prod_incl_apply`: the inclusion is componentwise.
* `RealForm.extendHom_inl`, `RealForm.extendHom_inr`, `RealForm.extendHom_fst`,
  `RealForm.extendHom_snd`: the extensions of the inclusions and projections.
* `RealForm.pi_extendHom_compLeft`: the extension of a pointwise map is pointwise.
* `RealForm.pi_extendHom_linearEquiv_comp`: maps into the `ℓᵖ` functions.
-/

@[expose] public section

namespace RealForm

section Prod

variable {E F V W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : RealForm E V)
  (f : RealForm F W)

/-- **The product of real forms is a real form of the product**: `E × F` in `V × W`,
componentwise, `(a, b) ↦ (a.1 + i b.1, a.2 + i b.2)`. -/
def prod : RealForm (E × F) (V × W) where
  equiv := (LinearEquiv.prodProdProdComm ℝ E F E F).trans (e.equiv.prodCongr f.equiv)
  equiv_apply_eq_add_I_smul a b := Prod.ext (e.equiv_apply_eq_add_I_smul a.1 b.1)
    (f.equiv_apply_eq_add_I_smul a.2 b.2)

@[simp]
theorem prod_incl_apply (a : E × F) : (e.prod f).incl a = (e.incl a.1, f.incl a.2) := by
  simp [incl_apply, prod]

/-- The extension of the inclusion `E → E × F` is the inclusion `V → V × W`. -/
@[simp]
theorem extendHom_inl : e.extendHom (e.prod f) (LinearMap.inl ℝ E F) = LinearMap.inl ℂ V W :=
  (e.eq_extendHom_of_incl _ fun a ↦ by simp).symm

/-- The extension of the inclusion `F → E × F` is the inclusion `W → V × W`. -/
@[simp]
theorem extendHom_inr : f.extendHom (e.prod f) (LinearMap.inr ℝ E F) = LinearMap.inr ℂ V W :=
  (f.eq_extendHom_of_incl _ fun a ↦ by simp).symm

/-- The extension of the projection `E × F → E` is the projection `V × W → V`. -/
@[simp]
theorem extendHom_fst : (e.prod f).extendHom e (LinearMap.fst ℝ E F) = LinearMap.fst ℂ V W :=
  ((e.prod f).eq_extendHom_of_incl _ fun a ↦ by simp).symm

/-- The extension of the projection `E × F → F` is the projection `V × W → W`. -/
@[simp]
theorem extendHom_snd : (e.prod f).extendHom f (LinearMap.snd ℝ E F) = LinearMap.snd ℂ V W :=
  ((e.prod f).eq_extendHom_of_incl _ fun a ↦ by simp).symm

end Prod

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
theorem pi_extendHom_linearEquiv_comp (p : ℝ≥0∞) (T : E₁ →ₗ[ℝ] WithLp p (∀ x, F x)) :
    e₁.extendHom (pi e) ((WithLp.linearEquiv p ℝ (∀ x, F x)).toLinearMap ∘ₗ T) =
      e₁.extendHom (piLp e p) T :=
  (e₁.eq_extendHom_of_incl _ fun a ↦ by rw [extendHom_incl]; rfl).symm

end WithLp

end RealForm
