module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend

/-!
# The complex bilinear extension of a real bilinear map on real forms

Let `E₁` and `E₂` be real forms of complex vector spaces `V₁` and `V₂` (`RealForm`).  A real
bilinear map `f : E₁ → E₂ → M` to a complex vector space `M` has a unique complex bilinear
extension `f̃ : V₁ → V₂ → M` with `f̃ (incl a) (incl b) = f a b` (`RealForm.extendLinear₂`): the
complex linear extension `RealForm.extendLinear` in the second variable, then in the first.  The
second derivatives of the maps of the real fields, extended to the complex fields, are of this
kind; with values in a third real form `E'` of `V'` one extends `incl ∘ f`.

## Main definitions

* `RealForm.extendLinear₂ e₁ e₂ f`: the complex bilinear extension `V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] M` of
  `f : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] M`.

## Main statements

* `RealForm.extendLinear₂_incl_incl`: `f̃ (incl a) (incl b) = f a b`;
  `RealForm.eq_extendLinear₂_of_incl_incl`: the extension is unique.
* `RealForm.extendLinear₂_incl`: `f̃ (incl a) = (f a)~`.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

namespace RealForm

variable {E₁ E₂ V₁ V₂ M : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup M] [Module ℂ M]
  (e₁ : RealForm E₁ V₁) (e₂ : RealForm E₂ V₂)

/-- **The complex bilinear extension of a real bilinear map on real forms**: the unique complex
bilinear map `f̃` with `f̃ (incl a) (incl b) = f a b` (`extendLinear₂_incl_incl`,
`eq_extendLinear₂_of_incl_incl`), the extension `extendLinear` of `f a` in the second variable
(`extendLinear₂_incl`), extended in the first. -/
noncomputable def extendLinear₂ (f : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] M) : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] M :=
  e₁.extendLinear ((e₂.extendLinearEquiv.toLinearMap.restrictScalars ℝ) ∘ₗ f)

/-- `f̃ (incl a)` is the complex linear extension of `f a`. -/
@[simp]
theorem extendLinear₂_incl (f : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] M) (a : E₁) :
    e₁.extendLinear₂ e₂ f (e₁.incl a) = e₂.extendLinear (f a) := by
  rw [extendLinear₂, extendLinear_incl, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, extendLinearEquiv_apply]

/-- **`f̃` extends `f`**: `f̃ (incl a) (incl b) = f a b`. -/
theorem extendLinear₂_incl_incl (f : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] M) (a : E₁) (b : E₂) :
    e₁.extendLinear₂ e₂ f (e₁.incl a) (e₂.incl b) = f a b := by
  rw [extendLinear₂_incl, extendLinear_incl]

/-- **The complex bilinear extension is unique**: a complex bilinear map `T` with
`T (incl a) (incl b) = f a b` for all `a`, `b` is `f̃`. -/
theorem eq_extendLinear₂_of_incl_incl {f : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] M} {T : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] M}
    (h : ∀ a b, T (e₁.incl a) (e₂.incl b) = f a b) : T = e₁.extendLinear₂ e₂ f :=
  e₁.ext_incl fun a ↦ e₂.ext_incl fun b ↦ by rw [h, extendLinear₂_incl_incl]

end RealForm
