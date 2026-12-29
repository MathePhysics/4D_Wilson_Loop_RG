module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The real quadratic form of a complex bilinear form along a real linear map

For a complex bilinear form `β` on `V` and a real linear map `ι : E → V`, the real quadratic form
`x ↦ Re β(ι x, ι x)` on `E` (`LinearMap.BilinForm.reQuadForm β ι`).  It is the form of the real
parts of the forms of the Core on the real spaces of fields with values in `𝔤`, read as complex
forms.  Along a composition it is the form along the composed map
(`LinearMap.BilinForm.reQuadForm_comp`), so restrictions of these forms are restrictions of the
maps `ι`.

## Main definitions

* `LinearMap.BilinForm.reQuadForm β ι`: the real quadratic form `x ↦ Re β(ι x, ι x)`.

## Main statements

* `LinearMap.BilinForm.reQuadForm_apply`: its values.
* `LinearMap.BilinForm.reQuadForm_comp`: `(reQuadForm β ι) ∘ f = reQuadForm β (ι ∘ f)`.
* `LinearMap.BilinForm.associated_reQuadForm`: its polar form, the real part of the
  symmetrisation of `β`; `LinearMap.BilinForm.associated_reQuadForm_of_isSymm`: for a symmetric
  `β`, `Re β(ι x, ι y)`.
-/

@[expose] public section

namespace LinearMap.BilinForm

variable {V E E' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E']

/-- **The real quadratic form of a complex bilinear form `β` along a real linear map `ι`**:
`x ↦ Re β(ι x, ι x)`. -/
noncomputable def reQuadForm (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) : QuadraticForm ℝ E :=
  BilinMap.toQuadraticMap (((β.restrictScalars₁₂ ℝ ℝ).compl₁₂ ι ι).compr₂ Complex.reLm)

@[simp]
theorem reQuadForm_apply (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) (x : E) :
    β.reQuadForm ι x = (β (ι x) (ι x)).re :=
  rfl

/-- **The real quadratic form along a composition** is the restriction of the form along the
first map. -/
theorem reQuadForm_comp (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) (f : E' →ₗ[ℝ] E) :
    (β.reQuadForm ι).comp f = β.reQuadForm (ι ∘ₗ f) :=
  rfl

/-- **The polar form of the real quadratic form of a bilinear form**: the real part of the
symmetrisation, `(x, y) ↦ ½ (Re β(ι x, ι y) + Re β(ι y, ι x))`. -/
theorem associated_reQuadForm (β : LinearMap.BilinForm ℂ V) (ι : E →ₗ[ℝ] V) (x y : E) :
    QuadraticMap.associated (β.reQuadForm ι) x y =
      (2 : ℝ)⁻¹ * ((β (ι x) (ι y)).re + (β (ι y) (ι x)).re) := by
  have h := LinearMap.congr_fun₂ (QuadraticMap.two_nsmul_associated ℝ (β.reQuadForm ι)) x y
  simp only [LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    reQuadForm_apply, map_add, LinearMap.add_apply, Complex.add_re, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linear_combination (2 : ℝ)⁻¹ * h

/-- **The polar form of the real quadratic form of a symmetric bilinear form**:
`(x, y) ↦ Re β(ι x, ι y)`. -/
theorem associated_reQuadForm_of_isSymm {β : LinearMap.BilinForm ℂ V} (hβ : β.IsSymm)
    (ι : E →ₗ[ℝ] V) (x y : E) :
    QuadraticMap.associated (β.reQuadForm ι) x y = (β (ι x) (ι y)).re := by
  rw [associated_reQuadForm, ← hβ.eq (ι x) (ι y)]
  ring

end LinearMap.BilinForm
