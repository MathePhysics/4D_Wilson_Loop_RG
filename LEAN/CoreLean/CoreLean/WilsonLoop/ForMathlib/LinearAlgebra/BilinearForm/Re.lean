module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The real part of a complex bilinear form

For a complex bilinear form `β` on a complex vector space `M`, `(x, y) ↦ Re β(x, y)` is a real
bilinear form on `M`, the scalars restricted to `ℝ` (`LinearMap.BilinForm.re`).  It is symmetric
when `β` is (`LinearMap.BilinForm.IsSymm.re`).

A Mathlib candidate, for `Mathlib/LinearAlgebra/BilinearForm/Properties.lean`.
-/

@[expose] public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommMonoid M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

/-- **The real part of a complex bilinear form**: `(x, y) ↦ Re β(x, y)`, a real bilinear form. -/
def re (β : BilinForm ℂ M) : BilinForm ℝ M :=
  (β.restrictScalars₁₂ ℝ ℝ).compr₂ Complex.reLm

@[simp]
theorem re_apply (β : BilinForm ℂ M) (x y : M) : β.re x y = (β x y).re :=
  rfl

/-- **The real part of a symmetric form is symmetric.** -/
theorem IsSymm.re {β : BilinForm ℂ M} (hβ : β.IsSymm) : β.re.IsSymm :=
  ⟨fun x y ↦ by rw [re_apply, re_apply, hβ.eq]⟩

end LinearMap.BilinForm
