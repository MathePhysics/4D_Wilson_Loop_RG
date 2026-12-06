import Mathlib.LinearAlgebra.Complex.Module

/-!
# The real and imaginary parts: of `a + i b`, and of a function

The real and imaginary parts (`realPart`, `imaginaryPart`) of `a + i b` with `a`, `b`
self-adjoint are `a` and `b`; for a family of complex star modules, those of a function in their
product are taken pointwise.

## Main statements

* `IsSelfAdjoint.coe_realPart_add_I_smul`, `IsSelfAdjoint.coe_imaginaryPart_add_I_smul`:
  `ℜ (a + i b) = a`, `ℑ (a + i b) = b` for `a`, `b` self-adjoint.
* `Pi.realPart_apply`, `Pi.imaginaryPart_apply`: `(ℜ f) i = ℜ (f i)`, `(ℑ f) i = ℑ (f i)`.
-/

open scoped ComplexStarModule

section SelfAdjoint

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A] {a b : A}

/-- The real part of `a + i b`, for `a` and `b` self-adjoint, is `a`. -/
theorem IsSelfAdjoint.coe_realPart_add_I_smul (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    (ℜ (a + Complex.I • b) : A) = a := by
  rw [map_add, realPart_I_smul, hb.imaginaryPart]
  simp [ha.coe_realPart]

/-- The imaginary part of `a + i b`, for `a` and `b` self-adjoint, is `b`. -/
theorem IsSelfAdjoint.coe_imaginaryPart_add_I_smul (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    (ℑ (a + Complex.I • b) : A) = b := by
  rw [map_add, imaginaryPart_I_smul, ha.imaginaryPart]
  simp [hb.coe_realPart]

end SelfAdjoint

namespace Pi

variable {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
  [∀ i, StarAddMonoid (A i)] [∀ i, StarModule ℂ (A i)]

/-- The real part of a function is taken pointwise. -/
@[simp]
theorem realPart_apply (f : ∀ i, A i) (i : ι) : (ℜ f : ∀ i, A i) i = ℜ (f i) := by
  simp [realPart_apply_coe]

/-- The imaginary part of a function is taken pointwise. -/
@[simp]
theorem imaginaryPart_apply (f : ∀ i, A i) (i : ι) : (ℑ f : ∀ i, A i) i = ℑ (f i) := by
  simp [imaginaryPart_apply_coe]

end Pi
