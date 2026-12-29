module

public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The real and imaginary parts: of `a + i b`, of a function, and of a complex span

The real and imaginary parts (`realPart`, `imaginaryPart`) of `a + i b` with `a`, `b`
self-adjoint are `a` and `b`; for a family of complex star modules, those of a function in their
product are taken pointwise; and the complex span of a real subspace `J` of self-adjoint elements
consists of the elements whose real and imaginary parts lie in `J`.

## Main statements

* `IsSelfAdjoint.coe_realPart_add_I_smul`, `IsSelfAdjoint.coe_imaginaryPart_add_I_smul`:
  `ℜ (a + i b) = a`, `ℑ (a + i b) = b` for `a`, `b` self-adjoint.
* `Pi.realPart_apply`, `Pi.imaginaryPart_apply`: `(ℜ f) i = ℜ (f i)`, `(ℑ f) i = ℑ (f i)`.
* `Submodule.mem_span_complex_iff_of_le_selfAdjoint`: the complex span of a real subspace `J` of
  self-adjoint elements is `J + iJ`: `z` lies in it if and only if `ℜ z, ℑ z ∈ J`.
-/

@[expose] public section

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

/-- **The complex span of a real subspace `J` of self-adjoint elements is `J + iJ`**: `z` lies in
it if and only if its real and imaginary parts lie in `J`. -/
theorem Submodule.mem_span_complex_iff_of_le_selfAdjoint {J : Submodule ℝ A}
    (hJ : J ≤ selfAdjoint.submodule ℝ A) {z : A} :
    z ∈ span ℂ (J : Set A) ↔ (ℜ z : A) ∈ J ∧ (ℑ z : A) ∈ J := by
  refine ⟨fun hz ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · induction hz using span_induction with
    | mem x hx =>
      have hx' : IsSelfAdjoint x := hJ hx
      simpa [hx'.coe_realPart, hx'.imaginaryPart] using hx
    | zero => simp
    | add x y _ _ hx hy => simpa using ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      rw [realPart_smul, imaginaryPart_smul]
      exact ⟨sub_mem (J.smul_mem _ hx.1) (J.smul_mem _ hx.2),
        add_mem (J.smul_mem _ hx.2) (J.smul_mem _ hx.1)⟩
  · rw [← realPart_add_I_smul_imaginaryPart z]
    exact add_mem (subset_span h₁) (smul_mem _ _ (subset_span h₂))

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
