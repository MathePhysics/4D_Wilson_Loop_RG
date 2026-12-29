module

public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The complex-linear extension of a real-linear map from the self-adjoint elements

On a complex star module `A`, every element is `a = ℜ a + i ℑ a` with self-adjoint real and
imaginary parts.  A real-linear map `f : selfAdjoint A →ₗ[ℝ] W` into a complex module therefore
extends uniquely to a complex-linear map `A →ₗ[ℂ] W`, `a ↦ f (ℜ a) + i f (ℑ a)`, and this is a
bijection between the two kinds of maps.  For the Lie algebra `Lie G` of a compact matrix group,
read on the Hermitian matrices `𝔤 = i Lie G`, this is the passage from a real-linear map on `𝔤` to
its complex-linear extension to `𝔤^c = 𝔤 ⊕ i𝔤`.

## Main definitions

* `LinearMap.extendSelfAdjoint f`: the complex-linear map `a ↦ f (ℜ a) + i f (ℑ a)`.
* `LinearMap.extendSelfAdjointEquiv`: `(selfAdjoint A →ₗ[ℝ] W) ≃ (A →ₗ[ℂ] W)`, with inverse the
  restriction to the self-adjoint elements.

## Main statements

* `LinearMap.extendSelfAdjoint_apply_coe`: the extension agrees with `f` on the self-adjoint
  elements; `LinearMap.extendSelfAdjoint_apply_add_I_smul`: its value at `a + i b`, for `a`, `b`
  self-adjoint, is `f a + i f b`.
* `LinearMap.extendSelfAdjoint_unique`: it is the only complex-linear map agreeing with `f` on the
  self-adjoint elements.
-/

@[expose] public section

open Complex

open scoped ComplexStarModule

variable {A W : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  [AddCommGroup W] [Module ℂ W]

/-- `(x + iy)(p + iq) = (xp - yq) + i(xq + yp)` in a complex module. -/
private theorem smul_re_sub_add_I_smul (z : ℂ) (p q : W) :
    z.re • p - z.im • q + I • (z.re • q + z.im • p) = z • (p + I • q) := by
  simp only [← Complex.coe_smul]
  conv_rhs => rw [← re_add_im z]
  match_scalars
  · ring
  · rw [add_mul, mul_assoc, I_mul_I]
    ring

namespace LinearMap

/-- **The complex-linear extension of a real-linear map from the self-adjoint elements**:
`a ↦ f (ℜ a) + i f (ℑ a)`, the complex-linear map which agrees with `f` on the self-adjoint
elements (`LinearMap.extendSelfAdjoint_apply_coe`, `LinearMap.extendSelfAdjoint_unique`). -/
noncomputable def extendSelfAdjoint (f : selfAdjoint A →ₗ[ℝ] W) : A →ₗ[ℂ] W where
  toFun a := f (ℜ a) + I • f (ℑ a)
  map_add' a b := by
    simp only [map_add, smul_add]
    abel
  map_smul' z a := by
    simp only [realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul, RingHom.id_apply]
    exact smul_re_sub_add_I_smul _ _ _

theorem extendSelfAdjoint_apply (f : selfAdjoint A →ₗ[ℝ] W) (a : A) :
    f.extendSelfAdjoint a = f (ℜ a) + I • f (ℑ a) :=
  rfl

/-- The extension agrees with `f` on the self-adjoint elements. -/
@[simp]
theorem extendSelfAdjoint_apply_coe (f : selfAdjoint A →ₗ[ℝ] W) (a : selfAdjoint A) :
    f.extendSelfAdjoint a = f a := by
  simp [extendSelfAdjoint_apply, selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe]

/-- The value of the extension at `a + i b`, for `a` and `b` self-adjoint, is `f a + i f b`. -/
theorem extendSelfAdjoint_apply_add_I_smul (f : selfAdjoint A →ₗ[ℝ] W) (a b : selfAdjoint A) :
    f.extendSelfAdjoint ((a : A) + I • (b : A)) = f a + I • f b := by
  rw [map_add, map_smul, extendSelfAdjoint_apply_coe, extendSelfAdjoint_apply_coe]

/-- **The extension is unique**: a complex-linear map agreeing with `f` on the self-adjoint
elements is `f.extendSelfAdjoint`. -/
theorem extendSelfAdjoint_unique (f : selfAdjoint A →ₗ[ℝ] W) {g : A →ₗ[ℂ] W}
    (hg : ∀ a : selfAdjoint A, g a = f a) : g = f.extendSelfAdjoint := by
  ext a
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
  rw [map_add, map_smul, hg, hg, extendSelfAdjoint_apply]

/-- **Complex-linear maps are determined by their restrictions to the self-adjoint elements**:
`f ↦ f.extendSelfAdjoint` is a bijection `(selfAdjoint A →ₗ[ℝ] W) ≃ (A →ₗ[ℂ] W)`, with inverse
the restriction `g ↦ g|_{selfAdjoint A}`. -/
noncomputable def extendSelfAdjointEquiv : (selfAdjoint A →ₗ[ℝ] W) ≃ (A →ₗ[ℂ] W) where
  toFun f := f.extendSelfAdjoint
  invFun g := g.restrictScalars ℝ ∘ₗ (selfAdjoint.submodule ℝ A).subtype
  left_inv f := by
    ext a
    exact f.extendSelfAdjoint_apply_coe a
  right_inv g := (extendSelfAdjoint_unique _ fun _ ↦ rfl).symm

@[simp]
theorem extendSelfAdjointEquiv_apply (f : selfAdjoint A →ₗ[ℝ] W) :
    extendSelfAdjointEquiv f = f.extendSelfAdjoint :=
  rfl

@[simp]
theorem extendSelfAdjointEquiv_symm_apply_apply (g : A →ₗ[ℂ] W) (a : selfAdjoint A) :
    extendSelfAdjointEquiv.symm g a = g a :=
  rfl

end LinearMap
