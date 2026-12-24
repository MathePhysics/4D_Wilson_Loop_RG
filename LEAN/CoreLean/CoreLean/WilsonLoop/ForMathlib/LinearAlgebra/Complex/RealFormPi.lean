module

public import Mathlib.Analysis.Normed.Lp.WithLp
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealForm

@[expose] public section

/-!
# Real forms of function spaces

Real forms `E x` of complex vector spaces `V x` give real forms of the spaces built from them: the
functions `∀ x, E x` in the functions `∀ x, V x`, pointwise (`RealForm.pi`), and any real vector
space `E'` identified with a real form (`RealForm.ofLinearEquiv`), such as the `ℓᵖ` functions
`PiLp p E = WithLp p (∀ x, E x)` (`RealForm.piLp`).  For the `𝔤`-valued fields of a torus these
are the real forms of the `𝔤^c`-valued fields (`LieSpace.realForm`).

## Main definitions

* `RealForm.ofLinearEquiv e f`: `E'` as a real form of `V` through `f : E' ≃ₗ[ℝ] E`.
* `RealForm.pi e`: the functions `∀ x, E x` as a real form of the functions `∀ x, V x`.
* `RealForm.piLp e p`: the `ℓᵖ` functions `WithLp p (∀ x, E x)` as a real form of `∀ x, V x`.
-/

open scoped ENNReal

namespace RealForm

section OfLinearEquiv

variable {E E' V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] (e : RealForm E V)

/-- **A real form through a real linear equivalence**: `E'` is a real form of `V` through
`f : E' ≃ₗ[ℝ] E`, with the inclusion `incl ∘ f` (`incl_ofLinearEquiv_apply`). -/
def ofLinearEquiv (f : E' ≃ₗ[ℝ] E) : RealForm E' V where
  equiv := (f.prodCongr f).trans e.equiv
  equiv_apply_eq_add_I_smul a b := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_zero]
    exact e.equiv_apply_eq_add_I_smul _ _

@[simp]
theorem incl_ofLinearEquiv_apply (f : E' ≃ₗ[ℝ] E) (a : E') :
    (e.ofLinearEquiv f).incl a = e.incl (f a) := by
  simp [incl_apply, ofLinearEquiv]

end OfLinearEquiv

section Pi

variable {X : Type*} {E V : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] (e : ∀ x, RealForm (E x) (V x))

/-- **The functions with values in real forms are a real form of the functions**: `∀ x, E x` in
`∀ x, V x`, pointwise, with `(a + i b)(x) = a(x) + i b(x)`. -/
def pi : RealForm (∀ x, E x) (∀ x, V x) where
  equiv :=
    { toFun := fun p x ↦ (e x).equiv (p.1 x, p.2 x)
      invFun := fun f ↦ (fun x ↦ ((e x).equiv.symm (f x)).1, fun x ↦ ((e x).equiv.symm (f x)).2)
      map_add' := fun p q ↦ funext fun x ↦ by simp [← map_add]
      map_smul' := fun c p ↦ funext fun x ↦ by simp [← map_smul]
      left_inv := fun p ↦ by simp
      right_inv := fun f ↦ by simp }
  equiv_apply_eq_add_I_smul a b := funext fun x ↦ (e x).equiv_apply_eq_add_I_smul (a x) (b x)

@[simp]
theorem pi_incl_apply (f : ∀ x, E x) (x : X) : (pi e).incl f x = (e x).incl (f x) :=
  rfl

/-- **The `ℓᵖ` functions with values in real forms are a real form of the functions**:
`PiLp p E = WithLp p (∀ x, E x)` in `∀ x, V x`, through `WithLp.linearEquiv` and `RealForm.pi`. -/
def piLp (p : ℝ≥0∞) : RealForm (WithLp p (∀ x, E x)) (∀ x, V x) :=
  (pi e).ofLinearEquiv (WithLp.linearEquiv p ℝ (∀ x, E x))

@[simp]
theorem piLp_incl_apply (p : ℝ≥0∞) (f : WithLp p (∀ x, E x)) (x : X) :
    (piLp e p).incl f x = (e x).incl (f.ofLp x) :=
  rfl

end Pi

end RealForm
