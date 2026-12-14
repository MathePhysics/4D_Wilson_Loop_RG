import Mathlib.LinearAlgebra.Dimension.Localization
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend

/-!
# The complexification of a real vector space

Every real vector space `E` is a real form of a complex vector space: its complexification
`E ⊕ iE` (`Complexification E`), the product `E × E` with the complex structure
`i (a, b) = (-b, a)`, that is `(x + iy) (a, b) = (x a - y b, x b + y a)`.  The identity of
`E × E` is a real form (`Complexification.realForm`), so that the complexification is
`ℂ ⊗[ℝ] E` (`RealForm.tensorEquiv`), of complex dimension `dim_ℝ E`.

A complex vector space with a finite-dimensional real form is finite-dimensional
(`RealForm.finiteDimensional`); with `RealForm.finite`, the two are finite-dimensional together.

## Main definitions

* `Complexification E`: the complexification `E ⊕ iE` of a real vector space `E`.
* `Complexification.realForm E`: `E` as a real form of its complexification.

## Main statements

* `RealForm.finiteDimensional`: a complex vector space with a finite-dimensional real form is
  finite-dimensional.
* `Complexification.finrank_eq`: `dim_ℂ (E ⊕ iE) = dim_ℝ E`.

## Implementation notes

Mathlib has no complexification of a real vector space other than the base change
`ℂ ⊗[ℝ] E`.  On `ℂ ⊗[ℝ] E` the real structure of the tensor product and the restriction of the
complex structure to `ℝ` are two instances, equal but not definitionally; `RealForm` uses the
second.  On the type synonym `Complexification E` of `E × E` only the second exists.
-/

open Module

/-- **The complexification `E ⊕ iE` of a real vector space `E`**: the product `E × E`, `(a, b)`
standing for `a + ib`, with the complex structure `(x + iy) (a, b) = (x a - y b, x b + y a)`. -/
def Complexification (E : Type*) : Type _ := E × E

namespace Complexification

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

instance : AddCommGroup (Complexification E) := inferInstanceAs (AddCommGroup (E × E))

/-- The identification of the complexification with `E × E`, as an additive equivalence. -/
def equivProd : Complexification E ≃+ E × E := AddEquiv.refl _

variable {E}

instance : SMul ℂ (Complexification E) where
  smul z x := (equivProd E).symm
    (z.re • (equivProd E x).1 - z.im • (equivProd E x).2,
      z.re • (equivProd E x).2 + z.im • (equivProd E x).1)

@[simp]
theorem equivProd_smul (z : ℂ) (x : Complexification E) :
    equivProd E (z • x) =
      (z.re • (equivProd E x).1 - z.im • (equivProd E x).2,
        z.re • (equivProd E x).2 + z.im • (equivProd E x).1) :=
  rfl

omit [Module ℝ E] in
/-- Two vectors of the complexification are equal when their real parts and their imaginary
parts are. -/
theorem ext_iff {x y : Complexification E} :
    x = y ↔ (equivProd E x).1 = (equivProd E y).1 ∧ (equivProd E x).2 = (equivProd E y).2 := by
  rw [← Prod.ext_iff, (equivProd E).injective.eq_iff]

instance : Module ℂ (Complexification E) where
  one_smul x := ext_iff.2 (by simp)
  mul_smul z w x := ext_iff.2 (by constructor <;> simp <;> module)
  smul_zero z := ext_iff.2 (by simp)
  smul_add z x y := ext_iff.2 (by constructor <;> simp <;> module)
  add_smul z w x := ext_iff.2 (by constructor <;> simp <;> module)
  zero_smul x := ext_iff.2 (by simp)

variable (E)

/-- **`E` is a real form of its complexification**: the identity `E × E ≃ E ⊕ iE`,
`(a, b) ↦ a + ib`. -/
def realForm : RealForm E (Complexification E) where
  equiv :=
    { (equivProd E).symm with
      map_smul' r x := ext_iff.2 (by simp [← Complex.coe_smul]) }
  equiv_apply_eq_add_I_smul a b := ext_iff.2 (by simp)

@[simp]
theorem equivProd_realForm_equiv (p : E × E) : equivProd E ((realForm E).equiv p) = p :=
  rfl

end Complexification

namespace RealForm

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]

/-- **A complex vector space with a finite-dimensional real form is finite-dimensional.** -/
theorem finiteDimensional (e : RealForm E V) [FiniteDimensional ℝ E] : FiniteDimensional ℂ V :=
  have : Module.Finite ℝ V := Module.Finite.equiv e.equiv
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

end RealForm

namespace Complexification

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

instance [FiniteDimensional ℝ E] : FiniteDimensional ℂ (Complexification E) :=
  (realForm E).finiteDimensional

/-- **`dim_ℂ (E ⊕ iE) = dim_ℝ E`.** -/
theorem finrank_eq : finrank ℂ (Complexification E) = finrank ℝ E :=
  (realForm E).isBaseChange.finrank_eq

end Complexification
