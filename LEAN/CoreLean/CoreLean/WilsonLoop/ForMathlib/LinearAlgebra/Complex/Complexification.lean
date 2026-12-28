module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend

/-!
# The complexification of a real vector space

Every real vector space `E` is a real form of a complex vector space: its complexification
`E ⊕ iE` (`Complexification E`), the pairs `⟨x, y⟩` standing for `x + iy`, with the complex
structure `(a + bi) • (x + iy) = (a x - b y) + i (a y + b x)`.  The map `(x, y) ↦ ⟨x, y⟩` is a
real form (`Complexification.realForm`), so that the complexification is `ℂ ⊗[ℝ] E`
(`RealForm.tensorEquiv`), of complex dimension `dim_ℝ E`.

A complex vector space with a finite-dimensional real form is finite-dimensional
(`RealForm.finiteDimensional_complex`); with `RealForm.finite_real`, the two are
finite-dimensional together.

## Main definitions

* `Complexification E`: the complexification `E ⊕ iE` of a real vector space `E`.
* `Complexification.realForm E`: `E` as a real form of its complexification.

## Main statements

* `RealForm.finiteDimensional_complex`: a complex vector space with a finite-dimensional real
  form is finite-dimensional.
* `Complexification.finrank_complex`: `dim_ℂ (E ⊕ iE) = dim_ℝ E`.

## Implementation notes

* The algebraic part (the structure, its additive group and its complex structure, with their
  `simp` lemmas) is ported from upstream's
  `LEAN/Libraries/SpectralTheorem/SpectralTheorem/Complexification.lean`
  (`SpectralTheorem.Complexification`), which is not importable from `CoreLean`; that file goes
  on to the inner product of the complexification of an inner product space.  Here that inner
  product is put on every complexification given by a `RealForm` (`RealForm.WithInner`,
  `Complex/RealFormInner.lean`), and the statements written with `RealForm.adjoint` and
  `RealForm.IsPosDef` remain to be derived from their `LinearMap` versions through
  `LinearEquiv.conj e.toWithInner`.
* The real structure of `Complexification E` is only the restriction `Module.complexToReal` of
  the complex one, the one `RealForm` uses.  The base change `ℂ ⊗[ℝ] E` carries two real
  structures, that of the tensor product and the restriction of the complex one; they are
  definitionally equal (`rfl` proves it), but only by unfolding the scalar action of the tensor
  product, not at the transparency of instances, so that `rw`, `simp` and the unification of
  instances do not identify them.
-/

@[expose] public section

open Module

/-- **The complexification `E ⊕ iE` of a real vector space `E`**: the pair `⟨x, y⟩` stands for
`x + iy`. -/
@[ext] structure Complexification (E : Type*) where
  /-- The real part. -/
  re : E
  /-- The imaginary part. -/
  im : E

namespace Complexification

variable {E : Type*}

/-- The pair of the real and imaginary parts, as a map to `E × E`. -/
def toProd (z : Complexification E) : E × E := (z.re, z.im)

theorem toProd_injective : Function.Injective (toProd : Complexification E → E × E) :=
  fun _ _ h ↦ Complexification.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable [AddCommGroup E]

instance : Zero (Complexification E) := ⟨⟨0, 0⟩⟩
instance : Add (Complexification E) := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Complexification E) := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩
instance : Sub (Complexification E) := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩
instance : SMul ℕ (Complexification E) := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩
instance : SMul ℤ (Complexification E) := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

@[simp] theorem zero_re : (0 : Complexification E).re = 0 := rfl
@[simp] theorem zero_im : (0 : Complexification E).im = 0 := rfl
@[simp] theorem add_re (z w : Complexification E) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Complexification E) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : Complexification E) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Complexification E) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : Complexification E) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Complexification E) : (z - w).im = z.im - w.im := rfl

instance : AddCommGroup (Complexification E) :=
  Function.Injective.addCommGroup toProd toProd_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable [Module ℝ E]

/-- The complex scalar action `(a + bi) • (x + iy) = (a x - b y) + i (a y + b x)`. -/
instance : SMul ℂ (Complexification E) :=
  ⟨fun c z ↦ ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩⟩

@[simp] theorem smul_re (c : ℂ) (z : Complexification E) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl
@[simp] theorem smul_im (c : ℂ) (z : Complexification E) :
    (c • z).im = c.re • z.im + c.im • z.re := rfl

instance : Module ℂ (Complexification E) where
  one_smul z := by ext <;> simp
  mul_smul c d z := by
    ext <;> simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im] <;> module
  smul_zero c := by ext <;> simp
  smul_add c z w := by ext <;> simp only [smul_re, smul_im, add_re, add_im] <;> module
  add_smul c d z := by
    ext <;> simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im] <;>
      module
  zero_smul z := by ext <;> simp

/-- Real scalars act componentwise (the real structure is `Module.complexToReal`). -/
@[simp] theorem real_smul_re (r : ℝ) (z : Complexification E) : (r • z).re = r • z.re := by
  rw [← Complex.coe_smul, smul_re]; simp

/-- Real scalars act componentwise (the real structure is `Module.complexToReal`). -/
@[simp] theorem real_smul_im (r : ℝ) (z : Complexification E) : (r • z).im = r • z.im := by
  rw [← Complex.coe_smul, smul_im]; simp

theorem I_smul_re (z : Complexification E) : (Complex.I • z).re = -z.im := by simp
theorem I_smul_im (z : Complexification E) : (Complex.I • z).im = z.re := by simp

variable (E)

/-- **`E` is a real form of its complexification**: `(x, y) ↦ x + iy`. -/
def realForm : RealForm E (Complexification E) where
  equiv :=
    { toFun p := ⟨p.1, p.2⟩
      invFun := toProd
      map_add' _ _ := rfl
      map_smul' r _ := by ext <;> simp
      left_inv _ := rfl
      right_inv _ := rfl }
  equiv_apply_eq_add_I_smul a b := by
    change (⟨a, b⟩ : Complexification E) = ⟨a, 0⟩ + Complex.I • ⟨b, 0⟩
    ext <;> simp

@[simp]
theorem realForm_equiv_apply (p : E × E) : (realForm E).equiv p = ⟨p.1, p.2⟩ :=
  rfl

end Complexification

namespace RealForm

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]

/-- **A complex vector space with a finite-dimensional real form is finite-dimensional.** -/
theorem finiteDimensional_complex (e : RealForm E V) [FiniteDimensional ℝ E] :
    FiniteDimensional ℂ V :=
  have : Module.Finite ℝ V := Module.Finite.equiv e.equiv
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

end RealForm

namespace Complexification

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

instance [FiniteDimensional ℝ E] : FiniteDimensional ℂ (Complexification E) :=
  (realForm E).finiteDimensional_complex

/-- **`dim_ℂ (E ⊕ iE) = dim_ℝ E`.** -/
theorem finrank_complex : finrank ℂ (Complexification E) = finrank ℝ E :=
  (realForm E).isBaseChange.finrank_eq

end Complexification
