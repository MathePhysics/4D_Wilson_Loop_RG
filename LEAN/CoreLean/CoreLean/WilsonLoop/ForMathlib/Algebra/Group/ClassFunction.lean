module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Class functions on a monoid

A function `f` on a monoid `M` is a **class function** (`IsClassFunction f`) if it is constant on
the conjugacy classes, `f a = f b` whenever `a` and `b` are conjugate (Mathlib's `IsConj`: there is
a unit `g` with `g a = b g`).  Equivalently, `f (g a g⁻¹) = f a` for every unit `g`
(`isClassFunction_iff_units`).  A function `f` with `f (a b) = f (b a)` is a class function
(`IsClassFunction.of_apply_mul_comm`); so is the trace of square matrices
(`Matrix.isClassFunction_trace`).

In lattice gauge theory the normalised traces `τ_c` of the words of loops are class functions of
the operators: this is what makes a word around a closed loop gauge invariant.

## Main definitions

* `IsClassFunction f`: `f` is constant on the conjugacy classes.

## Main statements

* `isClassFunction_iff_units`: `f` is a class function if and only if
  `f (g a g⁻¹) = f a` for all units `g`.
* `isClassFunction_iff_exists_conjClasses`: `f` is a class function if and only if it factors
  through the conjugacy classes `ConjClasses M`.
* `IsClassFunction.of_apply_mul_comm`: `f (a b) = f (b a)` for all `a`, `b` implies that `f` is a
  class function.
* `Matrix.isClassFunction_trace`: the trace is a class function.
-/

@[expose] public section

variable {M X Y : Type*} [Monoid M]

/-- **A class function** on a monoid: a function constant on the conjugacy classes, `f a = f b`
whenever `a` and `b` are conjugate (`IsConj`). -/
def IsClassFunction (f : M → X) : Prop :=
  ∀ ⦃a b : M⦄, IsConj a b → f a = f b

/-- **A class function is invariant under conjugation by the units**:
`f (g a g⁻¹) = f a`. -/
theorem IsClassFunction.apply_units_mul_mul_inv {f : M → X} (hf : IsClassFunction f) (g : Mˣ)
    (a : M) : f (g * a * ↑g⁻¹) = f a :=
  (hf ⟨g, by simp [SemiconjBy, mul_assoc]⟩).symm

/-- A class function is invariant under conjugation by the inverses of the units:
`f (g⁻¹ a g) = f a`. -/
theorem IsClassFunction.apply_units_inv_mul_mul {f : M → X} (hf : IsClassFunction f) (g : Mˣ)
    (a : M) : f (↑g⁻¹ * a * g) = f a := by
  simpa using hf.apply_units_mul_mul_inv g⁻¹ a

/-- **A function is a class function if and only if it is invariant under conjugation by the
units**, `f (g a g⁻¹) = f a`. -/
theorem isClassFunction_iff_units {f : M → X} :
    IsClassFunction f ↔ ∀ (g : Mˣ) (a : M), f (g * a * ↑g⁻¹) = f a := by
  refine ⟨IsClassFunction.apply_units_mul_mul_inv, fun hf a b ⟨g, hg⟩ ↦ ?_⟩
  rw [← hf g a, hg.eq, mul_assoc, Units.mul_inv, mul_one]

/-- **A function is a class function if and only if it factors through the conjugacy
classes.** -/
theorem isClassFunction_iff_exists_conjClasses {f : M → X} :
    IsClassFunction f ↔ ∃ g : ConjClasses M → X, f = g ∘ ConjClasses.mk := by
  refine ⟨fun hf ↦ ⟨Quotient.lift f fun _ _ h ↦ hf h, rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩ a b hab
  exact congrArg g (ConjClasses.mk_eq_mk_iff_isConj.2 hab)

/-- **A function with `f (a b) = f (b a)` is a class function.** -/
theorem IsClassFunction.of_apply_mul_comm {f : M → X} (hf : ∀ a b, f (a * b) = f (b * a)) :
    IsClassFunction f :=
  isClassFunction_iff_units.2 fun g a ↦ by
    rw [hf, ← mul_assoc, Units.inv_mul, one_mul]

/-- A constant function is a class function. -/
theorem IsClassFunction.const (x : X) : IsClassFunction fun _ : M ↦ x :=
  fun _ _ _ ↦ rfl

/-- A function of a class function is a class function. -/
theorem IsClassFunction.comp {f : M → X} (hf : IsClassFunction f) (φ : X → Y) :
    IsClassFunction (φ ∘ f) :=
  fun _ _ hab ↦ congrArg φ (hf hab)

/-- The composite of a class function with a monoid hom is a class function. -/
theorem IsClassFunction.comp_monoidHom {N : Type*} [Monoid N] {f : N → X}
    (hf : IsClassFunction f) (φ : M →* N) : IsClassFunction (f ∘ φ) :=
  fun _ _ hab ↦ hf (φ.map_isConj hab)

/-- **The trace is a class function** on the square matrices. -/
theorem Matrix.isClassFunction_trace {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] :
    IsClassFunction (Matrix.trace : Matrix m m R → R) :=
  .of_apply_mul_comm Matrix.trace_mul_comm
