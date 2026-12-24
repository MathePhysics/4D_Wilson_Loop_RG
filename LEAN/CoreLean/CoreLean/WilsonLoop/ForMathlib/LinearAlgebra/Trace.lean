module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.PID
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# The trace: restriction of scalars, nested invariant submodules, traces on matrices

## Main statements

* `LinearMap.trace_restrictScalars`: for an `A`-linear endomorphism `f` of a finite free
  `A`-module `M`, with `A` a finite free `R`-algebra, the trace of `f` over `R` is the trace
  `Tr_{A/R}` of its trace over `A`.
* `LinearMap.trace_restrict_eq_trace_restrict_of_le`: if `p ≤ q` are submodules and `f` maps `q`
  into `p`, the traces of the restrictions of `f` to `p` and to `q` agree (over a principal ideal
  domain).  This generalises Mathlib's `LinearMap.trace_restrict_eq_of_forall_mem` (`q = ⊤`).
* `Matrix.trace_mulLeft_comp_mulRight`: the trace of `X ↦ A X B` on `n × n` matrices is
  `Tr A · Tr B`.
* `Matrix.IsHermitian.isSelfAdjoint_trace`: the trace of a Hermitian matrix is self-adjoint.
-/

open Module

namespace LinearMap

section RestrictScalars

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] [Module.Free R A] [Module.Finite R A] [Module.Free A M]
  [Module.Finite A M]

/-- **The trace over `R` of an `A`-linear map is the trace `Tr_{A/R}` of its trace over `A`**:
`Tr_R f = Tr_{A/R} (Tr_A f)`, for a finite free `A`-module `M` and a finite free `R`-algebra
`A`.  For `ℂ / ℝ` this is `Tr_ℝ f = 2 Re Tr_ℂ f` (`Algebra.trace_complex_apply`). -/
theorem trace_restrictScalars (f : M →ₗ[A] M) :
    trace R M (f.restrictScalars R) = Algebra.trace R A (trace A M f) := by
  classical
  let bA := Module.Free.chooseBasis R A
  let bM := Module.Free.chooseBasis A M
  rw [trace_eq_matrix_trace R (bA.smulTower' bM), restrictScalars_toMatrix,
    trace_eq_matrix_trace A bM]
  simp only [Matrix.trace, map_sum, Matrix.diag, Fintype.sum_prod_type, Matrix.comp_apply,
    Matrix.map_apply, Algebra.trace_eq_matrix_trace bA, Matrix.sum_apply]
  exact Finset.sum_comm

end RestrictScalars

section Restrict

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Module.Finite R M] [Module.Free R M]

/-- **Traces on nested invariant submodules**: if `p ≤ q` and `f` maps `q` into `p`, then the
traces of the restrictions of `f` to `p` and to `q` agree.  For `q = ⊤` this is
`LinearMap.trace_restrict_eq_of_forall_mem`. -/
theorem trace_restrict_eq_trace_restrict_of_le {p q : Submodule R M} (hpq : p ≤ q)
    (f : M →ₗ[R] M) (hf : ∀ x ∈ q, f x ∈ p) :
    trace R p (f.restrict fun x hx ↦ hf x (hpq hx)) =
      trace R q (f.restrict fun x hx ↦ hpq (hf x hx)) := by
  set g : q →ₗ[R] q := f.restrict fun x hx ↦ hpq (hf x hx)
  have hg : ∀ x, g x ∈ p.comap q.subtype := fun x ↦ hf x x.2
  rw [← trace_restrict_eq_of_forall_mem _ g hg,
    ← trace_conj' _ (Submodule.comapSubtypeEquivOfLe hpq)]
  rfl

end Restrict

end LinearMap

namespace Matrix

/-- The coordinates of a matrix in the standard basis are its entries. -/
@[simp]
theorem stdBasis_repr_apply {R m n : Type*} [Semiring R] [Fintype m] [Finite n]
    (X : Matrix m n R) (i : m) (j : n) : (stdBasis R m n).repr X (i, j) = X i j := by
  simp [stdBasis]

/-- **The trace of a Hermitian matrix is self-adjoint** (real, for complex matrices:
`Matrix.IsHermitian.im_trace`). -/
theorem IsHermitian.isSelfAdjoint_trace {R n : Type*} [AddCommMonoid R] [StarAddMonoid R]
    [Fintype n] {A : Matrix n n R} (hA : A.IsHermitian) : IsSelfAdjoint A.trace := by
  rw [IsSelfAdjoint, ← trace_conjTranspose, hA.eq]

variable {R n : Type*} [CommRing R] [Fintype n]

/-- **The trace of `X ↦ A X B` on matrices is `Tr A · Tr B`.**  The coordinate-free form, for
`X ↦ P ∘ X ∘ Q` on a space of linear maps `M →ₗ N`, is `LinearMap.trace_llcomp_comp_lcomp`
(`ForMathlib/LinearAlgebra/TraceHom.lean`). -/
theorem trace_mulLeft_comp_mulRight (A B : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) =
      A.trace * B.trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (stdBasis R n n), Matrix.trace, Fintype.sum_prod_type]
  simp [LinearMap.toMatrix_apply, stdBasis_eq_single, Matrix.trace, Matrix.mul_apply,
    Matrix.single_apply, ite_and, Finset.sum_mul_sum]

end Matrix
