module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormInner
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSchur

/-!
# Positive definite operators of a complexification as operators of an inner product space

On the complexification `V` of a finite-dimensional real inner product space `E`, with the complex
inner product space `RealForm.WithInner e` (`Complex/RealFormInner.lean`), the positive definite
operators of the real form (`RealForm.IsPosDef`: self-adjoint for `RealForm.adjoint` and
`Re b(A v, v) > 0` for `v ≠ 0`) are the operators with `0 < ⟪v, A v⟫` for `v ≠ 0` in the order
`ComplexOrder` (`RealForm.isPosDef_iff`), and they are positive (`RealForm.IsPosDef.isPositive`).
The positive operators of the inner product space are those self-adjoint for `RealForm.adjoint`
with `Re b(A v, v) ≥ 0` (`RealForm.isPositive_conj_iff`).

## Main statements

* `RealForm.isPosDef_iff`: `e.IsPosDef A ↔ ∀ v ≠ 0, 0 < ⟪v, A v⟫`.
* `RealForm.isPositive_conj_iff`: `A` is `LinearMap.IsPositive` in `RealForm.WithInner e` exactly
  when it is self-adjoint and `Re b(A v, v) ≥ 0`.
* `RealForm.IsPosDef.isPositive`: a positive definite operator is `LinearMap.IsPositive`.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"); Core `thm:propagators`(i):
  the symbols of the operators of the levels are positive definite.
-/

@[expose] public section

open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace RealForm

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℂ V] (e : RealForm E V)

/-- **A positive definite operator of a complexification is a positive definite operator of the
complex inner product space**: `e.IsPosDef A` exactly when `0 < ⟪v, A v⟫` for every `v ≠ 0`, in
the order `ComplexOrder`.  The self-adjointness of `RealForm.IsPosDef` comes for free: an operator
of a complex space whose form is real is symmetric
(`LinearMap.isSymmetric_iff_inner_map_self_real`). -/
theorem isPosDef_iff {A : Module.End ℂ V} :
    e.IsPosDef A ↔ ∀ v, v ≠ 0 → 0 < ⟪v, e.toWithInner.conj A v⟫_ℂ := by
  refine ⟨fun hA v hv ↦ ?_, fun h ↦ ⟨e.isSymmetric_conj_iff.1 ?_, fun v hv ↦ ?_⟩⟩
  · obtain ⟨v, rfl⟩ := e.toWithInner.surjective v
    have hsym := e.isSymmetric_conj_iff.2 hA.1
    refine Complex.pos_iff.2 ⟨?_, (hsym.im_inner_self_apply _).symm⟩
    rw [inner_conj_apply]
    exact hA.2 v (e.toWithInner.map_ne_zero_iff.1 hv)
  · refine (LinearMap.isSymmetric_iff_inner_map_self_real _).2 fun v ↦ ?_
    rw [Complex.conj_eq_iff_im, ← inner_conj_symm, Complex.conj_im, neg_eq_zero]
    obtain rfl | hv := eq_or_ne v 0
    · simp
    · exact (Complex.pos_iff.1 (h v hv)).2.symm
  · rw [← inner_conj_apply]
    exact (Complex.pos_iff.1 (h _ (e.toWithInner.map_ne_zero_iff.2 hv))).1

/-- **The positive operators of the complex inner product space** are the operators of the
complexification self-adjoint for the extended inner product with `Re b(A v, v) ≥ 0`. -/
theorem isPositive_conj_iff {A : Module.End ℂ V} :
    (e.toWithInner.conj A).IsPositive ↔
      e.adjoint e A = A ∧ ∀ v, 0 ≤ (e.sesqExtend (innerₗ E) (A v) v).re := by
  refine and_congr e.isSymmetric_conj_iff ⟨fun h v ↦ ?_, fun h x ↦ ?_⟩
  · rw [← inner_conj_apply, ← RCLike.re_to_complex, ← inner_re_symm]
    exact h _
  · obtain ⟨v, rfl⟩ := e.toWithInner.surjective x
    rw [inner_re_symm, RCLike.re_to_complex, inner_conj_apply]
    exact h v

/-- **A positive definite operator of a complexification is positive** in the complex inner
product space. -/
theorem IsPosDef.isPositive {A : Module.End ℂ V} (hA : e.IsPosDef A) :
    (e.toWithInner.conj A).IsPositive :=
  e.isPositive_conj_iff.2 ⟨hA.1, fun v ↦ by
    obtain rfl | hv := eq_or_ne v 0
    · simp
    · exact (hA.2 v hv).le⟩

end RealForm
