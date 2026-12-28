module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Ordered eigenvectors of positive compact operators

A positive compact operator `B` on an infinite-dimensional Hilbert space has an orthonormal
sequence of eigenvectors `v_i` whose eigenvalues are its approximation numbers `s_i(B)`
(`ContinuousLinearMap.singularValues`) in decreasing order with multiplicities: the spectral
theorem for compact self-adjoint operators, with the eigenvalues listed in order.

## Main definitions

* `ContinuousLinearMap.IsOrderedEigenvectors B v`: `v` is an orthonormal family with
  `B v_i = s_i(B) v_i` for every `i`.

## Main statements

* `ContinuousLinearMap.IsPositive.pow`, `IsCompactOperator.pow`: the powers of a positive operator
  are positive, and the positive powers of a compact operator are compact.
* `IsCompactOperator.exists_isOrderedEigenvectors` (`sorry`): ordered eigenvectors of a positive
  compact operator on an infinite-dimensional Hilbert space exist.

Mathlib candidates, for `Mathlib/Analysis/InnerProductSpace/Positive.lean` and next to
`Mathlib/Analysis/InnerProductSpace/Spectrum.lean`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The powers of a positive operator are positive**: `T^(2k) = T^k 1 T^k` and
`T^(2k+1) = T^k T T^k`, with `T^k` self-adjoint (`IsPositive.conj_adjoint`).  For `𝕜 = ℂ` this is
also `CStarAlgebra.pow_nonneg` with `ContinuousLinearMap.nonneg_iff_isPositive`; the argument here
works over every `RCLike 𝕜`. -/
theorem IsPositive.pow [CompleteSpace E] {T : E →L[𝕜] E} (hT : T.IsPositive) (n : ℕ) :
    (T ^ n).IsPositive := by
  have hconj (S : E →L[𝕜] E) (hS : S.IsPositive) (k : ℕ) : (T ^ k * (S * T ^ k)).IsPositive := by
    have := hS.conj_adjoint (T ^ k)
    rwa [(hT.isSelfAdjoint.pow k).adjoint_eq] at this
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa [two_mul, pow_add] using hconj 1 isPositive_one k
  · rw [show 2 * k + 1 = k + (1 + k) by ring, pow_add, pow_add, pow_one]
    exact hconj T hT k

/-- **Ordered eigenvectors** of an operator `B` on an inner product space: an orthonormal family `v`
with `B v_i = s_i(B) v_i` for every `i`, the eigenvalues being the approximation numbers in
decreasing order with multiplicities (`ContinuousLinearMap.singularValues`).  For a positive
compact operator these are its eigenvalues in decreasing order. -/
def IsOrderedEigenvectors (B : E →L[𝕜] E) (v : ℕ → E) : Prop :=
  Orthonormal 𝕜 v ∧ ∀ i, B (v i) = ((B.singularValues i : ℝ) : 𝕜) • v i

theorem IsOrderedEigenvectors.orthonormal {B : E →L[𝕜] E} {v : ℕ → E}
    (h : B.IsOrderedEigenvectors v) : Orthonormal 𝕜 v :=
  h.1

theorem IsOrderedEigenvectors.apply {B : E →L[𝕜] E} {v : ℕ → E}
    (h : B.IsOrderedEigenvectors v) (i : ℕ) :
    B (v i) = ((B.singularValues i : ℝ) : 𝕜) • v i :=
  h.2 i

end ContinuousLinearMap

/-- **The positive powers of a compact operator are compact.** -/
theorem IsCompactOperator.pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} (hT : IsCompactOperator T) {n : ℕ}
    (hn : n ≠ 0) : IsCompactOperator (T ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [pow_succ']
  exact hT.comp_clm _

/-- **Ordered eigenvectors exist** for a positive compact operator `B` on an infinite-dimensional
Hilbert space.  By the spectral theorem for compact self-adjoint operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`,
`ContinuousLinearMap.finite_dimensional_eigenspace`), the positive eigenvalues, with
multiplicities, are a decreasing sequence `λ_0 ≥ λ_1 ≥ ⋯` (finite, or tending to `0`) with an
orthonormal family of eigenvectors, and the kernel is the orthogonal complement of their span.  The
`i`-th approximation number is `λ_i` (and `0` past a finite list): truncating after `i` terms gives
an operator of rank `i` at distance `λ_i`, and an operator of rank at most `i` vanishes on a unit
vector of the span of the first `i + 1` eigenvectors, the finite-dimensional case
`ContinuousLinearMap.singularValues_toLinearMap` (Eckart–Young–Mirsky).  If the list is finite,
the kernel is infinite-dimensional and supplies the remaining orthonormal vectors.  The hypothesis
`¬ FiniteDimensional 𝕜 E` is necessary: there is no orthonormal sequence otherwise.  Spectral
theory; not yet proved. -/
theorem IsCompactOperator.exists_isOrderedEigenvectors {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] (hE : ¬ FiniteDimensional 𝕜 E)
    {B : E →L[𝕜] E} (hB : IsCompactOperator B) (hpos : B.IsPositive) :
    ∃ v : ℕ → E, B.IsOrderedEigenvectors v := by
  -- the identification of the approximation numbers in finite dimension
  have _ := @ContinuousLinearMap.singularValues_toLinearMap.{0, 0, 0}
  sorry
