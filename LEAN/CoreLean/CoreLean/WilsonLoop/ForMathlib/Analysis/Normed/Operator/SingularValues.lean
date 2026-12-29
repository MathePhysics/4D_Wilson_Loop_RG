module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Singular values (approximation numbers) of bounded operators, and trace class

For a bounded operator `T : E →L[𝕜] F` between normed spaces, the `i`-th *singular value*, or
*approximation number*, is the distance from `T` to the operators of rank at most `i`:
`s_i(T) = inf {‖T - A‖ | rank A ≤ i}`.  The sequence `s_0(T) = ‖T‖ ≥ s_1(T) ≥ ⋯ ≥ 0` is
antitone.  For a compact operator between Hilbert spaces these are the singular values of the
spectral theory, enumerated in decreasing order with multiplicities (the eigenvalues of
`√(T† T)`); between finite-dimensional inner product spaces they are `LinearMap.singularValues`
(`ContinuousLinearMap.singularValues_toLinearMap`, in
`CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SingularValues`).  For an operator
which is not compact the sequence tends to a positive limit.

An operator is *trace class* if its singular values are summable, and its *trace norm* is
`‖T‖₁ = ∑ᵢ s_i(T) ∈ [0, ∞]`.  Between Hilbert spaces this is the trace class of the spectral
theory, and the trace norm of a positive operator is the sum of its eigenvalues.  Between general
normed spaces the operators with summable approximation numbers form Pietsch's ideal `𝔖₁^app`,
which is not a trace class in that generality.

## Main definitions

* `ContinuousLinearMap.singularValues T i`: the `i`-th approximation number of `T`, in `ℝ≥0`.
* `ContinuousLinearMap.IsTraceClass T`: the singular values of `T` are summable.
* `ContinuousLinearMap.traceNorm T`: `∑ᵢ s_i(T)`, in `ℝ≥0∞`.

## Main statements

* `ContinuousLinearMap.singularValues_zero_eq_nnnorm`: `s_0(T) = ‖T‖₊`.
* `ContinuousLinearMap.antitone_singularValues`: `s_j(T) ≤ s_i(T)` for `i ≤ j`.
* `ContinuousLinearMap.singularValues_zero`: the singular values of `0` vanish.
* `ContinuousLinearMap.singularValues_add_le`: `s_{i+j}(S + T) ≤ s_i(S) + s_j(T)`.
* `ContinuousLinearMap.singularValues_le_of_rank_le`: `s_i(T) ≤ ‖T - A‖₊` if `rank A ≤ i`.
* `ContinuousLinearMap.isTraceClass_iff_traceNorm_ne_top`.

## Implementation notes

Mathlib's `LinearMap.singularValues` is defined for maps between finite-dimensional inner product
spaces, through the eigenvalues of `T† T`, with values in `ℕ →₀ ℝ`; its TODO asks for the
approximation numbers of bounded operators between possibly infinite-dimensional normed spaces,
"with a similar type signature" which is not finitely supported.  This file gives that definition.
It needs no spectral theory: it makes sense for every bounded operator, and the spectral
characterisation for compact operators on Hilbert spaces is a theorem.  The rank is
`LinearMap.rank`, a cardinal, so that an operator of infinite rank is never admitted.

The values are in `ℝ≥0`, like `nnnorm`: the definition is an infimum of norms `‖T - A‖₊`, for
which `ℝ≥0` is a conditionally complete order with bottom `0`, so that the infimum needs no
bound below and nonnegativity is part of the type; the trace norm is then a sum in `ℝ≥0∞`.
Mathlib's `LinearMap.singularValues` is real-valued; the bridge is a coercion.

## References

* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press, 1987, §2.3.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The **`i`-th singular value**, or approximation number, of a bounded operator:
`s_i(T) = inf {‖T - A‖ | rank A ≤ i}`, the distance from `T` to the operators of rank at most
`i`.  For a compact operator between Hilbert spaces this is the `i`-th eigenvalue of `√(T† T)`,
enumerated in decreasing order with multiplicities. -/
noncomputable def singularValues (T : E →L[𝕜] F) (i : ℕ) : ℝ≥0 :=
  ⨅ A : {A : E →L[𝕜] F // (A : E →ₗ[𝕜] F).rank ≤ i}, ‖T - A‖₊

instance (i : ℕ) : Nonempty {A : E →L[𝕜] F // (A : E →ₗ[𝕜] F).rank ≤ i} :=
  ⟨⟨0, by simp⟩⟩

variable (T : E →L[𝕜] F)

/-- `s_i(T) ≤ ‖T - A‖₊` for every operator `A` of rank at most `i`. -/
theorem singularValues_le_of_rank_le {i : ℕ} {A : E →L[𝕜] F}
    (hA : (A : E →ₗ[𝕜] F).rank ≤ i) : T.singularValues i ≤ ‖T - A‖₊ :=
  ciInf_le (OrderBot.bddBelow _) (⟨A, hA⟩ : {A : E →L[𝕜] F // (A : E →ₗ[𝕜] F).rank ≤ i})

/-- `s_i(T) ≤ c` as soon as some operator `A` of rank at most `i` has `‖T - A‖₊ ≤ c`. -/
theorem singularValues_le_of_le {i : ℕ} {c : ℝ≥0} {A : E →L[𝕜] F}
    (hA : (A : E →ₗ[𝕜] F).rank ≤ i) (h : ‖T - A‖₊ ≤ c) : T.singularValues i ≤ c :=
  (T.singularValues_le_of_rank_le hA).trans h

/-- If `s_i(T) < c`, some operator `A` of rank at most `i` has `‖T - A‖₊ < c`. -/
theorem exists_rank_le_nnnorm_sub_lt {i : ℕ} {c : ℝ≥0} (h : T.singularValues i < c) :
    ∃ A : E →L[𝕜] F, (A : E →ₗ[𝕜] F).rank ≤ i ∧ ‖T - A‖₊ < c := by
  obtain ⟨⟨A, hA⟩, h⟩ := exists_lt_of_ciInf_lt h
  exact ⟨A, hA, h⟩

/-- `c ≤ s_i(T)` if `c ≤ ‖T - A‖₊` for every operator `A` of rank at most `i`. -/
theorem le_singularValues {i : ℕ} {c : ℝ≥0}
    (h : ∀ A : E →L[𝕜] F, (A : E →ₗ[𝕜] F).rank ≤ i → c ≤ ‖T - A‖₊) :
    c ≤ T.singularValues i :=
  le_ciInf fun A ↦ h A A.2

/-- The singular values are antitone: `s_j(T) ≤ s_i(T)` for `i ≤ j`. -/
theorem antitone_singularValues : Antitone T.singularValues := fun i j hij ↦
  le_singularValues T fun A hA ↦
    T.singularValues_le_of_rank_le (hA.trans (by exact_mod_cast hij))

/-- Alias of `antitone_singularValues`, under the name of `LinearMap.singularValues_antitone`. -/
alias singularValues_antitone := antitone_singularValues

/-- `s_i(T) ≤ ‖T‖₊`: the zero operator has rank `0 ≤ i`. -/
theorem singularValues_le_nnnorm (i : ℕ) : T.singularValues i ≤ ‖T‖₊ :=
  T.singularValues_le_of_le (A := 0) (by simp) (by simp)

/-- `s_0(T) = ‖T‖₊`: the only operator of rank `0` is `0`. -/
theorem singularValues_zero_eq_nnnorm : T.singularValues 0 = ‖T‖₊ := by
  refine le_antisymm (T.singularValues_le_nnnorm 0) (le_singularValues T fun A hA ↦ ?_)
  have hA0 : A = 0 := by
    have h : Subsingleton (LinearMap.range (A : E →ₗ[𝕜] F)) :=
      rank_zero_iff.1 (le_antisymm (by exact_mod_cast hA) zero_le)
    ext x
    exact congrArg Subtype.val (h.elim ⟨A x, x, rfl⟩ 0)
  simp [hA0]

/-- The singular values of the zero operator vanish. -/
@[simp]
theorem singularValues_zero : (0 : E →L[𝕜] F).singularValues = 0 :=
  funext fun i ↦ le_antisymm ((singularValues_le_nnnorm 0 i).trans (by simp)) zero_le

/-- **The singular values are subadditive**: `s_{i+j}(S + T) ≤ s_i(S) + s_j(T)`. -/
theorem singularValues_add_le (S : E →L[𝕜] F) (i j : ℕ) :
    (S + T).singularValues (i + j) ≤ S.singularValues i + T.singularValues j := by
  refine le_of_forall_pos_lt_add' fun ε hε ↦ ?_
  obtain ⟨A, hA, hSA⟩ :=
    S.exists_rank_le_nnnorm_sub_lt (lt_add_of_pos_right (S.singularValues i) (half_pos hε))
  obtain ⟨B, hB, hTB⟩ :=
    T.exists_rank_le_nnnorm_sub_lt (lt_add_of_pos_right (T.singularValues j) (half_pos hε))
  have hAB : ((A + B : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ (i + j : ℕ) := by
    change ((A : E →ₗ[𝕜] F) + B).rank ≤ _
    rw [Nat.cast_add]
    exact (LinearMap.rank_add_le (K := 𝕜) (A : E →ₗ[𝕜] F) B).trans (add_le_add hA hB)
  calc (S + T).singularValues (i + j) ≤ ‖S + T - (A + B)‖₊ :=
        (S + T).singularValues_le_of_rank_le hAB
    _ ≤ ‖S - A‖₊ + ‖T - B‖₊ := by
        rw [show S + T - (A + B) = (S - A) + (T - B) by abel]
        exact nnNorm_add_le _ _
    _ < S.singularValues i + ε / 2 + (T.singularValues j + ε / 2) := add_lt_add hSA hTB
    _ = S.singularValues i + T.singularValues j + ε := by
        rw [add_add_add_comm, add_halves]

/-! ### Trace class -/

/-- An operator is **trace class** if its singular values are summable. -/
def IsTraceClass : Prop :=
  Summable T.singularValues

/-- The **trace norm** `‖T‖₁ = ∑ᵢ s_i(T) ∈ [0, ∞]`.  It is finite exactly for the trace class
operators (`isTraceClass_iff_traceNorm_ne_top`).  For a positive compact operator on a Hilbert
space the singular values are the eigenvalues, and the trace norm is their sum. -/
noncomputable def traceNorm : ℝ≥0∞ :=
  ∑' i, (T.singularValues i : ℝ≥0∞)

theorem isTraceClass_iff_traceNorm_ne_top : T.IsTraceClass ↔ T.traceNorm ≠ ∞ :=
  ENNReal.tsum_coe_ne_top_iff_summable.symm

/-- The operator norm is at most the trace norm. -/
theorem nnnorm_le_traceNorm : (‖T‖₊ : ℝ≥0∞) ≤ T.traceNorm := by
  rw [← singularValues_zero_eq_nnnorm]
  exact le_tsum (fun i ↦ (T.singularValues i : ℝ≥0∞)) 0

/-- The singular values of a trace class operator tend to zero. -/
theorem IsTraceClass.tendsto_singularValues {T : E →L[𝕜] F} (hT : T.IsTraceClass) :
    Filter.Tendsto T.singularValues Filter.atTop (nhds 0) :=
  NNReal.tendsto_atTop_zero_of_summable hT

@[simp]
theorem traceNorm_zero : (0 : E →L[𝕜] F).traceNorm = 0 := by
  simp [traceNorm]

theorem isTraceClass_zero : (0 : E →L[𝕜] F).IsTraceClass := by
  simp [isTraceClass_iff_traceNorm_ne_top]

end ContinuousLinearMap
