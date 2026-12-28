module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.SingularValues
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Hilbert–Schmidt norm of a bounded operator

The *Hilbert–Schmidt norm* of a bounded operator `T` is `‖T‖_HS = (∑ᵢ s_i(T)²)^{1/2} ∈ [0, ∞]`,
the `ℓ²` norm of its singular values (approximation numbers, `ContinuousLinearMap.singularValues`),
as the trace norm (`ContinuousLinearMap.traceNorm`) is their `ℓ¹` norm.  Between Hilbert spaces
this is the Hilbert–Schmidt norm of the spectral theory, `(∑ᵢ ‖T eᵢ‖²)^{1/2}` for every Hilbert
basis `(eᵢ)` (`hilbertSchmidtNormSq_eq_tsum_hilbertBasis`, `sorry`: the singular values of a
compact operator are the eigenvalues of `√(T† T)`), and it is finite exactly for the
Hilbert–Schmidt operators.  Like the singular values,
the definition needs no spectral theory and no basis.

## Main definitions

* `ContinuousLinearMap.IsHilbertSchmidt T`: the squares of the singular values are summable.
* `ContinuousLinearMap.hilbertSchmidtNormSq T`: the square `‖T‖²_HS = ∑ᵢ s_i(T)²`, in `ℝ≥0∞`.

## Main statements

* `ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtNormSq_ne_top`.
* `ContinuousLinearMap.nnnorm_sq_le_hilbertSchmidtNormSq`: `‖T‖² ≤ ‖T‖²_HS`.
* `ContinuousLinearMap.hilbertSchmidtNormSq_eq_tsum_hilbertBasis` (`sorry`): between Hilbert
  spaces, `‖T‖²_HS = ∑ᵢ ‖T eᵢ‖²` for every Hilbert basis `(eᵢ)`.

## Implementation notes

The square of the norm is the primary object: it is a sum, it is what the estimates bound
(`‖[P, B]‖²_HS = 𝔼 |𝟙 - 𝟙|²` in [FV] §4), and it needs no real powers in `ℝ≥0∞`.

## References

* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press, 1987, §2.11.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)

/-- An operator is **Hilbert–Schmidt** if the squares of its singular values are summable. -/
def IsHilbertSchmidt : Prop :=
  Summable fun i ↦ T.singularValues i ^ 2

/-- The **square of the Hilbert–Schmidt norm**, `‖T‖²_HS = ∑ᵢ s_i(T)² ∈ [0, ∞]`, the square of
the `ℓ²` norm of the singular values.  It is finite exactly for the Hilbert–Schmidt operators
(`isHilbertSchmidt_iff_hilbertSchmidtNormSq_ne_top`). -/
noncomputable def hilbertSchmidtNormSq : ℝ≥0∞ :=
  ∑' i, (T.singularValues i : ℝ≥0∞) ^ 2

theorem isHilbertSchmidt_iff_hilbertSchmidtNormSq_ne_top :
    T.IsHilbertSchmidt ↔ T.hilbertSchmidtNormSq ≠ ∞ := by
  simp only [hilbertSchmidtNormSq, ← ENNReal.coe_pow, ENNReal.tsum_coe_ne_top_iff_summable,
    IsHilbertSchmidt]

/-- The square of the operator norm is at most the square of the Hilbert–Schmidt norm. -/
theorem nnnorm_sq_le_hilbertSchmidtNormSq : (‖T‖₊ : ℝ≥0∞) ^ 2 ≤ T.hilbertSchmidtNormSq := by
  rw [← singularValues_zero_eq_nnnorm]
  exact le_tsum (fun i ↦ (T.singularValues i : ℝ≥0∞) ^ 2) 0

@[simp]
theorem hilbertSchmidtNormSq_zero : (0 : E →L[𝕜] F).hilbertSchmidtNormSq = 0 := by
  simp [hilbertSchmidtNormSq]

theorem isHilbertSchmidt_zero : (0 : E →L[𝕜] F).IsHilbertSchmidt := by
  simp [isHilbertSchmidt_iff_hilbertSchmidtNormSq_ne_top]

section Hilbert

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The Hilbert–Schmidt norm in a Hilbert basis**: between Hilbert spaces,
`‖T‖²_HS = ∑ᵢ ‖T eᵢ‖²` for every Hilbert basis `(eᵢ)` of the source.  For a compact `T`, the
singular values are the eigenvalues of `√(T† T)` (Allakhverdiev), and in an orthonormal
eigenbasis of `T† T` both sides are `∑ᵢ s_i(T)²`; the sum `∑ᵢ ‖T eᵢ‖² = ∑ᵢ ⟪eᵢ, T† T eᵢ⟫` is the
trace of the positive operator `T† T`, the same in every Hilbert basis.  If `T` is not compact
both sides are infinite: `s_i(T) ≥ dist(T, compacts) > 0` for every `i`, and an operator with
`∑ᵢ ‖T eᵢ‖² < ∞` is a limit in norm of finite-rank operators.  This is the form in which [FV]
§4 computes `‖[P_{m,K}, B_K]‖²_HS` as a double integral of the kernel.  Spectral theory; not yet
proved. -/
theorem hilbertSchmidtNormSq_eq_tsum_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    (T : E →L[𝕜] F) : T.hilbertSchmidtNormSq = ∑' i, (‖T (b i)‖₊ : ℝ≥0∞) ^ 2 := by
  sorry

end Hilbert

end ContinuousLinearMap
