module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.HilbertSchmidtBasis

/-!
# The Hilbert–Schmidt norm of a bounded operator

The *Hilbert–Schmidt norm* of a bounded operator `T` is `‖T‖_HS = (∑ᵢ s_i(T)²)^{1/2} ∈ [0, ∞]`,
the `ℓ²` norm of its singular values (approximation numbers, `ContinuousLinearMap.singularValues`),
as the trace norm (`ContinuousLinearMap.traceNorm`) is their `ℓ¹` norm.  Between Hilbert spaces
this is the Hilbert–Schmidt norm of the spectral theory, `(∑ᵢ ‖T eᵢ‖²)^{1/2}` for every Hilbert
basis `(eᵢ)` (`hilbertSchmidtNormSq_eq_tsum_hilbertBasis`), and it is finite exactly for the
Hilbert–Schmidt operators. Like the singular values, the definition needs no basis.

## Main definitions

* `ContinuousLinearMap.IsHilbertSchmidt T`: the squares of the singular values are summable.
* `ContinuousLinearMap.hilbertSchmidtNormSq T`: the square `‖T‖²_HS = ∑ᵢ s_i(T)²`, in `ℝ≥0∞`.

## Main statements

* `ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtNormSq_ne_top`.
* `ContinuousLinearMap.nnnorm_sq_le_hilbertSchmidtNormSq`: `‖T‖² ≤ ‖T‖²_HS`.
* `ContinuousLinearMap.hilbertSchmidtNormSq_eq_tsum_hilbertBasis` gives
  `‖T‖²_HS = ∑ᵢ ‖T eᵢ‖²` for every Hilbert basis `(eᵢ)`.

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
`‖T‖²_HS = ∑ᵢ ‖T eᵢ‖²` for every Hilbert basis `(eᵢ)` of the source. Both sides have the same
finite upper bounds as the sums of `‖T uᵢ‖²` over finite orthonormal families. This also proves
the identity when the sums are infinite. In [FV] §4 this formula expresses
`‖[P_{m,K}, B_K]‖²_HS` as a double integral of the kernel. -/
theorem hilbertSchmidtNormSq_eq_tsum_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    (T : E →L[𝕜] F) : T.hilbertSchmidtNormSq = ∑' i, (‖T (b i)‖₊ : ℝ≥0∞) ^ 2 := by
  apply ENNReal.eq_of_forall_le_nnreal_iff
  intro c
  rw [hilbertSchmidtNormSq, ENNReal.tsum_eq_iSup_nat, iSup_le_iff]
  simp only [← ENNReal.coe_pow, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
  constructor
  · intro h
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let e := (Fintype.equivFin s).symm
    rw [← Finset.sum_coe_sort, ← e.sum_comp, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
    have hu := (b.orthonormal.comp (fun i : s ↦ i.val) Subtype.val_injective).comp e e.injective
    exact (T.sum_nnNorm_sq_le_sum_singularValues_sq hu).trans (h _)
  · intro h n
    apply T.sum_singularValues_sq_le_of_orthonormal
    intro k _ u hu
    have hle := (T.tsum_eNorm_sq_le_of_orthonormal b hu).trans h
    simpa only [tsum_fintype, eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofNNReal_finsetSum,
      ENNReal.coe_le_coe] using hle

end Hilbert

end ContinuousLinearMap
