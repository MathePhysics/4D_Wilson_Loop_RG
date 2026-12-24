module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
# The determinant of a linear map which respects a direct sum decomposition

If `M` is the internal direct sum of finite free submodules `N i` and `f` maps each `N i` into
itself, then `det f` is the product of the determinants of the restrictions of `f` to the `N i`
(`LinearMap.det_eq_prod_det_restrict`).  This is the determinant analogue of Mathlib's
`LinearMap.trace_eq_sum_trace_restrict`, and is proved in the same way, from the block-diagonal
matrix of `f` in a basis adapted to the decomposition
(`LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal'`) and the determinant of a
block-diagonal matrix with blocks of different sizes (`Matrix.det_blockDiagonal'`).

## Main statements

* `Matrix.det_blockDiagonal'`: the determinant of `blockDiagonal' M` is `∏ i, det (M i)`.
* `LinearMap.det_eq_prod_det_restrict`.

## Implementation notes

Mathlib candidates: `Matrix.det_blockDiagonal'` for `Mathlib/LinearAlgebra/Matrix/Block.lean`
(Mathlib has `Matrix.det_blockDiagonal` for blocks of one size only), and
`LinearMap.det_eq_prod_det_restrict` for `Mathlib/Algebra/DirectSum/LinearMap.lean`, next to
`LinearMap.trace_eq_sum_trace_restrict`.  They are used for the factorisation of the determinant
of a translation-covariant operator over the Bloch cosets (Supplement `S-sec:symbols`,
"Cosets").
-/

open DirectSum Module Set

namespace Matrix

variable {o R : Type*} {m' : o → Type*} [CommRing R] [Fintype o] [DecidableEq o]
  [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]

/-- **The determinant of a block-diagonal matrix** with square blocks of possibly different sizes
is the product of the determinants of the blocks.  See `Matrix.det_blockDiagonal` for blocks of
one size. -/
theorem det_blockDiagonal' (M : ∀ i, Matrix (m' i) (m' i) R) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder o := LinearOrder.lift' _ (Fintype.equivFin o).injective
  rw [(blockTriangular_blockDiagonal' M).det]
  refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ ?_) |>.trans
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  · have : IsEmpty {a : Σ i, m' i // a.1 = i} :=
      ⟨fun a ↦ hi (Finset.mem_image.2 ⟨a.1, Finset.mem_univ _, a.2⟩)⟩
    exact det_isEmpty
  · rw [toSquareBlock_def, ← det_reindex_self (Equiv.sigmaSubtype i)]
    congr 1
    ext x y
    simp [Equiv.sigmaSubtype, blockDiagonal'_apply_eq]

end Matrix

namespace LinearMap

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {N : ι → Submodule R M}
  [DecidableEq ι] [∀ i, Module.Finite R (N i)] [∀ i, Module.Free R (N i)]

/-- **The determinant of an endomorphism of a direct sum is the product of the determinants on
each component**, for an endomorphism which maps each component into itself.

See also `LinearMap.trace_eq_sum_trace_restrict`. -/
theorem det_eq_prod_det_restrict (h : IsInternal N) [Fintype ι] {f : M →ₗ[R] M}
    (hf : ∀ i, MapsTo f (N i) (N i)) :
    LinearMap.det f = ∏ i, LinearMap.det (f.restrict (hf i)) := by
  let b : (i : ι) → Basis _ R (N i) := fun i ↦ Module.Free.chooseBasis R (N i)
  rw [← LinearMap.det_toMatrix (h.collectedBasis b),
    toMatrix_directSum_collectedBasis_eq_blockDiagonal' h h b b hf, Matrix.det_blockDiagonal']
  simp_rw [LinearMap.det_toMatrix]

end LinearMap
