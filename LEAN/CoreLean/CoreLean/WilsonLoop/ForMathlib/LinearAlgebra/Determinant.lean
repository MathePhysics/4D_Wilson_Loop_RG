import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The determinant of a block-triangular linear map

For a linear map `T` of a product `M₁ × M₂` of finite free modules whose block `M₂ → M₁` (or
`M₁ → M₂`) vanishes, `det T` is the product of the determinants of the diagonal blocks
`M₁ → M₁` and `M₂ → M₂` (`LinearMap.det_eq_mul_of_fst_comp_comp_inr_eq_zero`,
`LinearMap.det_eq_mul_of_snd_comp_comp_inl_eq_zero`); in particular, if `T` is the identity on
one factor modulo the other, `det T` is the determinant of its block on the other factor
(`LinearMap.det_eq_of_fst_comp_eq_fst`, `LinearMap.det_eq_of_snd_comp_eq_snd`).  These are
`Matrix.det_fromBlocks_zero₁₂` and `Matrix.det_fromBlocks_zero₂₁` for linear maps.

## Main statements

* `LinearMap.toMatrix_prod_eq_fromBlocks`: the matrix of a linear map `M₁ × M₂ → M₁' × M₂'` in
  product bases is the block matrix of its four blocks.
* `LinearMap.det_eq_mul_of_fst_comp_comp_inr_eq_zero`,
  `LinearMap.det_eq_mul_of_snd_comp_comp_inl_eq_zero`: the determinant of a block-triangular map.
* `LinearMap.det_eq_of_fst_comp_eq_fst`, `LinearMap.det_eq_of_snd_comp_eq_snd`.

## Implementation notes

`LinearMap.toMatrix_prod_eq_fromBlocks` is in current Mathlib (`Mathlib/LinearAlgebra/Matrix/
ToLin.lean`) with this statement, but not in the version pinned here; it is to be removed at the
next bump.  The determinant lemmas are Mathlib candidates for
`Mathlib/LinearAlgebra/Matrix/Block.lean`.
-/

open Module

-- TODO: in Mathlib, remove at bump
/-- **The matrix of a linear map of products in product bases** is the block matrix of its four
blocks `fst ∘ φ ∘ inl`, `fst ∘ φ ∘ inr`, `snd ∘ φ ∘ inl` and `snd ∘ φ ∘ inr`. -/
theorem LinearMap.toMatrix_prod_eq_fromBlocks {R : Type*} [CommSemiring R] {m n : Type*}
    [Fintype n] [DecidableEq n] {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R M₁] [Module R M₂] (v₁ : Basis n R M₁) (v₂ : Basis m R M₂) [Fintype m]
    {m' n' M₁' M₂' : Type*} [Finite n'] [Finite m'] [AddCommMonoid M₁'] [AddCommMonoid M₂']
    [Module R M₁'] [Module R M₂'] (v₁' : Basis n' R M₁') (v₂' : Basis m' R M₂') [DecidableEq m]
    (φ : M₁ × M₂ →ₗ[R] M₁' × M₂') :
    toMatrix (v₁.prod v₂) (v₁'.prod v₂') φ =
      Matrix.fromBlocks (toMatrix v₁ v₁' (fst R M₁' M₂' ∘ₗ φ ∘ₗ inl R M₁ M₂))
        (toMatrix v₂ v₁' (fst R M₁' M₂' ∘ₗ φ ∘ₗ inr R M₁ M₂))
        (toMatrix v₁ v₂' (snd R M₁' M₂' ∘ₗ φ ∘ₗ inl R M₁ M₂))
        (toMatrix v₂ v₂' (snd R M₁' M₂' ∘ₗ φ ∘ₗ inr R M₁ M₂)) := by
  ext (i | i) (j | j) <;> simp [toMatrix_apply]

namespace LinearMap

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

/-- The determinant of a linear map of `M₁ × M₂` is that of its block matrix in the product of
chosen bases. -/
private theorem det_eq_det_fromBlocks (T : Module.End R (M₁ × M₂)) :
    LinearMap.det T = (Matrix.fromBlocks
      (toMatrix (Free.chooseBasis R M₁) (Free.chooseBasis R M₁) (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂))
      (toMatrix (Free.chooseBasis R M₂) (Free.chooseBasis R M₁) (fst R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂))
      (toMatrix (Free.chooseBasis R M₁) (Free.chooseBasis R M₂) (snd R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂))
      (toMatrix (Free.chooseBasis R M₂) (Free.chooseBasis R M₂)
        (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂))).det := by
  classical
  rw [← det_toMatrix ((Free.chooseBasis R M₁).prod (Free.chooseBasis R M₂)),
    toMatrix_prod_eq_fromBlocks]

/-- **The determinant of a block-triangular map**: if the block `M₂ → M₁` of a linear map `T` of
`M₁ × M₂` vanishes, `det T` is the product of the determinants of its diagonal blocks. -/
theorem det_eq_mul_of_fst_comp_comp_inr_eq_zero (T : Module.End R (M₁ × M₂))
    (hT : fst R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂ = 0) :
    LinearMap.det T = LinearMap.det (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂) *
      LinearMap.det (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂) := by
  classical
  rw [det_eq_det_fromBlocks, hT, map_zero, Matrix.det_fromBlocks_zero₁₂, det_toMatrix,
    det_toMatrix]

/-- **The determinant of a block-triangular map**: if the block `M₁ → M₂` of a linear map `T` of
`M₁ × M₂` vanishes, `det T` is the product of the determinants of its diagonal blocks. -/
theorem det_eq_mul_of_snd_comp_comp_inl_eq_zero (T : Module.End R (M₁ × M₂))
    (hT : snd R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂ = 0) :
    LinearMap.det T = LinearMap.det (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂) *
      LinearMap.det (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂) := by
  classical
  rw [det_eq_det_fromBlocks, hT, map_zero, Matrix.det_fromBlocks_zero₂₁, det_toMatrix,
    det_toMatrix]

/-- **The determinant of a map which is the identity on the first factor modulo the second**: if
`fst ∘ T = fst`, `det T` is the determinant of the block `snd ∘ T ∘ inr` of `T` on `M₂`. -/
theorem det_eq_of_fst_comp_eq_fst (T : Module.End R (M₁ × M₂))
    (hT : fst R M₁ M₂ ∘ₗ T = fst R M₁ M₂) :
    LinearMap.det T = LinearMap.det (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂) := by
  rw [det_eq_mul_of_fst_comp_comp_inr_eq_zero T (by rw [← comp_assoc, hT, fst_comp_inr]),
    ← comp_assoc, hT, fst_comp_inl, det_id, one_mul]

/-- **The determinant of a map which is the identity on the second factor modulo the first**: if
`snd ∘ T = snd`, `det T` is the determinant of the block `fst ∘ T ∘ inl` of `T` on `M₁`. -/
theorem det_eq_of_snd_comp_eq_snd (T : Module.End R (M₁ × M₂))
    (hT : snd R M₁ M₂ ∘ₗ T = snd R M₁ M₂) :
    LinearMap.det T = LinearMap.det (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂) := by
  rw [det_eq_mul_of_snd_comp_comp_inl_eq_zero T (by rw [← comp_assoc, hT, snd_comp_inl]),
    ← comp_assoc (inr R M₁ M₂), hT, snd_comp_inr, det_id, mul_one]

end LinearMap
