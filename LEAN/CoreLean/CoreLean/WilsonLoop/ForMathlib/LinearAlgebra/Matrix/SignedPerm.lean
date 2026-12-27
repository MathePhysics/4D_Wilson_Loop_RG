module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm

/-!
# Signed permutation matrices

The matrix `P_R` of a signed permutation `R = (σ, ε)` of `ι` (`SignedPerm`): `(P_R)_{σ i, i} = ε_i`
and `0` elsewhere, so that `(P_R x)_{σ i} = ε_i x_i`, the action `SignedPerm.linearIsometryEquiv`
of `R` on the coordinates.  These are the orthogonal matrices with entries in `{0, ±1}`, the
hyperoctahedral group of the symmetries of the cube.

## Main definitions

* `SignedPerm.toMatrix R`: the signed permutation matrix of `R`, over any ring.
* `SignedPerm.toMatrixHom`: the same as a homomorphism of monoids into the matrices.
* `SignedPerm.conjMatrix R`: the conjugation `A ↦ P_R A P_Rᵀ`, a linear equivalence.

## Main statements

* `SignedPerm.toMatrix_mulVec_apply_perm`, `SignedPerm.toMatrix_mulVec`: `(P_R x)_{σ i} = ε_i x_i`.
* `SignedPerm.toMatrix_eq_permMatrix_mul_diagonal`: `P_R = Π_σ diag(ε)`, with Mathlib's
  permutation matrix `Π_σ = (σ⁻¹).permMatrix`; `SignedPerm.det_toMatrix`:
  `det P_R = sgn σ · Π_i ε_i`.
* `SignedPerm.toMatrix_mul`, `SignedPerm.toMatrix_one`: `R ↦ P_R` is a homomorphism.
* `SignedPerm.toMatrix_inv`, `SignedPerm.transpose_toMatrix_mul_toMatrix`,
  `SignedPerm.toMatrix_mul_transpose_toMatrix`: `P_{R⁻¹} = P_Rᵀ`, and `P_R` is orthogonal;
  `SignedPerm.conjTranspose_toMatrix`: over a star ring, `P_Rᴴ = P_Rᵀ`, so that `P_R` is unitary.
* `SignedPerm.toMatrix_reflection`: the reflection of the coordinate `i` is
  `diag(1, …, -1, …, 1)`.
* `SignedPerm.toEuclideanCLM_toMatrix`: on `EuclideanSpace 𝕜 ι`, `P_R` acts as
  `R.linearIsometryEquiv 2 𝕜 𝕜`.

## References

* Balaban supplement, `lem:second-order-vanishing`: `ρ(R, 0)` is the signed permutation matrix of
  `R`; the remark after `lem:angular-coefficient`: `Ψ_F(Rξ) = R Ψ_F(ξ) R⁻¹`.
-/

@[expose] public section

open Matrix

namespace SignedPerm

variable {ι : Type*} [DecidableEq ι] {α : Type*}

section Ring

variable [Ring α]

/-- **The signed permutation matrix** of `R = (σ, ε)`: `(P_R)_{j i} = ε_i` if `j = σ i`, and `0`
otherwise, so that `(P_R x)_{σ i} = ε_i x_i`. -/
def toMatrix (R : SignedPerm ι) : Matrix ι ι α :=
  of fun j i ↦ if j = R.perm i then ((R.sign i : ℤ) : α) else 0

theorem toMatrix_apply (R : SignedPerm ι) (j i : ι) :
    (R.toMatrix : Matrix ι ι α) j i = if j = R.perm i then ((R.sign i : ℤ) : α) else 0 :=
  rfl

/-- The entries of `P_R` in the column `i` and the row `σ i`. -/
@[simp]
theorem toMatrix_apply_perm (R : SignedPerm ι) (i : ι) :
    (R.toMatrix : Matrix ι ι α) (R.perm i) i = ((R.sign i : ℤ) : α) := by
  simp [toMatrix_apply]

/-- The entries of `P_R` in the row `j`: `ε_{σ⁻¹ j}` in the column `σ⁻¹ j`. -/
theorem toMatrix_apply_eq (R : SignedPerm ι) (j i : ι) :
    (R.toMatrix : Matrix ι ι α) j i =
      if i = R.perm.symm j then ((R.sign i : ℤ) : α) else 0 := by
  rw [toMatrix_apply]
  congr 1
  exact propext ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩

@[simp]
theorem toMatrix_one : ((1 : SignedPerm ι).toMatrix : Matrix ι ι α) = 1 := by
  refine Matrix.ext fun j i ↦ ?_
  simp [toMatrix_apply, Matrix.one_apply]

/-- **`P_{R⁻¹} = P_Rᵀ`**. -/
theorem toMatrix_inv (R : SignedPerm ι) :
    (R⁻¹.toMatrix : Matrix ι ι α) = R.toMatrixᵀ := by
  refine Matrix.ext fun j i ↦ ?_
  simp only [toMatrix_apply, inv_perm, inv_sign, transpose_apply]
  by_cases h : i = R.perm j
  · subst h
    simp [Int.units_inv_eq_self]
  · simp only [h, ↓reduceIte, ite_eq_right_iff]
    rintro rfl
    simp at h

/-- **The reflection of the coordinate `i`** is the diagonal matrix with `-1` at `i` and `1`
elsewhere. -/
theorem toMatrix_reflection (i : ι) :
    ((reflection i).toMatrix : Matrix ι ι α) = diagonal fun j ↦ if j = i then -1 else 1 := by
  refine Matrix.ext fun j k ↦ ?_
  simp only [toMatrix_apply, reflection_perm, Equiv.Perm.one_apply, reflection_sign, diagonal_apply]
  split_ifs <;> simp_all [apply_ite]

section Fintype

variable [Fintype ι]

/-- **`P_R` is a permutation matrix times a diagonal matrix of signs**: `P_R = Π_σ diag(ε)`, with
Mathlib's permutation matrix `Π_σ = permMatrixHom σ = (σ⁻¹).permMatrix` of `σ`, which maps
`e_i` to `e_{σ i}`. -/
theorem toMatrix_eq_permMatrix_mul_diagonal (R : SignedPerm ι) :
    (R.toMatrix : Matrix ι ι α) =
      R.perm⁻¹.permMatrix α * diagonal fun i ↦ ((R.sign i : ℤ) : α) := by
  refine Matrix.ext fun j i ↦ ?_
  simp [toMatrix_apply, mul_diagonal, PEquiv.toMatrix_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq]

/-- **`P_R` is `Π_σ diag(ε)`** with `Π_σ = permMatrixHom σ`
(`toMatrix_eq_permMatrix_mul_diagonal`). -/
theorem toMatrix_eq_permMatrixHom_mul_diagonal (R : SignedPerm ι) :
    (R.toMatrix : Matrix ι ι α) =
      Matrix.permMatrixHom R.perm * diagonal fun i ↦ ((R.sign i : ℤ) : α) :=
  toMatrix_eq_permMatrix_mul_diagonal R

/-- **`(P_R x)_j = ε_{σ⁻¹ j} x_{σ⁻¹ j}`**. -/
theorem toMatrix_mulVec (R : SignedPerm ι) (x : ι → α) (j : ι) :
    (R.toMatrix *ᵥ x) j = ((R.sign (R.perm.symm j) : ℤ) : α) * x (R.perm.symm j) := by
  simp [mulVec, dotProduct, toMatrix_apply_eq]

/-- **`(P_R x)_{σ i} = ε_i x_i`**. -/
@[simp]
theorem toMatrix_mulVec_apply_perm (R : SignedPerm ι) (x : ι → α) (i : ι) :
    (R.toMatrix *ᵥ x) (R.perm i) = ((R.sign i : ℤ) : α) * x i := by
  simp [toMatrix_mulVec]

/-- `P_R` maps the basis vector `e_i` to `ε_i e_{σ i}`. -/
theorem toMatrix_mulVec_single (R : SignedPerm ι) (i : ι) (a : α) :
    R.toMatrix *ᵥ Pi.single i a = Pi.single (R.perm i) (((R.sign i : ℤ) : α) * a) := by
  ext j
  rw [toMatrix_mulVec]
  by_cases h : j = R.perm i
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' ↦ h (by simp [← h']), mul_zero]

/-- **The matrix of a product is the product of the matrices.** -/
theorem toMatrix_mul (R S : SignedPerm ι) :
    ((R * S).toMatrix : Matrix ι ι α) = R.toMatrix * S.toMatrix := by
  refine Matrix.ext fun j i ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (S.perm i) (fun k _ hk ↦ by
    simp [toMatrix_apply, hk]) (by simp)]
  simp only [toMatrix_apply, mul_perm, Equiv.Perm.mul_apply, mul_sign, ↓reduceIte, Units.val_mul,
    Int.cast_mul]
  split_ifs <;> simp

variable (ι α) in
/-- **The signed permutation matrices**, `R ↦ P_R`, as a homomorphism of monoids. -/
@[simps]
def toMatrixHom : SignedPerm ι →* Matrix ι ι α where
  toFun R := R.toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

/-- `P_Rᵀ P_R = 1`: the signed permutation matrices are orthogonal. -/
@[simp]
theorem transpose_toMatrix_mul_toMatrix (R : SignedPerm ι) :
    (R.toMatrixᵀ : Matrix ι ι α) * R.toMatrix = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, inv_mul_cancel, toMatrix_one]

/-- `P_R P_Rᵀ = 1`: the signed permutation matrices are orthogonal. -/
@[simp]
theorem toMatrix_mul_transpose_toMatrix (R : SignedPerm ι) :
    (R.toMatrix : Matrix ι ι α) * R.toMatrixᵀ = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, mul_inv_cancel, toMatrix_one]

end Fintype

end Ring

section CommRing

variable [CommRing α] [Fintype ι]

/-- **`det P_R = sgn σ · Π_i ε_i`**. -/
theorem det_toMatrix (R : SignedPerm ι) :
    (R.toMatrix : Matrix ι ι α).det = (Equiv.Perm.sign R.perm : ℤ) * ∏ i, ((R.sign i : ℤ) : α) := by
  rw [toMatrix_eq_permMatrix_mul_diagonal, det_mul, det_permutation, det_diagonal,
    Equiv.Perm.sign_inv]

end CommRing

section Conj

variable [CommRing α] [Fintype ι]

/-- **The conjugation by a signed permutation matrix**, `A ↦ P_R A P_Rᵀ`, as a linear
equivalence of the matrices, with inverse `A ↦ P_Rᵀ A P_R`. -/
def conjMatrix (R : SignedPerm ι) : Matrix ι ι α ≃ₗ[α] Matrix ι ι α where
  toFun A := R.toMatrix * A * R.toMatrixᵀ
  invFun A := R.toMatrixᵀ * A * R.toMatrix
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv A := by
    simp only [← mul_assoc, transpose_toMatrix_mul_toMatrix, one_mul]
    rw [mul_assoc, transpose_toMatrix_mul_toMatrix, mul_one]
  right_inv A := by
    simp only [← mul_assoc, toMatrix_mul_transpose_toMatrix, one_mul]
    rw [mul_assoc, toMatrix_mul_transpose_toMatrix, mul_one]

@[simp]
theorem conjMatrix_apply (R : SignedPerm ι) (A : Matrix ι ι α) :
    R.conjMatrix A = R.toMatrix * A * R.toMatrixᵀ :=
  rfl

theorem conjMatrix_symm_apply (R : SignedPerm ι) (A : Matrix ι ι α) :
    R.conjMatrix.symm A = R.toMatrixᵀ * A * R.toMatrix :=
  rfl

end Conj

section StarRing

variable [Ring α] [StarRing α]

/-- **`P_Rᴴ = P_Rᵀ`**: the entries of `P_R` are integers. -/
theorem conjTranspose_toMatrix (R : SignedPerm ι) :
    (R.toMatrixᴴ : Matrix ι ι α) = R.toMatrixᵀ := by
  refine Matrix.ext fun j i ↦ ?_
  simp only [conjTranspose_apply, transpose_apply, toMatrix_apply]
  split_ifs <;> simp

variable [Fintype ι]

/-- `P_Rᴴ P_R = 1`: the signed permutation matrices are unitary. -/
@[simp]
theorem conjTranspose_toMatrix_mul_toMatrix (R : SignedPerm ι) :
    (R.toMatrixᴴ : Matrix ι ι α) * R.toMatrix = 1 := by
  rw [conjTranspose_toMatrix, transpose_toMatrix_mul_toMatrix]

/-- `P_R P_Rᴴ = 1`: the signed permutation matrices are unitary. -/
@[simp]
theorem toMatrix_mul_conjTranspose_toMatrix (R : SignedPerm ι) :
    (R.toMatrix : Matrix ι ι α) * R.toMatrixᴴ = 1 := by
  rw [conjTranspose_toMatrix, toMatrix_mul_transpose_toMatrix]

end StarRing

section Euclidean

variable {𝕜 : Type*} [RCLike 𝕜] [Fintype ι]

/-- **The matrix `P_R` acts on `EuclideanSpace 𝕜 ι` as `R` acts on the coordinates**
(`SignedPerm.linearIsometryEquiv`). -/
theorem toEuclideanCLM_toMatrix (R : SignedPerm ι) :
    toEuclideanCLM (n := ι) (𝕜 := 𝕜) R.toMatrix =
      (R.linearIsometryEquiv 2 𝕜 𝕜 : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) := by
  ext1 x
  ext j
  rw [ofLp_toEuclideanCLM, toMatrix_mulVec]
  simp [linearIsometryEquiv_apply, zsmul_eq_mul]

end Euclidean

end SignedPerm
