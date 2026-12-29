module

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrices which annihilate a vector on both sides

A square matrix `r` *annihilates* a vector `v` on both sides if `r *ᵥ v = 0` and
`star v ᵥ* r = 0`.  This is the transversality of the symbols of translation invariant quadratic
forms which vanish on the gradients, with `v` the symbol of the gradient (for example the first
two relations of Supplement `S-eq:level-symbols`).  The relation is closed under the linear
operations on `r`.

## Main definitions

* `Matrix.Annihilates r v`: `r *ᵥ v = 0` and `star v ᵥ* r = 0`.

## Main statements

* `Matrix.annihilates_zero`, `Matrix.annihilates_zero_right`, `Matrix.Annihilates.add`,
  `Matrix.Annihilates.neg`, `Matrix.Annihilates.sub`, `Matrix.Annihilates.smul`,
  `Matrix.Annihilates.sum`, `Matrix.Annihilates.smul_right`: the closure properties.
* `Matrix.Annihilates.star_add_dotProduct_mulVec_add`: **the form of `r` does not see `v`**,
  `(w + v)^* r (w + v) = w^* r w` (the blindness of the forms to the gradients, Supplement
  `S-lem:level-sums`).
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n]

section Semiring

variable [NonUnitalNonAssocSemiring R] [Star R]

/-- **`r` annihilates `v` on both sides**: `r *ᵥ v = 0` and `star v ᵥ* r = 0`. -/
structure Annihilates (r : Matrix n n R) (v : n → R) : Prop where
  /-- `r v = 0`. -/
  mulVec_eq_zero : r *ᵥ v = 0
  /-- `v^* r = 0`. -/
  star_vecMul_eq_zero : star v ᵥ* r = 0

theorem annihilates_iff {r : Matrix n n R} {v : n → R} :
    r.Annihilates v ↔ r *ᵥ v = 0 ∧ star v ᵥ* r = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[simp]
theorem annihilates_zero (v : n → R) : (0 : Matrix n n R).Annihilates v :=
  ⟨zero_mulVec v, vecMul_zero _⟩

theorem Annihilates.add {r s : Matrix n n R} {v : n → R} (hr : r.Annihilates v)
    (hs : s.Annihilates v) : (r + s).Annihilates v :=
  ⟨by rw [add_mulVec, hr.1, hs.1, add_zero], by rw [vecMul_add, hr.2, hs.2, add_zero]⟩

theorem Annihilates.sum {ι : Type*} {s : Finset ι} {r : ι → Matrix n n R} {v : n → R}
    (h : ∀ i ∈ s, (r i).Annihilates v) : (∑ i ∈ s, r i).Annihilates v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Semiring

section StarAddMonoid

variable [NonUnitalNonAssocSemiring R] [StarAddMonoid R]

@[simp]
theorem annihilates_zero_right (r : Matrix n n R) : r.Annihilates 0 :=
  ⟨mulVec_zero r, by rw [star_zero, zero_vecMul]⟩

end StarAddMonoid

section NonUnitalSemiring

variable [NonUnitalSemiring R] [StarAddMonoid R]

/-- **The form of a matrix does not see a vector it annihilates on both sides**:
`(w + v)^* r (w + v) = w^* r w`. -/
theorem Annihilates.star_add_dotProduct_mulVec_add {r : Matrix n n R} {v : n → R}
    (h : r.Annihilates v) (w : n → R) :
    star (w + v) ⬝ᵥ (r *ᵥ (w + v)) = star w ⬝ᵥ (r *ᵥ w) := by
  rw [mulVec_add, h.mulVec_eq_zero, add_zero, star_add, add_dotProduct,
    dotProduct_mulVec (star v), h.star_vecMul_eq_zero, zero_dotProduct, add_zero]

end NonUnitalSemiring

section Ring

variable [NonUnitalNonAssocRing R] [Star R]

theorem Annihilates.neg {r : Matrix n n R} {v : n → R} (hr : r.Annihilates v) :
    (-r).Annihilates v :=
  ⟨by rw [neg_mulVec, hr.1, neg_zero], by rw [vecMul_neg, hr.2, neg_zero]⟩

theorem Annihilates.sub {r s : Matrix n n R} {v : n → R} (hr : r.Annihilates v)
    (hs : s.Annihilates v) : (r - s).Annihilates v := by
  simpa only [sub_eq_add_neg] using hr.add hs.neg

end Ring

section CommSemiring

variable [CommSemiring R] [Star R]

theorem Annihilates.smul {r : Matrix n n R} {v : n → R} (hr : r.Annihilates v) (c : R) :
    (c • r).Annihilates v :=
  ⟨by rw [smul_mulVec, hr.1, smul_zero], by rw [vecMul_smul, hr.2, smul_zero]⟩

end CommSemiring

section StarRing

variable [CommSemiring R] [StarRing R]

/-- A matrix which annihilates `v` annihilates the multiples of `v`. -/
theorem Annihilates.smul_right {r : Matrix n n R} {v : n → R} (hr : r.Annihilates v) (c : R) :
    r.Annihilates (c • v) :=
  ⟨by rw [mulVec_smul, hr.1, smul_zero], by rw [star_smul, smul_vecMul, hr.2, smul_zero]⟩

/-- **A congruence `Aᴴ r A` annihilates `v` if `r` annihilates `A v`**: `Aᴴ r A v = Aᴴ (r (A v))`
and `v^* Aᴴ r A = (A v)^* r A`. -/
theorem Annihilates.conjTranspose_mul_mul {m : Type*} [Fintype m] {r : Matrix m m R}
    {A : Matrix m n R} {v : n → R} (hr : r.Annihilates (A *ᵥ v)) :
    (Aᴴ * r * A).Annihilates v :=
  ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, hr.1, mulVec_zero],
    by rw [← vecMul_vecMul, ← vecMul_vecMul, ← star_mulVec, hr.2, zero_vecMul]⟩

end StarRing

end Matrix
