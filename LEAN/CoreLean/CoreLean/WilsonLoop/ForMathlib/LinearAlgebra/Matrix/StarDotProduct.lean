module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The form of a complex matrix

Two complex square matrices `A`, `B` with `x^* A x = x^* B x` for every vector `x` are equal: the
polarisation identity over `ℂ` (`inner_map_self_eq_zero`) for the linear maps `toEuclideanLin`.
The form of a conjugate `Aᴴ B A` is the form of `B` at `A x`.  The form of a symmetric matrix at
`x` is the sum of its forms at the real and imaginary parts of `x`.

## Main statements

* `Matrix.ext_of_star_dotProduct_mulVec`: `(∀ x, star x ⬝ᵥ A *ᵥ x = star x ⬝ᵥ B *ᵥ x) → A = B`.
* `Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec`: `x^* (Aᴴ B A) x = (A x)^* B (A x)`.
* `Matrix.star_dotProduct_mulVec_eq_add_re_im`: `x^* M x = (ℜx)^* M (ℜx) + (ℑx)^* M (ℑx)` for
  `Mᵀ = M`.
-/

namespace Matrix

/-- **Two complex matrices with the same form are equal**: `x^* A x = x^* B x` for all `x` implies
`A = B` (the polarisation identity over `ℂ`, `inner_map_self_eq_zero`). -/
theorem ext_of_star_dotProduct_mulVec {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (h : ∀ x, star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  rw [← sub_eq_zero, ← map_eq_zero_iff _ (toEuclideanLin (m := n) (n := n) (𝕜 := ℂ)).injective,
    ← inner_map_self_eq_zero]
  intro x
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [map_sub, LinearMap.sub_apply, WithLp.ofLp_sub, ofLp_toLpLin, toLin'_apply, star_sub,
    dotProduct_sub]
  have e (M : Matrix n n ℂ) :
      x.ofLp ⬝ᵥ star (M *ᵥ x.ofLp) = star (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  rw [e, e, h, sub_self]

/-- **The form of a conjugate**: `x^* (Aᴴ B A) x = (A x)^* B (A x)`. -/
theorem star_dotProduct_conjTranspose_mul_mul_mulVec {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] [StarRing R] (A : Matrix m n R) (B : Matrix m m R) (x : n → R) :
    star x ⬝ᵥ ((Aᴴ * B * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- **The form of a symmetric matrix at a complex vector is the sum of the forms at its real and
imaginary parts**: `x^* M x = (ℜx)^* M (ℜx) + (ℑx)^* M (ℑx)` for `Mᵀ = M`. -/
theorem star_dotProduct_mulVec_eq_add_re_im {β : Type*} [Fintype β] {M : Matrix β β ℂ}
    (hM : Mᵀ = M) (x : β → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = star (fun b ↦ ((x b).re : ℂ)) ⬝ᵥ (M *ᵥ fun b ↦ ((x b).re : ℂ)) +
      star (fun b ↦ ((x b).im : ℂ)) ⬝ᵥ (M *ᵥ fun b ↦ ((x b).im : ℂ)) := by
  set X : β → ℂ := fun b ↦ ((x b).re : ℂ)
  set Y : β → ℂ := fun b ↦ ((x b).im : ℂ)
  have hx : x = X + Complex.I • Y := funext fun b ↦ by
    simp only [X, Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, Complex.re_add_im]
  have hX : star X = X := funext fun b ↦ by simp [X]
  have hY : star Y = Y := funext fun b ↦ by simp [Y]
  have hXY : Y ⬝ᵥ (M *ᵥ X) = X ⬝ᵥ (M *ᵥ Y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [hx, star_add, star_smul, hX, hY, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hXY,
    Complex.star_def, Complex.conj_I, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (-(Y ⬝ᵥ (M *ᵥ Y))) * Complex.I_sq

end Matrix
