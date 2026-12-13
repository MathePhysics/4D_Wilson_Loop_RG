import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A complex matrix is determined by its form

Two complex square matrices `A`, `B` with `x^* A x = x^* B x` for every vector `x` are equal: the
polarisation identity over `ℂ` (`inner_map_self_eq_zero`) for the linear maps `toEuclideanLin`.

## Main statements

* `Matrix.ext_of_star_dotProduct_mulVec`: `(∀ x, star x ⬝ᵥ A *ᵥ x = star x ⬝ᵥ B *ᵥ x) → A = B`.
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

end Matrix
