module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Continuous linear endomorphisms near the identity are invertible

If a continuous linear endomorphism `T` of a Banach space satisfies `‖T x - x‖ ≤ c ‖x‖` with a
constant `c < 1`, then `T` is invertible (the series of Neumann) and its inverse is bounded by
`(1 - c)⁻¹`.

## Main statements

* `ContinuousLinearMap.isUnit_of_norm_apply_sub_le`: `T` is a unit.
* `ContinuousLinearMap.mul_norm_ringInverse_apply_le`: `(1 - c) ‖T⁻¹ x‖ ≤ ‖x‖`.
* `ContinuousLinearMap.apply_ringInverse_apply`: `T (T⁻¹ x) = x` for a unit `T`.
* `ContinuousLinearMap.sq_mul_norm_ringInverse_sub_ringInverse_apply_le`: the inverse is Lipschitz.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- `f (f⁻¹ x) = x` for a unit `f` of the continuous linear maps of `M` (`Ring.inverse`). -/
theorem apply_ringInverse_apply {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
    [Module R M] {f : M →L[R] M} (hf : IsUnit f) (x : M) :
    f ((Ring.inverse f : M →L[R] M) x) = x := by
  change (f * Ring.inverse f) x = x
  rw [Ring.mul_inverse_cancel f hf]
  rfl

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {T : E →L[𝕜] E} {c : ℝ}

/-- **A continuous linear endomorphism near the identity is invertible**: if
`‖T x - x‖ ≤ c ‖x‖` for all `x`, with a constant `c < 1`, then `T` is a unit. -/
theorem isUnit_of_norm_apply_sub_le (hc : c < 1) (hT : ∀ x, ‖T x - x‖ ≤ c * ‖x‖) : IsUnit T := by
  have h : ‖1 - T‖ < 1 := by
    refine (opNorm_le_bound _ (le_max_right c 0) fun x ↦ ?_).trans_lt (max_lt hc one_pos)
    rw [← norm_neg]
    simpa using (hT x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg x))
  simpa using isUnit_one_sub_of_norm_lt_one h

/-- **The inverse of an endomorphism near the identity**: if `‖T x - x‖ ≤ c ‖x‖` for all `x`, with a
constant `c < 1`, then `(1 - c) ‖T⁻¹ x‖ ≤ ‖x‖`. -/
theorem mul_norm_ringInverse_apply_le (hc : c < 1) (hT : ∀ x, ‖T x - x‖ ≤ c * ‖x‖) (x : E) :
    (1 - c) * ‖(Ring.inverse T : E →L[𝕜] E) x‖ ≤ ‖x‖ := by
  have h := hT ((Ring.inverse T : E →L[𝕜] E) x)
  rw [apply_ringInverse_apply (isUnit_of_norm_apply_sub_le hc hT)] at h
  linarith [norm_le_norm_add_norm_sub x ((Ring.inverse T : E →L[𝕜] E) x)]

/-- **The inverse is Lipschitz near the identity**: if `S` and `T` are within `c < 1` of the
identity and `‖S x - T x‖ ≤ δ ‖x‖` for all `x`, then `(1 - c)² ‖S⁻¹ x - T⁻¹ x‖ ≤ δ ‖x‖`. -/
theorem sq_mul_norm_ringInverse_sub_ringInverse_apply_le {S : E →L[𝕜] E} {δ : ℝ} (hc : c < 1)
    (hS : ∀ x, ‖S x - x‖ ≤ c * ‖x‖) (hT : ∀ x, ‖T x - x‖ ≤ c * ‖x‖) (hδ : 0 ≤ δ)
    (h : ∀ x, ‖S x - T x‖ ≤ δ * ‖x‖) (x : E) :
    (1 - c) ^ 2 * ‖(Ring.inverse S : E →L[𝕜] E) x - (Ring.inverse T : E →L[𝕜] E) x‖ ≤
      δ * ‖x‖ := by
  set y := (Ring.inverse T : E →L[𝕜] E) x
  have hy : T y = x := apply_ringInverse_apply (isUnit_of_norm_apply_sub_le hc hT) x
  have e : (Ring.inverse S : E →L[𝕜] E) x - y = (Ring.inverse S : E →L[𝕜] E) (T y - S y) := by
    have hu : (Ring.inverse S : E →L[𝕜] E) (S y) = y := by
      change (Ring.inverse S * S) y = y
      rw [Ring.inverse_mul_cancel S (isUnit_of_norm_apply_sub_le hc hS)]
      rfl
    rw [map_sub, hu, hy]
  have h₁ := mul_norm_ringInverse_apply_le hc hS (T y - S y)
  rw [← e, norm_sub_rev (T y)] at h₁
  calc _ = (1 - c) * ((1 - c) * ‖(Ring.inverse S : E →L[𝕜] E) x - y‖) := by ring
    _ ≤ (1 - c) * (δ * ‖y‖) := mul_le_mul_of_nonneg_left (h₁.trans (h y)) (by linarith)
    _ = δ * ((1 - c) * ‖y‖) := by ring
    _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_left (mul_norm_ringInverse_apply_le hc hT x) hδ

end ContinuousLinearMap
