module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

/-!
# A symmetric continuous bilinear map is determined by its values on the diagonal

Two symmetric continuous bilinear maps `B, C : M →L M →L N` with `B(x, x) = C(x, x)` for every `x`
are equal, `2` being nonzero (`ContinuousLinearMap.ext_of_isSymm`): the polarisation identity
`B(x, y) = ½(B(x + y, x + y) - B(x, x) - B(y, y))`, which is Mathlib's
`QuadraticMap.associated_left_inverse` for the underlying bilinear maps.  It is the analogue, for
continuous bilinear maps with values in any normed space, of Mathlib's
`LinearMap.BilinForm.ext_of_isSymm` (bilinear forms with values in the field), and identifies a
second derivative with a symmetric bilinear expression from the second derivatives along the
lines.  The same identity, in the form `B(x, y) = B(z₊, z₊) - B(z₋, z₋)` with `z± = ½(x ± y)`,
bounds the norm of `B` by twice the supremum of `‖B(x, x)‖` on the unit ball
(`ContinuousLinearMap.opNorm_le_two_mul_of_isSymm`), over `ℝ` or `ℂ`.  Mathlib candidates, for
`Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean`.
-/

namespace ContinuousLinearMap

/-- **Two symmetric continuous bilinear maps which agree on the diagonal are equal** (the
polarisation identity), `2` being nonzero; compare `LinearMap.BilinForm.ext_of_isSymm`. -/
theorem ext_of_isSymm {𝕜 M N : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)]
    [NormedAddCommGroup M] [NormedSpace 𝕜 M] [NormedAddCommGroup N] [NormedSpace 𝕜 N]
    {B C : M →L[𝕜] M →L[𝕜] N} (hB : ∀ x y, B x y = B y x) (hC : ∀ x y, C x y = C y x)
    (h : ∀ x, B x x = C x x) : B = C := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero two_ne_zero
  refine toLinearMap₁₂_injective ?_
  rw [← QuadraticMap.associated_left_inverse 𝕜 (B₁ := B.toLinearMap₁₂) hB,
    ← QuadraticMap.associated_left_inverse 𝕜 (B₁ := C.toLinearMap₁₂) hC]
  congr 1
  ext x
  exact h x

/-- **Polarisation bound**: a symmetric continuous bilinear map `B` over `ℝ` or `ℂ` with
`‖B(x, x)‖ ≤ C` for `‖x‖ ≤ 1` has norm at most `2 C`.  For `‖x‖ = ‖y‖ = 1`,
`B(x, y) = B(z₊, z₊) - B(z₋, z₋)` with `z± = ½(x ± y)` in the unit ball.  The constant `2` is
the best possible for general normed spaces, over `ℝ` and over `ℂ`: the form `x₁y₂ + x₂y₁` on
`ℓ¹(Fin 2)` has `‖B(x, x)‖ = 2 |x₁x₂| ≤ ½` on the unit ball and `B(e₁, e₂) = 1`.  On an inner
product space the parallelogram law improves it to `1`. -/
theorem opNorm_le_two_mul_of_isSymm {𝕜 M N : Type*} [RCLike 𝕜] [SeminormedAddCommGroup M]
    [NormedSpace 𝕜 M] [SeminormedAddCommGroup N] [NormedSpace 𝕜 N] {B : M →L[𝕜] M →L[𝕜] N}
    (hB : ∀ x y, B x y = B y x) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ 1 → ‖B x x‖ ≤ C) : ‖B‖ ≤ 2 * C := by
  have hC0 : 0 ≤ 2 * C := by simpa using hC 0 (by simp)
  -- the points `½(x ± y)` of the unit ball
  have hz : ∀ x y : M, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : 𝕜, ‖ε‖ = 1 → ‖(2⁻¹ : 𝕜) • (x + ε • y)‖ ≤ 1 := by
    intro x y hx hy ε hε
    rw [norm_smul, norm_inv, RCLike.norm_ofNat]
    calc 2⁻¹ * ‖x + ε • y‖ ≤ 2⁻¹ * (‖x‖ + ‖ε‖ * ‖y‖) := by grw [norm_add_le, norm_smul]
      _ = 1 := by rw [hx, hy, hε]; norm_num
  refine B.opNorm_le_of_unit_norm hC0 fun x hx ↦ (B x).opNorm_le_of_unit_norm hC0 fun y hy ↦ ?_
  have hpol : B x y = B ((2⁻¹ : 𝕜) • (x + (1 : 𝕜) • y)) ((2⁻¹ : 𝕜) • (x + (1 : 𝕜) • y)) -
      B ((2⁻¹ : 𝕜) • (x + (-1 : 𝕜) • y)) ((2⁻¹ : 𝕜) • (x + (-1 : 𝕜) • y)) := by
    simp only [map_smul, map_add, add_apply, FunLike.coe_smul, Pi.smul_apply, hB y x]
    module
  rw [hpol, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hC _ (hz x y hx hy 1 (by simp)))
    (hC _ (hz x y hx hy (-1) (by simp))))

end ContinuousLinearMap
