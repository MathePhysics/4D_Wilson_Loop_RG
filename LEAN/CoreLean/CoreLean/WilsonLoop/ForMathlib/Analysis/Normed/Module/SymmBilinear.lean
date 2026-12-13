import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# A symmetric continuous bilinear map is determined by its values on the diagonal

Two symmetric continuous bilinear maps `B, C : M →L M →L N` with `B(x, x) = C(x, x)` for every `x`
are equal, `2` being nonzero (`ContinuousLinearMap.ext_of_isSymm`): the polarisation identity
`B(x, y) = ½(B(x + y, x + y) - B(x, x) - B(y, y))`, which is Mathlib's
`QuadraticMap.associated_left_inverse` for the underlying bilinear maps.  It is the analogue, for
continuous bilinear maps with values in any normed space, of Mathlib's
`LinearMap.BilinForm.ext_of_isSymm` (bilinear forms with values in the field), and identifies a
second derivative with a symmetric bilinear expression from the second derivatives along the
lines.  A Mathlib candidate, for `Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean`.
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

end ContinuousLinearMap
