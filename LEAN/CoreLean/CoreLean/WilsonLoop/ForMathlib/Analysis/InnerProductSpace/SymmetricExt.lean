module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# A symmetric operator is determined by its quadratic form

Two symmetric operators `S`, `T` of an inner product space with `⟪S x, x⟫ = ⟪T x, x⟫` for every
`x` are equal (`LinearMap.IsSymmetric.ext_of_inner_map_self`): `S - T` is symmetric with a
vanishing quadratic form (`LinearMap.IsSymmetric.inner_map_self_eq_zero`).  Over `ℂ` symmetry is
not needed (`LinearMap.ext_inner_map`).  This identifies a
form with its operator: the Gram operator of a map, the compression of a form to a fibre of a
constraint, the form of a level.

## Main statements

* `LinearMap.IsSymmetric.ext_of_inner_map_self`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Symmetric.lean`, next to
`LinearMap.IsSymmetric.inner_map_self_eq_zero`.
-/

@[expose] public section

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Symmetric operators with the same quadratic form are equal.** -/
theorem ext_of_inner_map_self {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (h : ∀ x, inner 𝕜 (S x) x = inner 𝕜 (T x) x) : S = T := by
  rw [← sub_eq_zero, ← (hS.sub hT).inner_map_self_eq_zero]
  intro x
  rw [LinearMap.sub_apply, inner_sub_left, h, sub_self]

end LinearMap.IsSymmetric
