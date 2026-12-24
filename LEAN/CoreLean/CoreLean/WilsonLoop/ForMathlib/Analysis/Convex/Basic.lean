module

public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-!
# The parameters of a line which lie in a convex set

For a convex set `s` of a module `E` over a ring `𝕜` which is itself a module over the ordered
ring `R` (as `ℂ` over `ℝ`), the parameters `z ∈ 𝕜` of the points `x + z • y` of the line through
`x` with direction `y` which lie in `s` form a convex subset of `𝕜` over `R`: the line is an
`R`-affine map `𝕜 → E`.  For `𝕜 = ℂ`, `R = ℝ`, this makes such sets of complex parameters
preconnected, the hypothesis of the identity theorem.

## Main statements

* `Convex.setOf_add_smul_mem`: `{z | x + z • y ∈ s}` is convex.
-/

/-- **The parameters of a line in a convex set form a convex set**: for a convex subset `s` of
`E` over `R`, `{z : 𝕜 | x + z • y ∈ s}` is convex over `R`, the map `z ↦ x + z • y` being
`R`-affine. -/
theorem Convex.setOf_add_smul_mem {R 𝕜 E : Type*} [Semiring R] [PartialOrder R] [Semiring 𝕜]
    [Module R 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Module R E] [IsScalarTower R 𝕜 E] {s : Set E}
    (hs : Convex R s) (x y : E) : Convex R {z : 𝕜 | x + z • y ∈ s} :=
  (hs.translate_preimage_right x).is_linear_preimage (f := fun z : 𝕜 ↦ z • y)
    ⟨fun a b ↦ add_smul a b y, fun c z ↦ smul_assoc c z y⟩
