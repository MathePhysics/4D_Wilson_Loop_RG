module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The inner product with a function carried by one point

In the `L²` product `PiLp 2 β` of inner product spaces over a finite index type, the inner product
with the function `PiLp.single 2 i a`, carried by the point `i`, reads the coordinate at `i`:
`⟪x, single i a⟫ = ⟪x i, a⟫` and `⟪single i a, x⟫ = ⟪a, x i⟫`.  These are the forms for `PiLp` of
`lp.inner_single_right`, `lp.inner_single_left` and `EuclideanSpace.inner_single_right`; they read
the values of an operator at a point through its matrix elements.

## Main statements

* `PiLp.inner_single_left`, `PiLp.inner_single_right`.
-/

@[expose] public section

namespace PiLp

open scoped InnerProductSpace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {β : ι → Type*}
  [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace 𝕜 (β i)]

/-- **The inner product with a function carried by one point, on the left**:
`⟪single i a, x⟫ = ⟪a, x i⟫`. -/
theorem inner_single_left (i : ι) (a : β i) (x : PiLp 2 β) :
    ⟪PiLp.single 2 i a, x⟫_𝕜 = ⟪a, x i⟫_𝕜 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- **The inner product with a function carried by one point, on the right**:
`⟪x, single i a⟫ = ⟪x i, a⟫`. -/
theorem inner_single_right (i : ι) (a : β i) (x : PiLp 2 β) :
    ⟪x, PiLp.single 2 i a⟫_𝕜 = ⟪x i, a⟫_𝕜 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

end PiLp
