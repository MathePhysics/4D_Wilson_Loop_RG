module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Differentiability in each variable of a map on a product

A map `f : E × F → G` differentiable on a set `s ⊆ E × F` is differentiable in each variable at a
fixed value of the other: `x ↦ f (x, y)` on the slice `{x | (x, y) ∈ s}`, and `y ↦ f (x, y)` on
`{y | (x, y) ∈ s}`; likewise at a point and within a set at a point.  On a product `s ×ˢ t` the
slices contain `s` and `t`.

## Main statements

* `DifferentiableWithinAt.curry_left`, `DifferentiableAt.curry_left`, `DifferentiableOn.curry_left`,
  and their `_right` forms: differentiability in each variable.
* `DifferentiableOn.curry_left_prod`, `DifferentiableOn.curry_right_prod`: the same on a product.

The shapes and names follow `AnalyticAt.curry_left`, `AnalyticWithinAt.curry_left` and
`AnalyticOn.curry_left` (with the aliases `along_fst`, `along_snd`); Mathlib has the product forms
`ContinuousOn.uncurry_left`, `ContinuousOn.uncurry_right` for continuity.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E × F → G} {s : Set (E × F)} {p : E × F}

/-- A map differentiable within `s` at `p` is differentiable in the first coordinate, within the
slice of `s` at `p.2`. -/
theorem DifferentiableWithinAt.curry_left (hf : DifferentiableWithinAt 𝕜 f s p) :
    DifferentiableWithinAt 𝕜 (fun x ↦ f (x, p.2)) {x | (x, p.2) ∈ s} p.1 :=
  hf.comp p.1 (differentiableWithinAt_id.prodMk (differentiableWithinAt_const _)) fun _ hx ↦ hx

/-- A map differentiable within `s` at `p` is differentiable in the second coordinate, within the
slice of `s` at `p.1`. -/
theorem DifferentiableWithinAt.curry_right (hf : DifferentiableWithinAt 𝕜 f s p) :
    DifferentiableWithinAt 𝕜 (fun y ↦ f (p.1, y)) {y | (p.1, y) ∈ s} p.2 :=
  hf.comp p.2 ((differentiableWithinAt_const _).prodMk differentiableWithinAt_id) fun _ hy ↦ hy

/-- A map differentiable at `p` is differentiable in the first coordinate. -/
theorem DifferentiableAt.curry_left (hf : DifferentiableAt 𝕜 f p) :
    DifferentiableAt 𝕜 (fun x ↦ f (x, p.2)) p.1 :=
  hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const _))

alias DifferentiableAt.along_fst := DifferentiableAt.curry_left

/-- A map differentiable at `p` is differentiable in the second coordinate. -/
theorem DifferentiableAt.curry_right (hf : DifferentiableAt 𝕜 f p) :
    DifferentiableAt 𝕜 (fun y ↦ f (p.1, y)) p.2 :=
  hf.comp p.2 ((differentiableAt_const _).prodMk differentiableAt_id)

alias DifferentiableAt.along_snd := DifferentiableAt.curry_right

/-- A map differentiable on `s` is differentiable in the first coordinate on each slice of `s`. -/
theorem DifferentiableOn.curry_left {y : F} (hf : DifferentiableOn 𝕜 f s) :
    DifferentiableOn 𝕜 (fun x ↦ f (x, y)) {x | (x, y) ∈ s} :=
  fun x hx ↦ (hf (x, y) hx).curry_left

/-- A map differentiable on `s` is differentiable in the second coordinate on each slice of `s`. -/
theorem DifferentiableOn.curry_right {x : E} (hf : DifferentiableOn 𝕜 f s) :
    DifferentiableOn 𝕜 (fun y ↦ f (x, y)) {y | (x, y) ∈ s} :=
  fun y hy ↦ (hf (x, y) hy).curry_right

/-- **A map differentiable on `s ×ˢ t` is differentiable in the first variable** on `s`, at every
`y ∈ t`. -/
theorem DifferentiableOn.curry_left_prod {s : Set E} {t : Set F}
    (hf : DifferentiableOn 𝕜 f (s ×ˢ t)) {y : F} (hy : y ∈ t) :
    DifferentiableOn 𝕜 (fun x ↦ f (x, y)) s :=
  hf.curry_left.mono fun _ hx ↦ ⟨hx, hy⟩

/-- **A map differentiable on `s ×ˢ t` is differentiable in the second variable** on `t`, at every
`x ∈ s`. -/
theorem DifferentiableOn.curry_right_prod {s : Set E} {t : Set F}
    (hf : DifferentiableOn 𝕜 f (s ×ˢ t)) {x : E} (hx : x ∈ s) :
    DifferentiableOn 𝕜 (fun y ↦ f (x, y)) t :=
  hf.curry_right.mono fun _ hy ↦ ⟨hx, hy⟩
