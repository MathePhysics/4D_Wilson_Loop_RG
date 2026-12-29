module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# Reading two holomorphic functions at two points

A holomorphic function `f` bounded by `K` on a set `D` is Lipschitz with the constant `K / r` on
every convex set `s` whose points have their balls of radius `r` in `D`: Cauchy's estimate bounds
the derivative on `s` by `K / r`.  For a segment `s`, this compares the values of two functions at
two points, the tool "reading" of the comparison of two runs in the Supplement
(`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:quantitative-tools`(i)).

## Main statements

* `Convex.norm_image_sub_le_of_forall_ball_subset`: `‖f y - f x‖ ≤ K / r * ‖y - x‖` on `s`.
* `Complex.norm_sub_le_norm_sub_add_of_forall_ball_subset`: `lem:quantitative-tools`(i).

## Implementation notes

The domain is a complex normed space of any dimension, the values lie in any complex normed space,
and the domain `D` need not be open.  The function read at the second point is arbitrary; in the
source it is holomorphic, which is not used.  For a ball `s`, the first statement is
`lipschitzOnWith_of_forall_mem_ball_norm_le` of `CauchyEstimates.lean`.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Liouville.lean`, after the Cauchy estimate
`norm_fderiv_le_of_forall_mem_ball_norm_le`.
-/

public section

open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {D s : Set E} {K r : ℝ} {x y : E}

/-- **A bounded holomorphic map is Lipschitz on convex sets well inside its domain**: if `f` is
complex differentiable on `D` with `‖f‖ ≤ K` there, and the balls of radius `r > 0` about the points
of the convex set `s` lie in `D`, then `‖f y - f x‖ ≤ K / r * ‖y - x‖` for `x, y ∈ s`. -/
theorem Convex.norm_image_sub_le_of_forall_ball_subset (hs : Convex ℝ s) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f D) (hK : ∀ z ∈ D, ‖f z‖ ≤ K) (hD : ∀ z ∈ s, ball z r ⊆ D)
    (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ K / r * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hf.mono (hD z hz)).differentiableAt (ball_mem_nhds z hr))
    (fun z hz ↦ norm_fderiv_le_of_forall_mem_ball_norm_le hr (hf.mono (hD z hz))
      fun w hw ↦ hK w (hD z hz hw)) hx hy

/-- **Reading** (Supplement, `lem:quantitative-tools`(i)): if `f` is holomorphic on `D` with
`‖f‖ ≤ K` there, and the balls of radius `r` about the points of the segment `[x, y]` lie in `D`,
then `‖g y - f x‖ ≤ ‖g y - f y‖ + K / r * ‖y - x‖` for every function `g`. -/
theorem Complex.norm_sub_le_norm_sub_add_of_forall_ball_subset (g : E → F) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f D) (hK : ∀ z ∈ D, ‖f z‖ ≤ K)
    (hD : ∀ z ∈ segment ℝ x y, ball z r ⊆ D) :
    ‖g y - f x‖ ≤ ‖g y - f y‖ + K / r * ‖y - x‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans <| add_le_add_right
    ((convex_segment x y).norm_image_sub_le_of_forall_ball_subset hr hf hK hD
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)) _
