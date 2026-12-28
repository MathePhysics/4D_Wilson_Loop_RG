module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import Mathlib.Analysis.Complex.Schwarz

/-!
# A holomorphic function of two variables which vanishes for one value of the second

Let `f(x, y)` be holomorphic and bounded by `B` for `x` in a ball of the radius `R + r` and `y` in a
ball of the radius `s` about `b`, and let `f(x, b) = 0` for all `x`.  By the lemma of Schwarz in
`y`, `‖f(x, y)‖ ≤ (B / s) ‖y - b‖`, and by the estimate of Cauchy in `x` the function is Lipschitz
in `x` on the ball of the radius `R`, with the constant `(B / (r s)) ‖y - b‖`.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`.
-/

public section

open Metric Set

namespace Complex

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Lipschitz bound in the first variable.** If `f` is holomorphic, bounded by `B` and vanishes
for `y = b`, then `x ↦ f (x, y)` is Lipschitz on the smaller closed ball with constant
`B / (r * s) * ‖y - b‖`. -/
theorem norm_sub_le_mul_norm_sub_snd_mul_norm_sub_fst
    {f : E × E' → F} {a : E} {b : E'} {R r s B : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a (R + r) ×ˢ ball b s))
    (hB : ∀ w ∈ ball a (R + r) ×ˢ ball b s, ‖f w‖ ≤ B)
    (h0 : ∀ x ∈ ball a (R + r), f (x, b) = 0) {x x' : E} {y : E'} (hx : x ∈ closedBall a R)
    (hx' : x' ∈ closedBall a R) (hy : y ∈ ball b s) :
    ‖f (x', y) - f (x, y)‖ ≤ B / (r * s) * ‖y - b‖ * ‖x' - x‖ := by
  -- the lemma of Schwarz in `y`
  have hM : ∀ z ∈ ball a (R + r), ‖f (z, y)‖ ≤ B / s * ‖y - b‖ := fun z hz ↦ by
    have h := dist_le_div_mul_dist_of_mapsTo_ball (f := fun y ↦ f (z, y)) (R₂ := B)
      (hf.comp ((differentiable_const z).prodMk differentiable_id).differentiableOn
        fun y hy ↦ ⟨hz, hy⟩)
      (fun y hy ↦ by simpa [h0 z hz] using hB (z, y) ⟨hz, hy⟩) hy
    simpa [h0 z hz, dist_eq_norm] using h
  -- the estimate of Cauchy in `x`
  have hsub : ∀ z ∈ closedBall a R, ball z r ⊆ ball a (R + r) := fun z hz ↦
    ball_subset_ball' (by rw [mem_closedBall] at hz; linarith)
  have hd : DifferentiableOn ℂ (fun x ↦ f (x, y)) (ball a (R + r)) :=
    hf.comp (differentiable_id.prodMk (differentiable_const y)).differentiableOn
      fun x hx ↦ ⟨hx, hy⟩
  refine ((convex_closedBall a R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ hd.differentiableAt (isOpen_ball.mem_nhds (hsub z hz (mem_ball_self hr))))
    (fun z hz ↦ norm_fderiv_le_of_forall_mem_ball_norm_le hr (hd.mono (hsub z hz))
      fun w hw ↦ hM w (hsub z hz hw)) hx hx').trans_eq ?_
  ring

end Complex
