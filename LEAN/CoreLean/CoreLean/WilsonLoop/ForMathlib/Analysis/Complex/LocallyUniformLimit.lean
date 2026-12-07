import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphy of series of holomorphic maps of several variables

Mathlib's `Complex.differentiableOn_tsum_of_summable_norm` says that a series of holomorphic
functions of one complex variable, bounded on an open set by a summable sequence, is holomorphic
there.  This file proves the same for maps `E → F` between complex normed spaces, `F` complete,
with no finite-dimensionality: `Complex.differentiableOn_tsum_of_summable_norm'`, generalising
Mathlib's unprimed `Complex.differentiableOn_tsum_of_summable_norm` from `U : Set ℂ`.

The proof bounds the derivatives by the Schwarz lemma (`Complex.norm_fderiv_le_div_of_mapsTo_ball`,
a Cauchy estimate of order one): a holomorphic map bounded by `u` on a ball of radius `2r` has
derivatives bounded by `2u/r` on the ball of radius `r`, and a series whose derivatives are
bounded by a summable sequence may be differentiated term by term
(`hasFDerivAt_tsum_of_isPreconnected`).

The Core uses it for the holomorphy of the logarithm of a polymer sum in several complex
parameters (`thm:polymer-logarithm`, e.g. the pair `(A', J)` of the step).

A Mathlib candidate, for `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`.
-/

open Metric Set

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **Cauchy estimate of order one**: a holomorphic map with `‖f‖ ≤ M` on the ball `B(x, r)` has
`‖Df(x)‖ ≤ 2M / r`. -/
theorem norm_fderiv_le_of_forall_mem_ball_norm_le {f : E → F} {x : E} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x r)) (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / r := by
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball hf (fun y hy ↦ ?_) hr
  rw [mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le (f y) (f x), hM y hy, hM x (mem_ball_self hr)]

/-- **A series of holomorphic maps bounded by a summable sequence is holomorphic**: if each
`f i : E → F` is holomorphic on an open set `U` with `‖f i‖ ≤ u i` there and `Σ u i < ∞`, then
`x ↦ Σ' i, f i x` is holomorphic on `U`.  The version of
`Complex.differentiableOn_tsum_of_summable_norm` for maps of several complex variables. -/
theorem Complex.differentiableOn_tsum_of_summable_norm' [CompleteSpace F] {f : ι → E → F}
    {u : ι → ℝ} {U : Set E} (hu : Summable u) (hf : ∀ i, DifferentiableOn ℂ (f i) U) (hU : IsOpen U)
    (hfu : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) :
    DifferentiableOn ℂ (fun x ↦ ∑' i, f i x) U := by
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  set r := R / 2
  have hr : 0 < r := half_pos hR
  -- on `B(x, r)` the balls `B(y, r)` stay in `B(x, R) ⊆ U`
  have hsub : ∀ y ∈ ball x r, ball y r ⊆ U := fun y hy z hz ↦ hRU <| by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x, show r = R / 2 from rfl]
  have hd : ∀ i, ∀ y ∈ ball x r, HasFDerivAt (f i) (fderiv ℂ (f i) y) y := fun i y hy ↦
    ((hf i).differentiableAt (hU.mem_nhds (hsub y hy (mem_ball_self hr)))).hasFDerivAt
  have hb : ∀ i, ∀ y ∈ ball x r, ‖fderiv ℂ (f i) y‖ ≤ 2 * u i / r := fun i y hy ↦
    norm_fderiv_le_of_forall_mem_ball_norm_le hr ((hf i).mono (hsub y hy))
      fun z hz ↦ hfu i z (hsub y hy hz)
  have hs : Summable fun i ↦ 2 * u i / r := (hu.mul_left 2).div_const r
  have h0 : Summable fun i ↦ f i x := Summable.of_norm_bounded hu fun i ↦ hfu i x hx
  exact (hasFDerivAt_tsum_of_isPreconnected hs isOpen_ball (convex_ball x r).isPreconnected hd hb
    (mem_ball_self hr) h0 (mem_ball_self hr)).differentiableAt.differentiableWithinAt
