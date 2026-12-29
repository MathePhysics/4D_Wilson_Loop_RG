module

public import Mathlib.Analysis.Complex.Schwarz
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# The linear part and the remainder of the first order of a bounded holomorphic map

Let `f : E → F` be complex differentiable on the ball `B(c, R)` of a complex normed space, with
`‖f z - f c‖ ≤ S` there, and let `Λ = Df(c)`.  Then

* `‖Λ v‖ ≤ S ‖v‖ / R` for every `v`,
* `‖f z - f c - Λ (z - c)‖ ≤ 2 S (‖z - c‖ / R)²` for `z ∈ B(c, R)`.

The first bound is Mathlib's `Complex.norm_fderiv_le_div_of_mapsTo_ball`, and for `‖f‖ ≤ S` it is
Cauchy's estimate `norm_fderiv_le_of_forall_mem_ball_norm_le`.  For the second, the
remainder is at most `S + S` on the ball and it is `o(‖z - c‖)` at `c`, so that the lemma of Schwarz
of higher order, `Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO`, applies.

The proof of [WL] `lem:tensor-parity` takes the two bounds from Cauchy's estimates for
`t ↦ f (t X)`, the first for every `X` by linearity, the second by the sum
`∑_{n ≥ 2} (‖X‖ / R)^n`, hence for `‖X‖ ≤ R / 2` only; by the lemma of Schwarz it holds with the
same constant on the whole ball.

## Main statements

* `Complex.norm_sub_sub_fderiv_le_of_mapsTo_ball`: the remainder about any centre.
* `CoreLean.norm_fderiv_apply_le_of_bound`: the linear part for `‖f‖ ≤ S`, at every `X`, as in
  [WL].
* `CoreLean.norm_sub_fderiv_le_of_bound`: the remainder for `f 0 = 0`, `‖f‖ ≤ S`, as in [WL].

## Implementation notes

`AnalyticOnNhd.norm_sub_taylor_le_of_half_radius` (`TaylorRemainder.lean`) bounds the remainder of
every order, for a map analytic on the ball and on the ball of half the radius; here `f` is only
complex differentiable, and the bound holds up to the radius `R`.
`Complex.norm_sub_smul_deriv_zero_le` (`SchwarzLinear.lean`) is the bound `(2C/R) |z|²` of the
remainder in one variable, for a function of linear growth `‖f z‖ ≤ C |z|`.  Upstream's
`CoreLean.SchwarzCauchy.schwarz_two` is the case `Df(c) = 0`.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:tensor-parity` (proof).
-/

public section

open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {R S : ℝ}

/-- **The remainder of the first order of a bounded holomorphic map**: if `f` is complex
differentiable on `B(c, R)` with values in the closed ball `B̄(f c, S)`, then
`‖f z - f c - Df(c)(z - c)‖ ≤ 2 S (‖z - c‖ / R)²` for every `z ∈ B(c, R)`. -/
theorem Complex.norm_sub_sub_fderiv_le_of_mapsTo_ball {c z : E}
    (hd : DifferentiableOn ℂ f (ball c R)) (h_maps : MapsTo f (ball c R) (closedBall (f c) S))
    (hz : z ∈ ball c R) :
    ‖f z - f c - fderiv ℂ f c (z - c)‖ ≤ 2 * S * (‖z - c‖ / R) ^ 2 := by
  have hR : 0 < R := pos_of_mem_ball hz
  have hS : 0 ≤ S := nonempty_closedBall.1 ⟨_, h_maps hz⟩
  set g : E → F := fun w ↦ f w - f c - fderiv ℂ f c (w - c) with hg
  have hgc : g c = 0 := by simp [hg]
  have hgd : DifferentiableOn ℂ g (ball c R) := by fun_prop
  have hg_maps : MapsTo g (ball c R) (closedBall (g c) (2 * S)) := fun w hw ↦ by
    have hΛ : ‖fderiv ℂ f c (w - c)‖ ≤ S := by
      refine ((fderiv ℂ f c).le_of_opNorm_le_of_le
        (norm_fderiv_le_div_of_mapsTo_ball hd h_maps hR) (mem_ball_iff_norm.1 hw).le).trans_eq ?_
      exact div_mul_cancel₀ S hR.ne'
    rw [hgc, mem_closedBall_zero_iff, two_mul]
    exact norm_sub_le_of_le (mem_closedBall_iff_norm.1 (h_maps hw)) hΛ
  have hgo : (g · - g c) =o[nhds c] fun w ↦ ‖w - c‖ ^ 1 := by
    simpa [hg] using (hd.differentiableAt (ball_mem_nhds c hR)).hasFDerivAt.isLittleO.norm_right
  have key := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hgd hg_maps hgo hz
  rwa [hgc, dist_zero_right, dist_eq_norm] at key

/-- **The linear part of a bounded holomorphic map** ([WL], the proof of `lem:tensor-parity`): if
`f` is complex differentiable on `B(0, R)`, `R > 0`, with `‖f‖ ≤ S` there, then
`‖Df(0) X‖ ≤ S ‖X‖ / R` for every `X`, by Cauchy's estimate and linearity. -/
theorem CoreLean.norm_fderiv_apply_le_of_bound (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hS : ∀ X ∈ ball (0 : E) R, ‖f X‖ ≤ S) (X : E) : ‖fderiv ℂ f 0 X‖ ≤ S * (‖X‖ / R) := by
  rw [mul_div_left_comm, mul_comm]
  exact (fderiv ℂ f 0).le_of_opNorm_le (norm_fderiv_le_of_forall_mem_ball_norm_le hR hf hS) X

/-- **The remainder of a bounded holomorphic map which vanishes at `0`** ([WL], the proof of
`lem:tensor-parity`): if `f` is complex differentiable on `B(0, R)` with `f 0 = 0` and `‖f‖ ≤ S`
there, then `‖f X - Df(0) X‖ ≤ 2 S (‖X‖ / R)²` for `‖X‖ < R`; the source states the bound for
`‖X‖ ≤ R / 2`. -/
theorem CoreLean.norm_sub_fderiv_le_of_bound (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : f 0 = 0)
    (hS : ∀ X ∈ ball (0 : E) R, ‖f X‖ ≤ S) {X : E} (hX : ‖X‖ < R) :
    ‖f X - fderiv ℂ f 0 X‖ ≤ 2 * S * (‖X‖ / R) ^ 2 := by
  have h_maps : MapsTo f (ball 0 R) (closedBall (f 0) S) := by simpa [h0, MapsTo] using hS
  simpa [h0] using
    Complex.norm_sub_sub_fderiv_le_of_mapsTo_ball hf h_maps (mem_ball_zero_iff.2 hX)
