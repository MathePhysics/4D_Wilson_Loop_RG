module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.TaylorSeries
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.TaylorIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# Taylor remainders on an open complex ball

For a map `f` analytic on the ball `B(x, r)` of a complex normed space and bounded there by `M`,
the bilinear form `𝒬_f(x, h) = 2 ∫₀¹ (1 - t) (D² f(x + t h) - D² f(x)) dt` of the remainder of
order three, `f (x + h) - T₂ f = ½ 𝒬_f(x, h)(h, h)` (`quadraticRemainderForm`), satisfies
`‖𝒬_f(x, h)‖ ≤ (512 / 9) M ‖h‖ / r³` for `‖h‖ ≤ r / 2`.

The proof is that of BALABAN_CORE.tex, lem:remainder-local(iii): Cauchy's estimates bound `D² f`
by `64 M / r²` on `B(x, 3r/4)` (`AnalyticOnNhd.norm_fderiv_fderiv_le_of_ball`, on the balls of the
radius `r/4`), and the lemma of Schwarz for `D² f - D² f(x)` on `B(x, 3r/4)` gives
`‖D² f(x + t h) - D² f(x)‖ ≤ (512 / 3) M t ‖h‖ / r³`.

For a space of functions `ι → V` with the supremum norm, the balls are the polydiscs of the Core,
and `‖h‖ = ‖A‖_∞`: with `f` holomorphic on the polydisc `g ‖A(b)‖ < r_*`, that is on
`B(0, r_* / g)`, the bound reads `‖𝒬_f(A)‖ ≤ (512 / 9) F g³ ‖A‖_∞ r_*⁻³` for
`g ‖A‖_∞ ≤ r_* / 2`, the Core's bound `4 C F g³ ‖A‖_∞ r_*⁻³`. Each entry `𝒬_f(b, b')`, the
restriction of `𝒬_f` to the values at `b` and `b'`, has at most this norm.

## Main statements

* `AnalyticOnNhd.norm_quadraticRemainderForm_le`: the bound of `𝒬_f(x, h)`.
* `AnalyticOnNhd.norm_sub_taylor_le_of_half_radius` bounds the tail from degree `k`
  by `2 M (‖v‖ / r)^k` on the closed half ball.
* `AnalyticOnNhd.norm_taylor_remainder_two_le_of_ball` gives the cubic error after
  subtracting the constant, linear and quadratic terms.

## Implementation notes

For the tail estimate, restrict to the line `z ↦ x + z • v`. Taylor's series
converges at one even when `‖v‖ = r / 2`. The diagonal Cauchy estimate bounds
each coefficient using the full radius of the open ball.

The map is assumed analytic on the ball, not only complex differentiable: Mathlib does not yet know
that a complex differentiable map of several variables is analytic (see
`CoreLean/WilsonLoop/ForMathlib/Analysis/Complex/CauchyEstimates.lean`).

## References

* BALABAN_CORE.tex, lem:remainder-local, proof of (iii).
-/

@[expose] public section

open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {x h : E} {r M : ℝ}

/-- **The bound of the remainder of order three of a holomorphic map**: for `f` analytic on
`ball x r` with `‖f‖ ≤ M` there, and `‖h‖ ≤ r / 2`, `‖𝒬_f(x, h)‖ ≤ (512 / 9) M ‖h‖ / r³`.
BALABAN_CORE.tex, lem:remainder-local(iii), the bound `‖𝒬_f(b, b')‖ ≤ 4 C F g³ ‖A‖_∞ r_*⁻³` on the
polydisc `g ‖A(b)‖ < r_*` (the ball `B(0, r_* / g)` of the supremum norm), with the constant
`4 C = 512 / 9`. -/
theorem AnalyticOnNhd.norm_quadraticRemainderForm_le (hf : AnalyticOnNhd ℂ f (ball x r))
    (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) (hh : ‖h‖ ≤ r / 2) :
    ‖quadraticRemainderForm ℂ f x h‖ ≤ 512 / 9 * M * ‖h‖ / r ^ 3 := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  have hr : 0 < r := by linarith [norm_pos_iff.2 hh0]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self hr))
  set φ := fderiv ℂ (fderiv ℂ f)
  -- Cauchy's estimates: `‖D² f‖ ≤ 64 M / r²` on `B(x, 3r/4)`
  have hD2 : ∀ y ∈ ball x (3 * r / 4), ‖φ y‖ ≤ 64 * M / r ^ 2 := by
    intro y hy
    have hsub : ball y (2 * (r / 8)) ⊆ ball x r :=
      ball_subset_ball' (by rw [mem_ball] at hy; linarith)
    refine ((hf.mono hsub).norm_fderiv_fderiv_le_of_ball (by positivity)
      fun z hz ↦ hM z (hsub hz)).trans_eq ?_
    field_simp
    ring
  -- the lemma of Schwarz for `D² f - D² f(x)` on `B(x, 3r/4)`
  have hmaps : MapsTo φ (ball x (3 * r / 4)) (closedBall (φ x) (128 * M / r ^ 2)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    calc ‖φ y - φ x‖ ≤ ‖φ y‖ + ‖φ x‖ := norm_sub_le _ _
      _ ≤ 64 * M / r ^ 2 + 64 * M / r ^ 2 :=
          add_le_add (hD2 y hy) (hD2 x (mem_ball_self (by positivity)))
      _ = 128 * M / r ^ 2 := by ring
  have hdiff : DifferentiableOn ℂ φ (ball x (3 * r / 4)) :=
    (hf.fderiv.fderiv.differentiableOn).mono (ball_subset_ball (by linarith))
  refine (_root_.norm_quadraticRemainderForm_le (C := 512 / 3 * M * ‖h‖ / r ^ 3)
    fun t ht ↦ ?_).trans_eq (by ring)
  have hnorm : ‖(t : ℂ) • h‖ = t * ‖h‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have hmem : x + (t : ℂ) • h ∈ ball x (3 * r / 4) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    nlinarith [ht.2, norm_nonneg h]
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps hmem
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, hnorm] at hS
  refine hS.trans_eq ?_
  field_simp
  ring

namespace AnalyticOnNhd

variable {v : E}

/-- On the closed half ball the Taylor tail from degree `k` is bounded by twice
the Cauchy bound for its first term. This generalises
`CoreLean.RetainedNear.taylor_remainder` to any centre, with analyticity and
boundedness on the same open ball. For one-variable estimates after the linear
term see `CoreLean.norm_taylor_two_le` and `CoreLean.Linearising.norm_taylor_two_le_ball`. -/
theorem norm_sub_taylor_le_of_half_radius (hf : AnalyticOnNhd ℂ f (ball x r))
    (hr : 0 < r) (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) (hv : ‖v‖ ≤ r / 2) (k : ℕ) :
    ‖f (x + v) - ∑ j ∈ Finset.range k,
      (j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j f x (fun _ ↦ v)‖ ≤
      2 * M * (‖v‖ / r) ^ k := by
  have hM₀ := (norm_nonneg _).trans (hM x (mem_ball_self hr))
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ f (x + z • v)) (ball 0 2) := by
    intro z hz
    have hz' : ‖z‖ < 2 := by simpa using hz
    have hmem : x + z • v ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hz' (by positivity : 0 < r / 2)).trans_eq (by ring))
    exact ((hf _ hmem).differentiableAt.comp z
      ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
  have ht := Complex.hasSum_taylorSeries_on_ball hd (z := 1) (by simp)
  have hline (j : ℕ) := (hf x (mem_ball_self hr)).contDiffAt.iteratedDeriv_comp_line
    (n := ⊤) v (k := j) le_top
  simp only [sub_zero, one_pow, one_smul, hline] at ht
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (M * (‖v‖ / r) ^ k)
  have hq : ‖v‖ / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  refine (((hasSum_nat_add_iff' k).mpr ht).norm_le_of_bounded hgeo ?_).trans_eq (by ring)
  intro n
  have hfac : (0 : ℝ) < (n + k).factorial := by positivity
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ ((n + k).factorial : ℝ)⁻¹ *
        ((n + k).factorial * M * ‖v‖ ^ (n + k) / r ^ (n + k)) :=
      mul_le_mul_of_nonneg_left (hf.norm_iteratedFDeriv_apply_le_of_ball hr hM _ v)
        (by positivity)
    _ = M * (‖v‖ / r) ^ k * (‖v‖ / r) ^ n := by
      rw [mul_assoc M, ← pow_add, add_comm k, div_pow]
      field_simp
    _ ≤ M * (‖v‖ / r) ^ k * (1 / 2) ^ n := by gcongr

/-- The cubic Taylor remainder of a bounded analytic map, from the tail at `k = 3`.
Compare `norm_quadraticRemainderForm_le` for the norm of the bilinear remainder
and `norm_taylor_remainder_two_le` for a bound in terms of the third derivative. -/
theorem norm_taylor_remainder_two_le_of_ball (hf : AnalyticOnNhd ℂ f (ball x r))
    (hr : 0 < r) (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) (hv : ‖v‖ ≤ r / 2) :
    ‖f (x + v) - f x - fderiv ℂ f x v - (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) x v v‖ ≤
      2 * M * (‖v‖ / r) ^ 3 := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, ← sub_sub] using
    hf.norm_sub_taylor_le_of_half_radius hr hM hv 3

end AnalyticOnNhd
