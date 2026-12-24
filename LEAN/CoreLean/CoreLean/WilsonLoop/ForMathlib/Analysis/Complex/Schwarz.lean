module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section

/-!
# The lemma of Schwarz up to the boundary of the ball

Mathlib's lemma of Schwarz `Complex.dist_le_div_mul_dist_of_mapsTo_ball` bounds
`dist (f z) (f c)` by `R₂ / R₁ * dist z c` for `f` holomorphic on the ball `B(c, R₁)` with values
in the closed ball `B̄(f c, R₂)`, at the points `z` of the open ball.  At a point `z` of the sphere
`dist z c = R₁` the bound is `R₂`, so it holds as soon as `f z ∈ B̄(f c, R₂)`, whatever `f` does
there; `Complex.dist_le_div_mul_dist_of_mapsTo_ball_of_mem_closedBall` states the lemma on the
closed ball.

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:mean-integral`(iv)) applies
the lemma of Schwarz at the point `s = 1` of the disc `|s| < ρ`, `ρ ≥ 1`; for `ρ = 1` the point is
on the boundary, where this form applies.

## Main statements

* `Complex.dist_le_div_mul_dist_of_mapsTo_ball_of_mem_closedBall`: the lemma of Schwarz on the
  closed ball.
* `Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall`: the same with norms;
  on the open ball it is upstream's `CoreLean.SchwarzCauchy.schwarz_one`.
* `Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le`: the bounded form, `‖f‖ ≤ M` on the
  ball and at `z` give `‖f z - f c‖ ≤ 2M/R · ‖z - c‖`.
* `Complex.norm_le_mul_prod_div_of_eq_zero`: the lemma of Schwarz on a closed polydisc of `ℂ^ι`,
  `‖g x‖ ≤ M ∏_{i ∈ K} ‖x i‖ / T i` for `g` bounded by `M` which vanishes where some coordinate
  of `K` does (`[WL]`, the proof of `lem:tensor-size`, first step).

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`.
-/

open Metric Set

namespace Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {R₁ R₂ : ℝ} {f : E → F} {c z : E}

/-- **The lemma of Schwarz on the closed ball**: let `f : E → F` be complex differentiable on the
open ball `B(c, R₁)` with values in the closed ball `B̄(f c, R₂)`.  Then
`dist (f z) (f c) ≤ R₂ / R₁ * dist z c` for every `z` of the closed ball `B̄(c, R₁)` with
`f z ∈ B̄(f c, R₂)`; on the open ball this is `Complex.dist_le_div_mul_dist_of_mapsTo_ball`, on
the sphere it is `dist (f z) (f c) ≤ R₂`. -/
theorem dist_le_div_mul_dist_of_mapsTo_ball_of_mem_closedBall
    (hd : DifferentiableOn ℂ f (ball c R₁)) (h_maps : MapsTo f (ball c R₁) (closedBall (f c) R₂))
    (hz : z ∈ closedBall c R₁) (hfz : f z ∈ closedBall (f c) R₂) :
    dist (f z) (f c) ≤ R₂ / R₁ * dist z c := by
  by_cases hz' : z ∈ ball c R₁
  · exact dist_le_div_mul_dist_of_mapsTo_ball hd h_maps hz'
  have hzc : dist z c = R₁ := le_antisymm (mem_closedBall.1 hz) (not_lt.1 hz')
  rcases eq_or_ne R₁ 0 with hR | hR
  · rw [hR, dist_eq_zero] at hzc
    simp [hzc]
  rw [hzc, div_mul_cancel₀ _ hR]
  exact mem_closedBall.1 hfz

/-- **The lemma of Schwarz on the closed ball**, with norms: for `f` complex differentiable on
`B(c, R₁)` with `‖f w - f c‖ ≤ R₂` there, and `z ∈ B̄(c, R₁)` with `‖f z - f c‖ ≤ R₂`,
`‖f z - f c‖ ≤ R₂ / R₁ * ‖z - c‖`. -/
theorem norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall
    (hd : DifferentiableOn ℂ f (ball c R₁)) (hB : ∀ w ∈ ball c R₁, ‖f w - f c‖ ≤ R₂)
    (hz : z ∈ closedBall c R₁) (hfz : ‖f z - f c‖ ≤ R₂) :
    ‖f z - f c‖ ≤ R₂ / R₁ * ‖z - c‖ := by
  simpa only [dist_eq_norm] using dist_le_div_mul_dist_of_mapsTo_ball_of_mem_closedBall hd
    (fun w hw ↦ mem_closedBall_iff_norm.2 (hB w hw)) hz (mem_closedBall_iff_norm.2 hfz)

/-- **The lemma of Schwarz on the closed ball, bounded form**: for `f` complex differentiable on
`B(c, R)`, `R > 0`, with `‖f‖ ≤ M` on `B(c, R)` and at a point `z ∈ B̄(c, R)`,
`‖f z - f c‖ ≤ 2M/R · ‖z - c‖`. -/
theorem norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le {M : ℝ}
    (hd : DifferentiableOn ℂ f (ball c R₁)) (hc : 0 < R₁) (hM : ∀ w ∈ ball c R₁, ‖f w‖ ≤ M)
    (hz : z ∈ closedBall c R₁) (hfz : ‖f z‖ ≤ M) :
    ‖f z - f c‖ ≤ 2 * M / R₁ * ‖z - c‖ := by
  have h0 := hM c (mem_ball_self hc)
  exact norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall hd
    (fun w hw ↦ (norm_sub_le _ _).trans (by linarith [hM w hw])) hz
    ((norm_sub_le _ _).trans (by linarith))

section Polydisc

open Function

variable {ι : Type*} [Finite ι] {g : (ι → ℂ) → F} {T : ι → ℝ} {M : ℝ}
  {x : ι → ℂ}

/-- **The lemma of Schwarz on a polydisc**: let `g` be complex differentiable on the closed
polydisc `P = ∏ᵢ B̄(0, T i)` of `ℂ^ι`, bounded by `M` there, and let it vanish at the points of
`P` at which some coordinate `x i`, `i ∈ K`, vanishes.  Then `‖g x‖ ≤ M ∏_{i ∈ K} ‖x i‖ / T i` on
`P`: the lemma of Schwarz of one variable, applied in each coordinate of `K` in turn. -/
theorem norm_le_mul_prod_div_of_eq_zero (K : Finset ι) (hT : ∀ i ∈ K, 0 < T i)
    (hd : DifferentiableOn ℂ g (univ.pi fun i ↦ closedBall 0 (T i)))
    (hM : ∀ x ∈ univ.pi (fun i ↦ closedBall (0 : ℂ) (T i)), ‖g x‖ ≤ M)
    (h0 : ∀ x ∈ univ.pi (fun i ↦ closedBall (0 : ℂ) (T i)), ∀ i ∈ K, x i = 0 → g x = 0)
    (hx : x ∈ univ.pi fun i ↦ closedBall (0 : ℂ) (T i)) :
    ‖g x‖ ≤ M * ∏ i ∈ K, ‖x i‖ / T i := by
  classical
  have := Fintype.ofFinite ι
  induction K using Finset.induction_on generalizing x with
  | empty => simpa using hM x hx
  | insert j K hjK ih =>
    have hTj : 0 < T j := hT j (Finset.mem_insert_self _ _)
    have hupd : ∀ z ∈ closedBall (0 : ℂ) (T j),
        update x j z ∈ univ.pi fun i ↦ closedBall (0 : ℂ) (T i) := fun z hz i _ ↦ by
      rcases eq_or_ne i j with rfl | hi
      · simpa using hz
      · simpa [hi] using hx i (mem_univ i)
    -- the bound in the other coordinates of `K`, uniformly in the coordinate `j`
    have hB : ∀ z ∈ closedBall (0 : ℂ) (T j),
        ‖g (update x j z)‖ ≤ M * ∏ i ∈ K, ‖x i‖ / T i := fun z hz ↦ by
      refine (ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
        (fun y hy i hi ↦ h0 y hy i (Finset.mem_insert_of_mem hi)) (hupd z hz)).trans_eq ?_
      refine congrArg (M * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      rw [update_of_ne (ne_of_mem_of_not_mem hi hjK)]
    have hg0 : g (update x j 0) = 0 :=
      h0 _ (hupd 0 (mem_closedBall_self hTj.le)) j (Finset.mem_insert_self _ _) (by simp)
    have hdj : DifferentiableOn ℂ (fun z ↦ g (update x j z)) (ball 0 (T j)) :=
      hd.comp (fun z _ ↦ (hasDerivAt_update x j z).differentiableAt.differentiableWithinAt)
        fun z hz ↦ hupd z (ball_subset_closedBall hz)
    have hxj : x j ∈ closedBall (0 : ℂ) (T j) := hx j (mem_univ j)
    have key := norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall hdj
      (fun w hw ↦ by rw [hg0, sub_zero]; exact hB w (ball_subset_closedBall hw)) hxj
      (by rw [hg0, sub_zero]; exact hB _ hxj)
    rw [update_eq_self, hg0, sub_zero, sub_zero] at key
    rw [Finset.prod_insert hjK]
    calc ‖g x‖ ≤ M * (∏ i ∈ K, ‖x i‖ / T i) / T j * ‖x j‖ := key
      _ = M * (‖x j‖ / T j * ∏ i ∈ K, ‖x i‖ / T i) := by ring

end Polydisc

end Complex
