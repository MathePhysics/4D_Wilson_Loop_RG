/-
Estimates for holomorphic maps on balls and products of balls of normed spaces over `ℂ`: `lem:holomorphic-estimates`
of BALABAN_CORE.tex, with the Lipschitz bounds from Cauchy's estimate used in `lem:average-kernels` and
`prop:relative-average-order`(v).

They rest only on the lemma of Schwarz and Cauchy's estimate of `CoreLean.SchwarzCauchy`, and are split off from
`RelativeAverageKernelsHolo` and `RelativeAverageKernelsHoloEst` so that they can be imported without the
constructions of the relative averages.

* `lip_half_ball`: a map holomorphic on `B(0, R)` and bounded by `K` there is `2K/R`-Lipschitz on `B̄(0, R/2)`.
* `holomorphic_estimates`: `lem:holomorphic-estimates` (i)–(iii), for `f` holomorphic on `B(0, r₁) × B(0, r₂)`.
* `remainder_lip`: the Lipschitz continuity in `x` of the remainders `f(x, y) - D_x f(x, ·)(0) y`.
-/
module

public import CoreLean.SchwarzCauchy

@[expose] public section

open Metric Topology

noncomputable section

namespace CoreLean
namespace RelativeAverage

/-- **Cauchy's estimate as a Lipschitz bound**: a map holomorphic on the ball of radius `R` and bounded by `K` there is
Lipschitz continuous with the constant `2K/R` on the ball of radius `R/2` (the step from the holomorphy and the bounds of
the backgrounds `A'_l` in `A'` to the hypothesis `‖A'^1_l - A'^2_l‖ ≤ kL^{-(n-l)}` of `order_v_lip`). -/
theorem lip_half_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : E → F} {R K : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hK : ∀ y ∈ ball (0 : E) R, ‖f y‖ ≤ K) {x y : E} (hx : ‖x‖ ≤ R / 2) (hy : ‖y‖ ≤ R / 2) :
    ‖f x - f y‖ ≤ 2 * K / R * ‖x - y‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_ball_self hR))
  have hsub : closedBall (0 : E) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hder : ∀ z ∈ closedBall (0 : E) (R / 2), ‖fderiv ℂ f z‖ ≤ 2 * K / R := fun z hz => by
    have hzb := hsub hz
    rw [mem_closedBall, dist_zero_right] at hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have := SchwarzCauchy.cauchy_fderiv hf hK hzb v
    rw [sub_zero] at this
    calc _ ≤ K * ‖v‖ / (R - ‖z‖) := this
      _ ≤ 2 * K / R * ‖v‖ := by
          rw [div_le_iff₀ (by linarith)]
          have e : 2 * K / R * ‖v‖ * (R - ‖z‖) = K * ‖v‖ * (2 * (R - ‖z‖) / R) := by field_simp
          rw [e]
          have : 1 ≤ 2 * (R - ‖z‖) / R := by rw [le_div_iff₀ hR]; linarith
          nlinarith [mul_nonneg hK0 (norm_nonneg v)]
  exact (convex_closedBall (0 : E) (R / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hder
    (by rw [mem_closedBall, dist_zero_right]; exact hy) (by rw [mem_closedBall, dist_zero_right]; exact hx)

/-- **`lem:holomorphic-estimates`**: for `f` holomorphic on `{‖x‖ < r₁} × {‖y‖ < r₂}` with `‖f‖ ≤ M`:
(i) if `f(x, 0) = 0` and `f(0, y) = 0`, then `‖f(x, y)‖ ≤ M‖x‖‖y‖/(r₁r₂)` (the core's `4M‖x‖‖y‖/(r₁r₂)` for
`‖x‖ ≤ r₁/2`, `‖y‖ ≤ r₂/2`); (ii) if `f(0, ·)` vanishes at `0` with its derivative, then `‖f(0, y)‖ ≤ M‖y‖²/r₂²`;
(iii) `‖f(x, y) - f(x, y')‖ ≤ 2M‖y - y'‖/r₂` for `‖y‖, ‖y'‖ ≤ r₂/2` (the core's `8M`). -/
theorem holomorphic_estimates {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : X × Y → Z} {r₁ r₂ M : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hf : DifferentiableOn ℂ f (ball (0 : X) r₁ ×ˢ ball (0 : Y) r₂))
    (hM : ∀ x ∈ ball (0 : X) r₁, ∀ y ∈ ball (0 : Y) r₂, ‖f (x, y)‖ ≤ M) :
    ((∀ x, f (x, 0) = 0) → (∀ y, f (0, y) = 0) → ∀ x ∈ ball (0 : X) r₁, ∀ y ∈ ball (0 : Y) r₂,
        ‖f (x, y)‖ ≤ M * ‖x‖ * ‖y‖ / (r₁ * r₂)) ∧
      (HasFDerivAt (fun y => f (0, y)) (0 : Y →L[ℂ] Z) 0 → f (0, 0) = 0 → ∀ y ∈ ball (0 : Y) r₂,
        ‖f (0, y)‖ ≤ M * ‖y‖ ^ 2 / r₂ ^ 2) ∧
      (∀ x ∈ ball (0 : X) r₁, ∀ y y' : Y, ‖y‖ ≤ r₂ / 2 → ‖y'‖ ≤ r₂ / 2 →
        ‖f (x, y) - f (x, y')‖ ≤ 2 * M / r₂ * ‖y - y'‖) := by
  -- the slices are holomorphic
  have hsy : ∀ x ∈ ball (0 : X) r₁, DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 r₂) := fun x hx y hy =>
    DifferentiableWithinAt.comp (s := ball (0 : Y) r₂) (t := ball (0 : X) r₁ ×ˢ ball (0 : Y) r₂) y
      (hf (x, y) (Set.mk_mem_prod hx hy))
      ((differentiableAt_const x).prodMk differentiableAt_id).differentiableWithinAt
      (fun y' hy' => Set.mk_mem_prod hx hy')
  have hsx : ∀ y ∈ ball (0 : Y) r₂, DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 r₁) := fun y hy x hx =>
    DifferentiableWithinAt.comp (s := ball (0 : X) r₁) (t := ball (0 : X) r₁ ×ˢ ball (0 : Y) r₂) x
      (hf (x, y) (Set.mk_mem_prod hx hy))
      (differentiableAt_id.prodMk (differentiableAt_const y)).differentiableWithinAt
      (fun x' hx' => Set.mk_mem_prod hx' hy)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hr₁) 0 (mem_ball_self hr₂))
  refine ⟨fun hx0 hy0 x hx y hy => ?_, fun hd h00 y hy => ?_, fun x hx y y' hy hy' => ?_⟩
  · -- Schwarz in `y`, then in `x`
    have h1 : ∀ x' ∈ ball (0 : X) r₁, ‖f (x', y)‖ ≤ M / r₂ * ‖y‖ := fun x' hx' => by
      have := SchwarzCauchy.schwarz_one (hsy x' hx') (K := M) (fun y' hy' => by
        rw [hx0 x', sub_zero]; exact hM x' hx' y' hy') hy
      simpa [hx0 x'] using this
    have h2 := SchwarzCauchy.schwarz_one (hsx y hy) (K := M / r₂ * ‖y‖) (fun x' hx' => by
      rw [hy0 y, sub_zero]; exact h1 x' hx') hx
    simp only [hy0 y, sub_zero] at h2
    calc ‖f (x, y)‖ ≤ M / r₂ * ‖y‖ / r₁ * ‖x‖ := h2
      _ = M * ‖x‖ * ‖y‖ / (r₁ * r₂) := by field_simp
  · -- Schwarz of the second order in `y`
    have := SchwarzCauchy.schwarz_two (hsy 0 (mem_ball_self hr₁)) (K := M) (fun y' hy' => by
      rw [h00, sub_zero]; exact hM 0 (mem_ball_self hr₁) y' hy') hd hy
    simp only [h00, sub_zero] at this
    calc ‖f (0, y)‖ ≤ M * (‖y‖ / r₂) ^ 2 := this
      _ = M * ‖y‖ ^ 2 / r₂ ^ 2 := by field_simp
  · -- Cauchy's estimate in `y`
    exact lip_half_ball hr₂ (hsy x hx) (fun y'' hy'' => hM x hx y'' hy'') hy hy'

/-- **The Lipschitz continuity of a remainder in the parameter** (the estimate behind the Lipschitz continuity of
`C_n` in `a_jA'`, `prop:relative-average-order`(v)): for `f` holomorphic on `{‖x‖ < r₁} × {‖y‖ < r₂}`, bounded by `M`,
with `f(x, 0) = 0`, and `D_x` the derivative of `f(x, ·)` at `0`, the remainders `R_x(y) = f(x, y) - D_xy` satisfy
`‖R_{x₁}(y) - R_{x₂}(y)‖ ≤ 4M‖x₁ - x₂‖‖y‖²/(r₁r₂²)` for `‖x₁‖, ‖x₂‖ ≤ r₁/2`. The difference `h = f(x₁, ·) - f(x₂, ·)` is
at most `K = 2M‖x₁ - x₂‖/r₁` by Cauchy's estimate in `x`, its derivative at `0` at most `K/r₂` by Cauchy's estimate in
`y`, and the lemma of Schwarz of the second order applies to `h - h'(0)`, at most `2K`. -/
theorem remainder_lip {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : X × Y → Z} {r₁ r₂ M : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hf : DifferentiableOn ℂ f (ball (0 : X) r₁ ×ˢ ball (0 : Y) r₂))
    (hM : ∀ x ∈ ball (0 : X) r₁, ∀ y ∈ ball (0 : Y) r₂, ‖f (x, y)‖ ≤ M) (h0 : ∀ x, f (x, 0) = 0)
    {x₁ x₂ : X} (hx₁ : ‖x₁‖ ≤ r₁ / 2) (hx₂ : ‖x₂‖ ≤ r₁ / 2) {y : Y} (hy : y ∈ ball (0 : Y) r₂) :
    ‖(f (x₁, y) - fderiv ℂ (fun y' => f (x₁, y')) 0 y) - (f (x₂, y) - fderiv ℂ (fun y' => f (x₂, y')) 0 y)‖ ≤
      4 * M * ‖x₁ - x₂‖ * ‖y‖ ^ 2 / (r₁ * r₂ ^ 2) := by
  have hsy : ∀ x ∈ ball (0 : X) r₁, DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 r₂) := fun x hx y hy =>
    (hf (x, y) ⟨hx, hy⟩).comp y ((differentiableAt_const x).prodMk differentiableAt_id).differentiableWithinAt
      (fun y' hy' => Set.mk_mem_prod hx hy')
  have hsx : ∀ y ∈ ball (0 : Y) r₂, DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 r₁) := fun y hy x hx =>
    (hf (x, y) ⟨hx, hy⟩).comp x (differentiableAt_id.prodMk (differentiableAt_const y)).differentiableWithinAt
      (fun x' hx' => Set.mk_mem_prod hx' hy)
  have hb₁ : x₁ ∈ ball (0 : X) r₁ := mem_ball_zero_iff.2 (by linarith)
  have hb₂ : x₂ ∈ ball (0 : X) r₁ := mem_ball_zero_iff.2 (by linarith)
  set K := 2 * M / r₁ * ‖x₁ - x₂‖ with hK
  -- the difference of the slices
  set hd : Y → Z := fun y => f (x₁, y) - f (x₂, y) with hhd
  have hdd : DifferentiableOn ℂ hd (ball 0 r₂) := (hsy x₁ hb₁).sub (hsy x₂ hb₂)
  have hdK : ∀ y ∈ ball (0 : Y) r₂, ‖hd y‖ ≤ K := fun y hy =>
    lip_half_ball hr₁ (hsx y hy) (fun x hx => hM x hx y hy) hx₁ hx₂
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hdK 0 (mem_ball_self hr₂))
  have hd0 : hd 0 = 0 := by simp [hhd, h0]
  have hn0 : ball (0 : Y) r₂ ∈ 𝓝 (0 : Y) := ball_mem_nhds 0 hr₂
  have hD₁ := ((hsy x₁ hb₁).differentiableAt hn0).hasFDerivAt
  have hD₂ := ((hsy x₂ hb₂).differentiableAt hn0).hasFDerivAt
  set L := fderiv ℂ (fun y' => f (x₁, y')) 0 - fderiv ℂ (fun y' => f (x₂, y')) 0 with hL
  have hdL : HasFDerivAt hd L 0 := hD₁.sub hD₂
  have hLeq : fderiv ℂ hd 0 = L := hdL.fderiv
  -- the derivative at `0` by Cauchy's estimate
  have hLv : ∀ v : Y, ‖L v‖ ≤ K * ‖v‖ / r₂ := fun v => by
    have := SchwarzCauchy.cauchy_fderiv hdd hdK (mem_ball_self hr₂) v
    rwa [hLeq, sub_self, norm_zero, sub_zero] at this
  -- the lemma of Schwarz of the second order for `h - L`
  set φ : Y → Z := fun y => hd y - L y with hφ
  have hφd : DifferentiableOn ℂ φ (ball 0 r₂) := hdd.sub L.differentiable.differentiableOn
  have hφ0 : φ 0 = 0 := by simp [hφ, hd0]
  have hφD : HasFDerivAt φ (0 : Y →L[ℂ] Z) 0 := by
    have := hdL.sub L.hasFDerivAt
    rwa [sub_self] at this
  have hφK : ∀ y ∈ ball (0 : Y) r₂, ‖φ y - φ 0‖ ≤ 2 * K := fun y hy => by
    rw [hφ0, sub_zero]
    have hyr : ‖y‖ < r₂ := mem_ball_zero_iff.1 hy
    have h1 := hdK y hy
    have h2 := hLv y
    have h3 : K * ‖y‖ / r₂ ≤ K := by
      rw [div_le_iff₀ hr₂]; exact mul_le_mul_of_nonneg_left hyr.le hK0
    calc ‖φ y‖ ≤ ‖hd y‖ + ‖L y‖ := norm_sub_le _ _
      _ ≤ 2 * K := by linarith
  have hs := SchwarzCauchy.schwarz_two hφd hφK hφD hy
  rw [hφ0, sub_zero, sub_zero] at hs
  have e : (f (x₁, y) - fderiv ℂ (fun y' => f (x₁, y')) 0 y) - (f (x₂, y) - fderiv ℂ (fun y' => f (x₂, y')) 0 y) =
      φ y := by
    simp only [hφ, hhd, hL, sub_apply]; abel
  rw [e]
  calc ‖φ y‖ ≤ 2 * K * (‖y‖ / r₂) ^ 2 := hs
    _ = 4 * M * ‖x₁ - x₂‖ * ‖y‖ ^ 2 / (r₁ * r₂ ^ 2) := by rw [hK]; field_simp; ring

end RelativeAverage
end CoreLean

end
