module

public import CoreLean.CauchyBanach
public import CoreLean.SchwarzCauchy

@[expose] public section

/-!
# The remainder of the average on the unit lattice — `eq:unit-remainder`

`lem:unit-average-bond`(ii) of BALABAN_CORE.tex (`a021c13be348`), `eq:unit-remainder`, in abstract
form.  Let `g` be holomorphic on the ball `‖B‖ < r₀` of a complex normed space, bounded there by
`2`, with `g(0) = 0` and `Dg(0) = 0` (in the core `g(B) = G(A, B) - D_BG(A, 0)B`).  Then:

* `‖Dg(B)‖ ≤ 4/r₀` for `‖B‖ ≤ r₀/2` (Cauchy's estimate on the ball of the radius `r₀/2` about
  `B`, `deriv_bound`);
* `‖Dg(B)Y‖ ≤ 16‖B‖‖Y‖/r₀²` for `‖B‖ ≤ r₀/4`, for an analytic `g` (the map `B ↦ Dg(B)Y` vanishes
  at `0` and is bounded by `4‖Y‖/r₀` on the ball of the radius `r₀/2`; `deriv_small`);
* `‖g(B) - g(B')‖ ≤ 16/r₀²·max{‖B‖, ‖B'‖}‖B - B'‖` for `‖B‖, ‖B'‖ ≤ r₀/4`
  (`remainder_lipschitz`), the second bound of `eq:unit-remainder`; the proof gives the factor `8`
  (`remainder_lipschitz_eight`);
* `‖g(B)‖ ≤ 4‖B‖²/r₀²` for `‖B‖ < r₀` (`remainder_square`), the first bound; the lemma of Schwarz
  of the second order gives the factor `2` (`remainder_square_two`).

## Implementation notes

The two bounds of `eq:unit-remainder` are proved for maps which are only complex differentiable
on the ball: on a finite-dimensional space, as in the core, this is the same as analytic, but
Mathlib does not have that theorem for several variables.  The core proves the second bound by
integrating the bound of `deriv_small` along the segment from `B'` to `B`.  Here the map
`s ↦ g(sB) - g(sB')` of one complex variable, which vanishes at `0` with its derivative and is
at most `2‖B - B'‖/max{‖B‖, ‖B'‖}` on the disc `|s| < r₀/(2 max{‖B‖, ‖B'‖})` by Cauchy's
estimate (`CauchyBanach.norm_sub_le_of_ball`), is bounded at `s = 1` by the lemma of Schwarz of
the second order (`SchwarzCauchy.schwarz_two`), which gives the factor `8` in the place of `16`.
-/

open Complex Metric Set

noncomputable section

namespace CoreLean
namespace UnitRemainder

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

variable {g : E → V} {r₀ : ℝ}

/-- `‖Dg(B)‖ ≤ 4/r₀` for `‖B‖ ≤ r₀/2`. -/
theorem deriv_bound (hr₀ : 0 < r₀) (hg : DifferentiableOn ℂ g (ball 0 r₀))
    (hb : ∀ x ∈ ball (0 : E) r₀, ‖g x‖ ≤ 2) {B : E} (hB : ‖B‖ ≤ r₀ / 2) :
    ‖fderiv ℂ g B‖ ≤ 4 / r₀ := by
  have := CauchyBanach.norm_fderiv_le hr₀ hg hb hB
  calc ‖fderiv ℂ g B‖ ≤ 2 * 2 / r₀ := this
    _ = 4 / r₀ := by ring

/-- `‖Dg(B)Y‖ ≤ 16‖B‖‖Y‖/r₀²` for `‖B‖ ≤ r₀/4`. -/
theorem deriv_small [CompleteSpace V] (hr₀ : 0 < r₀) (hg : AnalyticOnNhd ℂ g (ball 0 r₀))
    (hb : ∀ x ∈ ball (0 : E) r₀, ‖g x‖ ≤ 2) (hD0 : fderiv ℂ g 0 = 0) {B : E} (hB : ‖B‖ ≤ r₀ / 4)
    (Y : E) :
    ‖fderiv ℂ g B Y‖ ≤ 16 * ‖B‖ * ‖Y‖ / r₀ ^ 2 := by
  set F : E → V := fun x => fderiv ℂ g x Y
  have hFa : AnalyticOnNhd ℂ F (ball 0 r₀) := by
    have h1 := hg.fderiv
    intro x hx
    exact (ContinuousLinearMap.apply ℂ V Y).analyticAt _ |>.comp (h1 x hx)
  have hR : 0 < r₀ / 2 := by positivity
  have hsub : ball (0 : E) (r₀ / 2) ⊆ ball 0 r₀ := ball_subset_ball (by linarith)
  have hFd : DifferentiableOn ℂ F (ball 0 (r₀ / 2)) := (hFa.mono hsub).differentiableOn
  have hFb : ∀ x ∈ ball (0 : E) (r₀ / 2), ‖F x‖ ≤ 4 * ‖Y‖ / r₀ := by
    intro x hx
    have hx' : ‖x‖ ≤ r₀ / 2 := by rw [mem_ball, dist_zero_right] at hx; exact hx.le
    calc ‖F x‖ ≤ ‖fderiv ℂ g x‖ * ‖Y‖ := (fderiv ℂ g x).le_opNorm Y
      _ ≤ 4 / r₀ * ‖Y‖ :=
        mul_le_mul_of_nonneg_right (deriv_bound hr₀ hg.differentiableOn hb hx') (norm_nonneg _)
      _ = 4 * ‖Y‖ / r₀ := by ring
  have hF0 : F 0 = 0 := by simp [F, hD0]
  have hB' : ‖B‖ ≤ r₀ / 2 / 2 := by linarith
  have := CauchyBanach.norm_le_of_zero hR hFd hFb hF0 hB'
  calc ‖F B‖ ≤ 2 * (4 * ‖Y‖ / r₀) / (r₀ / 2) * ‖B‖ := this
    _ = 16 * ‖B‖ * ‖Y‖ / r₀ ^ 2 := by field_simp; ring

/-- **The second bound of `eq:unit-remainder` with the constant of the proof**, for a holomorphic
`g`: `‖g(B) - g(B')‖ ≤ 8/r₀² max(‖B‖, ‖B'‖) ‖B - B'‖`, by Cauchy's estimate for
`s ↦ g(sB) - g(sB')` and the lemma of Schwarz of the second order. -/
theorem remainder_lipschitz_eight (hr₀ : 0 < r₀) (hg : DifferentiableOn ℂ g (ball 0 r₀))
    (hb : ∀ x ∈ ball (0 : E) r₀, ‖g x‖ ≤ 2) (hD0 : fderiv ℂ g 0 = 0) {B B' : E}
    (hB : ‖B‖ ≤ r₀ / 4) (hB' : ‖B'‖ ≤ r₀ / 4) :
    ‖g B - g B'‖ ≤ 8 / r₀ ^ 2 * max ‖B‖ ‖B'‖ * ‖B - B'‖ := by
  set m := max ‖B‖ ‖B'‖
  rcases (norm_nonneg B).trans (le_max_left _ _ : ‖B‖ ≤ m) |>.eq_or_lt with hm0 | hm0
  · have h0 : ∀ X : E, ‖X‖ ≤ m → X = 0 := fun X hX => norm_le_zero_iff.1 (hm0 ▸ hX)
    simp [h0 B (le_max_left _ _), h0 B' (le_max_right _ _)]
  -- the map `k(s) = g(sB) - g(sB')` on the disc `|s| < R`, `R = r₀/(2m) ≥ 2`
  have hm : 0 < m := hm0
  set R := r₀ / (2 * m)
  have hR2 : 2 ≤ R := by
    rw [le_div_iff₀ (by positivity)]
    linarith [max_le hB hB']
  have hball : ∀ X : E, ‖X‖ ≤ m → ∀ s ∈ ball (0 : ℂ) R, ‖s • X‖ ≤ r₀ / 2 := fun X hX s hs => by
    rw [mem_ball_zero_iff] at hs
    rw [norm_smul]
    calc ‖s‖ * ‖X‖ ≤ R * m := mul_le_mul hs.le hX (norm_nonneg _) (by linarith)
      _ = r₀ / 2 := by simp only [R]; field_simp
  have hsub : closedBall (0 : E) (r₀ / 2) ⊆ ball 0 r₀ := closedBall_subset_ball (by linarith)
  have hgs : ∀ X : E, ‖X‖ ≤ m → DifferentiableOn ℂ (fun s : ℂ => g (s • X)) (ball 0 R) :=
    fun X hX => hg.comp (differentiableOn_id.smul_const X) fun s hs =>
      hsub (mem_closedBall_zero_iff.2 (hball X hX s hs))
  set k : ℂ → V := fun s => g (s • B) - g (s • B')
  have hk : DifferentiableOn ℂ k (ball 0 R) :=
    (hgs B (le_max_left _ _)).sub (hgs B' (le_max_right _ _))
  have hk0 : k 0 = 0 := by simp [k]
  have hgd : HasFDerivAt g (0 : E →L[ℂ] V) 0 :=
    hD0 ▸ (hg.differentiableAt (ball_mem_nhds 0 hr₀)).hasFDerivAt
  have hkd : HasFDerivAt k (0 : ℂ →L[ℂ] V) 0 := by
    have hs : ∀ X : E, HasFDerivAt (fun s : ℂ => g (s • X)) (0 : ℂ →L[ℂ] V) 0 := fun X => by
      have h1 : HasFDerivAt g (0 : E →L[ℂ] V) ((0 : ℂ) • X) := by rwa [zero_smul]
      have h2 : HasFDerivAt (fun s : ℂ => g (s • X))
          ((0 : E →L[ℂ] V).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight X)) 0 :=
        h1.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).smul_const X)
      rwa [ContinuousLinearMap.zero_comp] at h2
    have h3 := (hs B).sub (hs B')
    rwa [sub_zero] at h3
  -- Cauchy's estimate bounds `k` on the disc
  have hK : ∀ s ∈ ball (0 : ℂ) R, ‖k s - k 0‖ ≤ 2 * ‖B - B'‖ / m := fun s hs => by
    rw [hk0, sub_zero]
    have h := CauchyBanach.norm_sub_le_of_ball hr₀ hg hb (hball B' (le_max_right _ _) s hs)
      (hball B (le_max_left _ _) s hs)
    rw [mem_ball_zero_iff] at hs
    rw [← smul_sub, norm_smul] at h
    calc ‖k s‖ ≤ 2 * 2 / r₀ * (‖s‖ * ‖B - B'‖) := h
      _ ≤ 2 * 2 / r₀ * (R * ‖B - B'‖) := by gcongr
      _ = 2 * ‖B - B'‖ / m := by simp only [R]; field_simp
  -- Schwarz of the second order at `s = 1`
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; linarith
  have h := SchwarzCauchy.schwarz_two hk hK hkd h1
  simp only [hk0, sub_zero, norm_one, one_smul, k] at h
  calc ‖g B - g B'‖ ≤ 2 * ‖B - B'‖ / m * (1 / R) ^ 2 := h
    _ = 8 / r₀ ^ 2 * m * ‖B - B'‖ := by simp only [R]; field_simp; ring

/-- **The second bound of `eq:unit-remainder`**, for a holomorphic `g`, with the Core's constant
`16` (the proof gives `8`, `remainder_lipschitz_eight`). -/
theorem remainder_lipschitz (hr₀ : 0 < r₀) (hg : DifferentiableOn ℂ g (ball 0 r₀))
    (hb : ∀ x ∈ ball (0 : E) r₀, ‖g x‖ ≤ 2) (hD0 : fderiv ℂ g 0 = 0) {B B' : E}
    (hB : ‖B‖ ≤ r₀ / 4) (hB' : ‖B'‖ ≤ r₀ / 4) :
    ‖g B - g B'‖ ≤ 16 / r₀ ^ 2 * max ‖B‖ ‖B'‖ * ‖B - B'‖ :=
  (remainder_lipschitz_eight hr₀ hg hb hD0 hB hB').trans (by gcongr; norm_num)

/-- **The first bound of `eq:unit-remainder` with the constant of the proof**, for a holomorphic
`g`: `‖g(B)‖ ≤ 2‖B‖²/r₀²`, by the lemma of Schwarz of the second order. -/
theorem remainder_square_two (hg : DifferentiableOn ℂ g (ball 0 r₀))
    (hb : ∀ x ∈ ball (0 : E) r₀, ‖g x‖ ≤ 2) (h0 : g 0 = 0)
    (hD0 : HasFDerivAt g (0 : E →L[ℂ] V) 0) {B : E}
    (hB : B ∈ ball (0 : E) r₀) : ‖g B‖ ≤ 2 * ‖B‖ ^ 2 / r₀ ^ 2 := by
  have h := SchwarzCauchy.schwarz_two hg (K := 2)
    (fun y hy => by rw [h0, sub_zero]; exact hb y hy) hD0 hB
  rw [h0, sub_zero, sub_zero] at h
  rwa [div_pow, ← mul_div_assoc] at h

/-- **The first bound of `eq:unit-remainder`**, for a holomorphic `g`, with the Core's constant:
`‖g(B)‖ ≤ 2‖B‖²/r₀² ≤ 4‖B‖²/r₀²` (`remainder_square_two`). -/
theorem remainder_square (hr₀ : 0 < r₀) (hg : DifferentiableOn ℂ g (ball 0 r₀))
    (hb : ∀ x ∈ ball (0 : E) r₀, ‖g x‖ ≤ 2) (h0 : g 0 = 0)
    (hD0 : HasFDerivAt g (0 : E →L[ℂ] V) 0) {B : E}
    (hB : B ∈ ball (0 : E) r₀) : ‖g B‖ ≤ 4 * ‖B‖ ^ 2 / r₀ ^ 2 :=
  (remainder_square_two hg hb h0 hD0 hB).trans (by gcongr; norm_num)

end UnitRemainder
end CoreLean

end
