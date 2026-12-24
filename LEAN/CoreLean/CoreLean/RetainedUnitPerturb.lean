/-
`thm:unit-lattice`(i), step 5 (the pairs of blocks at the background), the perturbation (5d) of `SECTION10_PLAN.md`
in abstract form: the linear part in `b` of a function `g(a, b)` which is holomorphic and bounded by `M` on the
ball of the radius `r` of `X × Y` moves with `a` at most by `16M‖a‖/r²`, for `‖a‖ ≤ r/4`.

This is the lemma of Schwarz of the core's proof ("the coefficients of `q^V_c` at `V = e^{iZ}` are holomorphic in
`Z` near `0` and equal those of `q_c` at `Z = 0`"), with the radius and the bound explicit: the derivative in the
direction `(0, b)` is holomorphic in `a` and bounded by `2M‖b‖/r` on the ball of the radius `r/2`
(`CauchyBanach.norm_fderiv_le`), and its difference with its value at `0` vanishes at `0`
(`CauchyBanach.norm_le_of_zero`).
-/
module

public import CoreLean.UnitRemainder

@[expose] public section

open Complex Metric Set

noncomputable section

namespace CoreLean
namespace UnitPerturb

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- The partial derivative in `b` is the derivative in the direction `(0, b)`. -/
lemma fderiv_right_eq (g : X × Y → Z) (a : X) (hd : DifferentiableAt ℂ g (a, 0)) (b : Y) :
    fderiv ℂ (fun y => g (a, y)) 0 b = fderiv ℂ g (a, 0) (0, b) := by
  have h1 : HasFDerivAt (fun y : Y => (a, y)) ((0 : Y →L[ℂ] X).prod (ContinuousLinearMap.id ℂ Y)) 0 :=
    (hasFDerivAt_const a 0).prodMk (hasFDerivAt_id 0)
  have h2 := hd.hasFDerivAt.comp (0 : Y) h1
  rw [show (fun y => g (a, y)) = g ∘ Prod.mk a from rfl, h2.fderiv]
  simp

/-- **The linear part moves by `16M‖a‖‖b‖/r²`.** -/
theorem linPart_lipschitz (g : X × Y → Z) {r M : ℝ} (hr : 0 < r) (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (hM : ∀ p ∈ ball (0 : X × Y) r, ‖g p‖ ≤ M) {a : X} (ha : ‖a‖ ≤ r / 4) (b : Y) :
    ‖fderiv ℂ (fun y => g (a, y)) 0 b - fderiv ℂ (fun y => g (0, y)) 0 b‖ ≤ 16 * M / r ^ 2 * ‖a‖ * ‖b‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hr))
  have hin (a' : X) (h : ‖a'‖ < r) : ((a', 0) : X × Y) ∈ ball (0 : X × Y) r := by
    rw [mem_ball, dist_zero_right, Prod.norm_def]; simpa using h
  have hdiff (a' : X) (h : ‖a'‖ < r) : DifferentiableAt ℂ g (a', 0) :=
    (hg _ (hin a' h)).differentiableAt
  -- the derivative in the direction `(0, b)` as a function of `a`
  set Φ : X → Z := fun a' => fderiv ℂ g (a', 0) (0, b) with hΦ
  have hΦa : AnalyticOnNhd ℂ Φ (ball 0 r) := by
    intro a' ha'
    rw [mem_ball, dist_zero_right] at ha'
    have h1 : AnalyticAt ℂ (fderiv ℂ g) (a', 0) := hg.fderiv _ (hin a' ha')
    have h2 : AnalyticAt ℂ (fun a'' : X => ((a'', 0) : X × Y)) a' :=
      (ContinuousLinearMap.inl ℂ X Y).analyticAt a'
    exact (ContinuousLinearMap.apply ℂ Z ((0 : X), b)).analyticAt _ |>.comp
      (h1.comp (f := fun a'' : X => ((a'', 0) : X × Y)) h2)
  have hR : 0 < r / 2 := by positivity
  have hΦb : ∀ a' ∈ ball (0 : X) (r / 2), ‖Φ a'‖ ≤ 2 * M / r * ‖b‖ := by
    intro a' ha'
    rw [mem_ball, dist_zero_right] at ha'
    have hn : ‖((a', 0) : X × Y)‖ ≤ r / 2 := by rw [Prod.norm_def]; simpa using ha'.le
    have hf := CauchyBanach.norm_fderiv_le hr hg.differentiableOn hM hn
    calc ‖Φ a'‖ ≤ ‖fderiv ℂ g (a', 0)‖ * ‖((0 : X), b)‖ := (fderiv ℂ g (a', 0)).le_opNorm _
      _ ≤ 2 * M / r * ‖b‖ := by
          rw [show ‖((0 : X), b)‖ = ‖b‖ by rw [Prod.norm_def]; simp]
          exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  -- its difference with its value at `0`
  set Ψ : X → Z := fun a' => Φ a' - Φ 0 with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 (r / 2)) :=
    ((hΦa.mono (ball_subset_ball (by linarith))).differentiableOn).sub (differentiableOn_const _)
  have hΨb : ∀ a' ∈ ball (0 : X) (r / 2), ‖Ψ a'‖ ≤ 4 * M / r * ‖b‖ := by
    intro a' ha'
    have h0 : (0 : X) ∈ ball (0 : X) (r / 2) := mem_ball_self hR
    calc ‖Ψ a'‖ ≤ ‖Φ a'‖ + ‖Φ 0‖ := norm_sub_le _ _
      _ ≤ 2 * M / r * ‖b‖ + 2 * M / r * ‖b‖ := add_le_add (hΦb a' ha') (hΦb 0 h0)
      _ = 4 * M / r * ‖b‖ := by ring
  have hΨ0 : Ψ 0 = 0 := sub_self _
  have ha' : ‖a‖ ≤ r / 2 / 2 := by linarith
  have hS := CauchyBanach.norm_le_of_zero hR hΨd hΨb hΨ0 ha'
  have ha_r : ‖a‖ < r := by linarith [norm_nonneg a]
  rw [fderiv_right_eq g a (hdiff a ha_r), fderiv_right_eq g 0 (hdiff 0 (by simpa using hr))]
  calc ‖Φ a - Φ 0‖ = ‖Ψ a‖ := rfl
    _ ≤ 2 * (4 * M / r * ‖b‖) / (r / 2) * ‖a‖ := hS
    _ = 16 * M / r ^ 2 * ‖a‖ * ‖b‖ := by field_simp; ring

end UnitPerturb
end CoreLean
