module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzInterpolation

/-!
# Schwarz estimates for differences of holomorphic families

## Main statements

* `norm_sub_le_two_mul_min_inv` compares the values at one and zero even when one lies
  outside the disc of holomorphy.
* `norm_mixedDiff_le` gains both inverse radii for a difference of increments.
* `norm_sub_le_of_affine_bound` allows the bound on a subdisc to grow with its radius.

## Implementation notes

In the application to logarithms, the second variable scales the further potentials.
The separate hypotheses at one come from the estimate for the second run alone.

## References

* Supplement `prop:two-run-fluctuation-integrals`, `prop:two-run-second-step`(i)–(ii).
* Core `thm:polymer-logarithm`, `thm:collected-step`.
-/

public section

open Metric Set Filter Topology

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Supplement `prop:two-run-fluctuation-integrals`. Schwarz on the interpolation disc
and the separate estimate at one give the better of the two bounds. -/
theorem norm_sub_le_two_mul_min_inv {f : ℂ → F} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hB : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ B)
    (h1 : ‖f 1‖ ≤ B) : ‖f 1 - f 0‖ ≤ 2 * B * min 1 R⁻¹ := by
  rcases le_total R 1 with h | h
  · rw [min_eq_left ((one_le_inv₀ hR).2 h), mul_one, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h1 (hB 0 (mem_ball_self hR)))
  · have hi := (inv_le_one₀ hR).2 h
    rw [min_eq_right hi, mul_right_comm]
    exact norm_sub_le_two_mul_mul_of_differentiableOn_lineMap (L := f) (inv_pos.2 hR) hi
      (by simpa [AffineMap.lineMap_apply_module] using hf)
      (by simpa [AffineMap.lineMap_apply_module] using hB) h1

/-- Supplement `eq:two-run-fluctuation-integrals`, the inverse radius bound. -/
theorem norm_sub_le_two_mul_div_of_norm_one_le {f : ℂ → F} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hB : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ B)
    (h1 : ‖f 1‖ ≤ B) : ‖f 1 - f 0‖ ≤ 2 * B / R := by
  have hB₀ := (norm_nonneg _).trans h1
  rw [div_eq_mul_inv]
  exact (norm_sub_le_two_mul_min_inv hR hf hB h1).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

/-- Supplement `prop:two-run-second-step`(i). Schwarz first in the potential parameter
and then in the interpolation parameter. For `s₀ = 2 E₀ / E'` the bound is `2 (E'/E₀) B / R`. -/
theorem norm_mixedDiff_le {f : ℂ → ℂ → F} {R s₀ B : ℝ} (hR : 0 < R) (hs : 1 < s₀)
    (hf : DifferentiableOn ℂ (Function.uncurry f) (ball 0 R ×ˢ ball 0 s₀))
    (h1 : DifferentiableOn ℂ (f 1) (ball 0 s₀))
    (hB : ∀ l ∈ insert (1 : ℂ) (ball 0 R), ∀ s ∈ ball (0 : ℂ) s₀, ‖f l s‖ ≤ B) :
    ‖(f 1 1 - f 1 0) - (f 0 1 - f 0 0)‖ ≤ 4 * B / (s₀ * R) := by
  have hs₀ : 0 < s₀ := zero_lt_one.trans hs
  have hs₁ : (1 : ℂ) ∈ ball (0 : ℂ) s₀ := by simpa
  have slice (s : ℂ) (hs' : s ∈ ball (0 : ℂ) s₀) :
      DifferentiableOn ℂ (fun l ↦ f l s) (ball 0 R) :=
    hf.comp (differentiable_id.prodMk (differentiable_const s)).differentiableOn
      fun _ hl ↦ ⟨hl, hs'⟩
  have bound (l : ℂ) (hl : l ∈ insert (1 : ℂ) (ball 0 R)) :
      ‖f l 1 - f l 0‖ ≤ 2 * B / s₀ := by
    have hd : DifferentiableOn ℂ (f l) (ball 0 s₀) := by
      rcases mem_insert_iff.mp hl with rfl | hl'
      · exact h1
      · exact hf.comp ((differentiable_const l).prodMk differentiable_id).differentiableOn
          fun _ ht ↦ ⟨hl', ht⟩
    simpa using norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hd hs₀ (hB l hl)
      (ball_subset_closedBall hs₁) (hB l hl 1 hs₁)
  have hg := (slice 1 hs₁).sub (slice 0 (mem_ball_self hs₀))
  refine (norm_sub_le_two_mul_div_of_norm_one_le hR hg
    (fun l hl ↦ bound l (mem_insert_of_mem _ hl)) (bound 1 (mem_insert _ _))).trans_eq ?_
  ring

/-- Supplement `prop:two-run-second-step`(ii). If the disc reaches past one, only bounds
on smaller discs are needed. Otherwise the two single-run estimates suffice. -/
theorem norm_sub_le_of_affine_bound {h : ℂ → F} {R K W Δ : ℝ} (hR : 0 < R)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hΔ : 0 ≤ Δ)
    (hsmall : R ≤ 1 → ‖h 1‖ + ‖h 0‖ ≤ 2 * K * W)
    (hdisc : ∀ r : ℝ, 1 < r → r < R →
      DifferentiableOn ℂ h (ball 0 r) ∧ ∀ z ∈ ball (0 : ℂ) r, ‖h z‖ ≤ K * (W + r * Δ)) :
    ‖h 1 - h 0‖ ≤ 2 * K * (W / R + Δ) := by
  rcases le_or_gt R 1 with hle | hlt
  · exact (norm_sub_le _ _).trans ((hsmall hle).trans
      (mul_le_mul_of_nonneg_left ((le_div_self hW hR hle).trans (le_add_of_nonneg_right hΔ))
        (by positivity)))
  have hc : ContinuousAt (fun r ↦ 2 * K * (W / r + Δ)) R := by
    fun_prop (disch := positivity)
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R))) ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
  obtain ⟨hd, hb⟩ := hdisc r hr.1 hr.2
  have hr₀ := zero_lt_one.trans hr.1
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) r := by simpa using hr.1
  refine (norm_sub_le_two_mul_div_of_norm_one_le hr₀ hd hb (hb 1 h1)).trans_eq ?_
  field_simp

end Complex
