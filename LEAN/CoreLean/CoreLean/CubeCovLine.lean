module

public import CoreLean.Algebra

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-c1: analytic continuation along complex lines

Proof of `prop:cube-gauge`, "The covariance (iii)": the identities of the covariance hold first at real data near `0`
and for `c ∈ G`, and extend by analyticity. The extensions all go along complex lines, by the one-variable identity
theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`) on a disc, which is preconnected.
* `eq_of_line`: two functions analytic along the line `z ↦ zB` for `|z| < ρ`, `ρ > 1`, which agree near `z = 0`,
  agree at `B`.
* `germ_of_real`: two functions analytic on the ball of radius `ρ` which agree at the points of small norm of a real
  subspace `V` agree at the points of small norm of the form `v + iw`, `v, w ∈ V`, `‖v‖, ‖w‖ ≤ ‖e‖`: along the line
  `z ↦ v + zw` they agree at the real `z` near `0`, which accumulate at `0`, hence at `z = i`.
* `eq_of_real_line`: two functions analytic along the line `z ↦ e(z)` of an analytic curve on a disc of radius `ρ > 1`
  which agree at the real `z` of the disc agree at `z = i`. -/

open Set Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedSmallField

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The real points of the punctured neighbourhood of `0` accumulate at `0` in `ℂ`. -/
theorem frequently_real_of_eventually {p : ℂ → Prop} (h : ∀ᶠ t : ℝ in 𝓝 0, p (t : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), p z := by
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (0 : ℝ)
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.2 ht
  have h' : ∃ᶠ t : ℝ in 𝓝[≠] 0, p (t : ℂ) := (h.filter_mono nhdsWithin_le_nhds).frequently
  exact hT.frequently h'

/-- **Continuation along `z ↦ zB`.** -/
theorem eq_of_line (f g : E → F) (B : E) {ρ : ℝ} (hρ : 1 < ρ)
    (hf : ∀ z : ℂ, ‖z‖ < ρ → AnalyticAt ℂ f (z • B)) (hg : ∀ z : ℂ, ‖z‖ < ρ → AnalyticAt ℂ g (z • B))
    (hgerm : ∀ᶠ z in 𝓝 (0 : ℂ), f (z • B) = g (z • B)) : f B = g B := by
  have hlin : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ => z • B) z := fun z => analyticAt_id.smul analyticAt_const
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => f (z • B)) (ball 0 ρ) := fun z hz =>
    AnalyticAt.comp (g := f) (f := fun z : ℂ => z • B) (hf z (mem_ball_zero_iff.1 hz)) (hlin z)
  have hG : AnalyticOnNhd ℂ (fun z : ℂ => g (z • B)) (ball 0 ρ) := fun z hz =>
    AnalyticAt.comp (g := g) (f := fun z : ℂ => z • B) (hg z (mem_ball_zero_iff.1 hz)) (hlin z)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (zero_lt_one.trans hρ)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, norm_one]; exact hρ
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f (z • B) = g (z • B) :=
    (hgerm.filter_mono nhdsWithin_le_nhds).frequently
  have := hF.eqOn_of_preconnected_of_frequently_eq hG (convex_ball 0 ρ).isPreconnected h0 hfr h1
  simpa only [one_smul] using this

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- **Continuation from the real points of an analytic curve**: if `f ∘ e` and `g ∘ e` are analytic on the disc of
radius `ρ > 1` and agree at its real points near `0`, they agree at `z = i`. -/
theorem eq_of_real_line (f g : E → F) (e : ℂ → E) {ρ : ℝ} (hρ : 1 < ρ)
    (hf : AnalyticOnNhd ℂ (fun z => f (e z)) (ball 0 ρ)) (hg : AnalyticOnNhd ℂ (fun z => g (e z)) (ball 0 ρ))
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, f (e t) = g (e t)) : f (e Complex.I) = g (e Complex.I) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (zero_lt_one.trans hρ)
  have hI : Complex.I ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, Complex.norm_I]; exact hρ
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball 0 ρ).isPreconnected h0
    (frequently_real_of_eventually (p := fun z => f (e z) = g (e z)) hreal) hI

/-- **From the real germ to the complex germ.** -/
theorem germ_of_real (f g : E → F) (V : Set E) (hV : ∀ v ∈ V, ∀ w ∈ V, ∀ t : ℝ, v + (t : ℂ) • w ∈ V)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hf : ∀ e, ‖e‖ < ρ → AnalyticAt ℂ f e) (hg : ∀ e, ‖e‖ < ρ → AnalyticAt ℂ g e)
    (hreal : ∀ v ∈ V, ‖v‖ < δ → f v = g v) :
    ∀ v ∈ V, ∀ w ∈ V, ‖v‖ < min ρ δ / 4 → ‖w‖ < min ρ δ / 4 → f (v + Complex.I • w) = g (v + Complex.I • w) := by
  intro v hv w hw hvn hwn
  set m := min ρ δ with hm
  have hmρ : m ≤ ρ := min_le_left _ _
  have hmδ : m ≤ δ := min_le_right _ _
  -- on the disc `|z| < 2` the line stays in the ball of radius `3m/4`
  have hline : ∀ z : ℂ, ‖z‖ < 2 → ‖v + z • w‖ < 3 * m / 4 := by
    intro z hz
    have h1 : ‖z • w‖ ≤ 2 * (m / 4) := by
      rw [norm_smul]
      exact mul_le_mul hz.le hwn.le (norm_nonneg _) (by norm_num)
    calc ‖v + z • w‖ ≤ ‖v‖ + ‖z • w‖ := norm_add_le _ _
      _ < m / 4 + 2 * (m / 4) := by linarith only [hvn, h1]
      _ = 3 * m / 4 := by ring
  have hm0 : 0 < m := lt_min hρ hδ
  have hlin : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ => v + z • w) z := fun z =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => f (v + z • w)) (ball 0 2) := fun z hz =>
    AnalyticAt.comp (g := f) (f := fun z : ℂ => v + z • w)
      (hf _ ((hline z (mem_ball_zero_iff.1 hz)).trans_le (by linarith only [hmρ, hm0]))) (hlin z)
  have hG : AnalyticOnNhd ℂ (fun z : ℂ => g (v + z • w)) (ball 0 2) := fun z hz =>
    AnalyticAt.comp (g := g) (f := fun z : ℂ => v + z • w)
      (hg _ ((hline z (mem_ball_zero_iff.1 hz)).trans_le (by linarith only [hmρ, hm0]))) (hlin z)
  have hr : ∀ᶠ t : ℝ in 𝓝 0, f (v + (t : ℂ) • w) = g (v + (t : ℂ) • w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 2)] with t ht
    rw [mem_ball_zero_iff] at ht
    refine hreal _ (hV v hv w hw t) ((hline t ?_).trans_le (by linarith only [hmδ, hm0]))
    rwa [Complex.norm_real]
  exact eq_of_real_line f g (fun z => v + z • w) (by norm_num : (1 : ℝ) < 2) hF hG hr

end RetainedSmallField
end CoreLean

end
