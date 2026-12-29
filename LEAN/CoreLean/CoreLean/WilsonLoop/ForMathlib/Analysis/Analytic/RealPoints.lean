module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The identity theorem from the real points of `ℂ^ι`

An analytic map on an open set of `ℂ^ι` which vanishes at the real points `{z | star z = z}` of
the set vanishes near each of them, and so on the connected component of the set through a real
point.  On an open convex set invariant under the conjugation this follows along the complex line
`z ↦ Re w + z Im w`, which is real on the real axis and passes through `w` at `z = i`; near a
real point it is the case of a small ball.

## Main statements

* `AnalyticOnNhd.eqOn_zero_of_convex_of_real`: on an open convex set invariant under the
  conjugation.
* `AnalyticOnNhd.eventuallyEq_zero_of_real`: near a real point of an open set.
* `AnalyticOnNhd.eqOn_zero_of_preconnected_of_real`,
  `AnalyticOnNhd.eqOn_of_preconnected_of_real`: on an open preconnected set with a real point.

## Implementation notes

The argument is that of upstream's `CoreLean.WilsonLoop.eq_zero_of_real_points`
(`Core/FinerSecondOrder.lean`), for maps with values in a normed space; that scalar lemma is now
derived from `AnalyticOnNhd.eqOn_zero_of_convex_of_real`.
-/

@[expose] public section

open Set Filter Topology

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : (ι → ℂ) → E}

namespace AnalyticOnNhd

/-- **A map analytic on an open convex set `Ω ⊂ ℂ^ι` invariant under the conjugation which
vanishes at the real points of `Ω` vanishes on `Ω`**: along the complex line
`z ↦ Re w + z Im w`, which is real on the real axis and passes through `w` at `z = i`. -/
theorem eqOn_zero_of_convex_of_real {Ω : Set (ι → ℂ)} (hf : AnalyticOnNhd ℂ f Ω) (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hs : ∀ w ∈ Ω, star w ∈ Ω) (h0 : ∀ w ∈ Ω, star w = w → f w = 0) :
    EqOn f 0 Ω := by
  intro w hw
  set R : ι → ℂ := fun i ↦ ((w i).re : ℂ) with hR
  set I' : ι → ℂ := fun i ↦ ((w i).im : ℂ) with hI
  set γ : ℂ → ι → ℂ := fun z ↦ R + z • I' with hγ
  have hγa : ∀ z, AnalyticAt ℂ γ z := fun z ↦
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγc : Continuous γ := by fun_prop
  have h1 : γ Complex.I = w := by
    funext i
    change ((w i).re : ℂ) + Complex.I * ((w i).im : ℂ) = w i
    rw [mul_comm]; exact Complex.re_add_im (w i)
  have hR0 : γ 0 ∈ Ω := by
    have h2 := hc hw (hs w hw) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have e : γ 0 = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • star w := by
      funext i
      change ((w i).re : ℂ) + 0 * ((w i).im : ℂ) = (1 / 2 : ℝ) • w i + (1 / 2 : ℝ) • star (w i)
      rw [← smul_add, show star (w i) = (starRingEnd ℂ) (w i) from rfl, Complex.add_conj,
        Complex.real_smul]
      push_cast; ring
    rwa [e]
  have hconv : Convex ℝ (γ ⁻¹' Ω) := fun z hz z' hz' a b ha hb hab ↦ by
    have h2 := hc hz hz' ha hb hab
    have e : γ (a • z + b • z') = a • γ z + b • γ z' := by
      funext i
      change R i + (a • z + b • z') * I' i = a • (R i + z * I' i) + b • (R i + z' * I' i)
      simp only [Complex.real_smul]
      have : (a : ℂ) + b = 1 := by exact_mod_cast hab
      linear_combination (-(R i)) * this
    change γ _ ∈ Ω
    rwa [e]
  have hreal : ∀ t : ℝ, star (γ (t : ℂ)) = γ (t : ℂ) := fun t ↦ by
    funext i
    change (starRingEnd ℂ) (((w i).re : ℂ) + (t : ℂ) * ((w i).im : ℂ)) = _
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
    rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f (γ z) = 0 := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.2 ht
    refine ht.frequently (Eventually.frequently ?_)
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, γ (t : ℂ) ∈ Ω :=
      ((hγc.comp Complex.continuous_ofReal).tendsto 0).eventually
        (ho.mem_nhds (by simpa only [Function.comp, Complex.ofReal_zero] using hR0))
    filter_upwards [nhdsWithin_le_nhds h3] with t ht
    exact h0 _ ht (hreal t)
  have hG : AnalyticOnNhd ℂ (fun z ↦ f (γ z)) (γ ⁻¹' Ω) := fun z hz ↦ (hf _ hz).comp (hγa z)
  have h4 := hG.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected hR0 hfreq
    (show Complex.I ∈ γ ⁻¹' Ω by change γ _ ∈ Ω; rwa [h1])
  rw [← h1]; exact h4

/-- **A map analytic on an open set of `ℂ^ι` which vanishes at its real points vanishes near
each of them**: `eqOn_zero_of_convex_of_real` on a ball about the point, which is convex and
invariant under the conjugation. -/
theorem eventuallyEq_zero_of_real {U : Set (ι → ℂ)} (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U)
    (h0 : ∀ w ∈ U, star w = w → f w = 0) {x : ι → ℂ} (hx : x ∈ U) (hxr : star x = x) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hs : ∀ w ∈ Metric.ball x r, star w ∈ Metric.ball x r := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rwa [← hxr, ← star_sub, norm_star]
  filter_upwards [Metric.ball_mem_nhds x hr] with w hw
  exact (hf.mono hball).eqOn_zero_of_convex_of_real Metric.isOpen_ball (convex_ball x r) hs
    (fun v hv hvr ↦ h0 v (hball hv) hvr) hw

/-- **The identity theorem from the real points**: a map analytic on an open preconnected set of
`ℂ^ι` with a real point which vanishes at the real points of the set vanishes on it. -/
theorem eqOn_zero_of_preconnected_of_real {U : Set (ι → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    (hU : IsOpen U) (hU' : IsPreconnected U) {x : ι → ℂ} (hx : x ∈ U) (hxr : star x = x)
    (h0 : ∀ w ∈ U, star w = w → f w = 0) : EqOn f 0 U :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU' hx
    (hf.eventuallyEq_zero_of_real hU h0 hx hxr)

/-- **The identity theorem from the real points**: two maps analytic on an open preconnected set
of `ℂ^ι` with a real point which agree at the real points of the set agree on it. -/
theorem eqOn_of_preconnected_of_real {U : Set (ι → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) (hU : IsOpen U) (hU' : IsPreconnected U) {x : ι → ℂ} (hx : x ∈ U)
    (hxr : star x = x) (h : ∀ w ∈ U, star w = w → f w = g w) : EqOn f g U := fun _ hz ↦
  sub_eq_zero.1 <| (hf.sub hg).eqOn_zero_of_preconnected_of_real hU hU' hx hxr
    (fun w hw hwr ↦ sub_eq_zero.2 (h w hw hwr)) hz

end AnalyticOnNhd
