module

public import CoreLean.AnalyticConj
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Analytic maps which commute with the star near a point

Let `E`, `F` be complex normed spaces with an isometric star.  An analytic map which takes
self-adjoint values on a short piece of every real line through `0` with a self-adjoint direction
commutes with the star near `0`: `f (star a) = star (f a)`.  The difference vanishes on the
self-adjoint points of a ball, by the identity theorem along `z ↦ z • b`, and then on the ball along
`z ↦ Re a + z • Im a`, which passes through `a` at `z = i`.

## Main statements

* `AnalyticOnNhd.eqOn_zero_ball_of_isSelfAdjoint`: an analytic map on a ball about `0` which
  vanishes on short self-adjoint rays vanishes on the smaller ball.
* `AnalyticAt.eventually_map_star`: the commutation with the star.

## Implementation notes

`AnalyticOnNhd.eqOn_zero_of_convex_of_real` is the first argument for `ℂ^ι` with the entrywise
conjugation; here the star is any isometric one, for instance the adjoint of the entries of a field
of matrices.
-/

@[expose] public section

open Filter Topology Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- An analytic map on a ball about `0` which vanishes at `x + t • y` for all small real `t`
vanishes at the points `x + z • y` of the ball. -/
theorem AnalyticOnNhd.eq_zero_of_eventually_line {f : E → F} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) {x y : E} (hx : ‖x‖ < r)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (x + (t : ℂ) • y) = 0) {z : ℂ} (hz : ‖x + z • y‖ < r) :
    f (x + z • y) = 0 := by
  let γ : ℂ → E := fun w ↦ x + w • y
  have hγ (w : ℂ) : AnalyticAt ℂ γ w :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hconv : Convex ℝ (γ ⁻¹' ball 0 r) := fun w hw w' hw' a b ha hb hab ↦ by
    have e : γ (a • w + b • w') = a • γ w + b • γ w' := by
      simp only [γ, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    change γ _ ∈ ball 0 r
    exact e ▸ convex_ball 0 r hw hw' ha hb hab
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f (γ w) = 0 := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t ht using Complex.ofReal_ne_zero.2 ht⟩
    exact ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently
  have h0 : (0 : ℂ) ∈ γ ⁻¹' ball 0 r := by simpa [γ] using hx
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (f := fun w ↦ f (γ w)) (fun w hw ↦ (hf _ hw).comp (hγ w)) hconv.isPreconnected h0 hfreq
    (show z ∈ γ ⁻¹' ball 0 r by simpa [γ] using hz)

variable [StarAddMonoid E] [NormedStarGroup E] [StarModule ℂ E]

/-- An analytic map on a ball about `0` which vanishes on a short piece of every self-adjoint ray
vanishes on the ball of half the radius. -/
theorem AnalyticOnNhd.eqOn_zero_ball_of_isSelfAdjoint {f : E → F} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (h : ∀ b : E, star b = b → ∀ᶠ t : ℝ in 𝓝 0, f ((t : ℂ) • b) = 0) :
    Set.EqOn f 0 (ball 0 (r / 2)) := by
  intro a ha
  rw [mem_ball_zero_iff] at ha
  have hr : 0 < r := by linarith [norm_nonneg a]
  have hreal (b : E) (hb : star b = b) (hbr : ‖b‖ < r) : f b = 0 := by
    have := hf.eq_zero_of_eventually_line (x := 0) (y := b) (z := 1) (by simpa using hr)
      (by simpa using h b hb) (by simpa using hbr)
    simpa using this
  let x : E := realPart a
  let y : E := imaginaryPart a
  have hx : star x = x := (realPart a).2
  have hy : star y = y := (imaginaryPart a).2
  have hxr : ‖x‖ < r := (realPart.norm_le a).trans_lt (by linarith)
  have hline : ∀ᶠ t : ℝ in 𝓝 0, f (x + (t : ℂ) • y) = 0 := by
    have hc : Continuous fun t : ℝ ↦ ‖x + (t : ℂ) • y‖ := by fun_prop
    filter_upwards [(hc.tendsto' 0 ‖x‖ (by simp)).eventually_lt_const hxr] with t ht
    exact hreal _ (by simp [hx, hy, star_smul]) ht
  have e : x + Complex.I • y = a := realPart_add_I_smul_imaginaryPart a
  simpa only [e, Pi.zero_apply] using
    hf.eq_zero_of_eventually_line hxr hline (z := Complex.I) (by rw [e]; linarith)

variable [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F]

/-- **An analytic map with self-adjoint values on short self-adjoint rays commutes with the star
near `0`.** -/
theorem AnalyticAt.eventually_map_star {f : E → F} (hf : AnalyticAt ℂ f 0)
    (h : ∀ b : E, star b = b → ∀ᶠ t : ℝ in 𝓝 0, star (f ((t : ℂ) • b)) = f ((t : ℂ) • b)) :
    ∀ᶠ a in 𝓝 0, f (star a) = star (f a) := by
  have hg : AnalyticAt ℂ (fun a ↦ star (f (star a)) - f a) 0 :=
    (CoreLean.AnalyticConj.analyticAt_conj (starL ℂ : E ≃L⋆[ℂ] E).toContinuousLinearMap
      (starL ℂ : F ≃L⋆[ℂ] F).toContinuousLinearMap (x := 0) (by simpa using hf)).sub hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hg.eventually_analyticAt
  have h0 := AnalyticOnNhd.eqOn_zero_ball_of_isSelfAdjoint (r := r) (fun a ha ↦ hball ha)
    fun b hb ↦ by
      filter_upwards [h b hb] with t ht
      rw [star_smul, hb, Complex.star_def, Complex.conj_ofReal, ht, sub_self]
  filter_upwards [ball_mem_nhds (0 : E) (half_pos hr)] with a ha
  rw [← star_star (f (star a)), sub_eq_zero.1 (h0 ha)]
