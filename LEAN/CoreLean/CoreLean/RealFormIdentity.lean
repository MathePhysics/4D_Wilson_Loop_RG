module

public import CoreLean.Algebra

@[expose] public section

/-! # The identity theorem on a real form (F598)

`lem:remainder-local`(i) is proved at real fields (`eq:fluctuation-weight`, `prop:action-fluctuation`) and stated at
complex ones. Both sides are holomorphic on a convex open set `P` (the polydisc); they agree at its real points. For a
point `a + ib` of `P` with `a ∈ P` and `a + tb` real for real `t`, the function `z ↦ h(a + zb)` is holomorphic on the
convex open set `{z | a + zb ∈ P}`, which contains `0` and `i`, and vanishes at its real points near `0`; by the identity
theorem in one variable it vanishes at `i`.
* `zero_of_real_line`;
* `eq_of_real_polydisc`: two holomorphic functions on the polydisc of the functions with values in `𝔤^c` which agree
  at its points with values in `𝔤` agree at all its points with values in `𝔤^c`. -/

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RemainderLocal

/-- **A holomorphic function on a convex open set which vanishes on a real line through a point of the set vanishes
on the complex line.** -/
theorem zero_of_real_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Set E} (hP : IsOpen P)
    (hconv : Convex ℝ P) {h : E → ℂ} (hh : AnalyticOnNhd ℂ h P) {a b : E} (ha : a ∈ P)
    (hab : a + Complex.I • b ∈ P) (hreal : ∀ t : ℝ, a + (t : ℂ) • b ∈ P → h (a + (t : ℂ) • b) = 0) :
    h (a + Complex.I • b) = 0 := by
  set ℓ : ℂ → E := fun z => a + z • b with hℓ
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  set D := ℓ ⁻¹' P with hD
  have hDo : IsOpen D := hP.preimage hℓc
  have hDc : Convex ℝ D := by
    intro z hz w hw s t hs ht hst
    have e : ℓ (s • z + t • w) = s • ℓ z + t • ℓ w := by
      calc ℓ (s • z + t • w) = (s + t) • a + (s • (z • b) + t • (w • b)) := by
            simp only [hℓ, hst, one_smul, add_smul, smul_assoc]
        _ = s • ℓ z + t • ℓ w := by
            simp only [hℓ, smul_add, add_smul]
            abel
    show ℓ (s • z + t • w) ∈ P
    rw [e]
    exact hconv hz hw hs ht hst
  have hφ : AnalyticOnNhd ℂ (h ∘ ℓ) D := by
    intro z hz
    have hlin : AnalyticAt ℂ ℓ z :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hh (ℓ z) hz).comp hlin
  have h0 : (0 : ℂ) ∈ D := by
    show a + (0 : ℂ) • b ∈ P
    rw [zero_smul, add_zero]
    exact ha
  have hI : Complex.I ∈ D := hab
  -- `h ∘ ℓ` vanishes at the real points near `0`
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (h ∘ ℓ) z = 0 := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D := hDo.mem_nhds h0
    have hev' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ((t : ℂ) ∈ D) := by
      have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto (0 : ℝ))
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact hc.eventually hev
    have hmap : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Complex.continuous_ofReal.tendsto (0 : ℝ))
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    have hfr : ∃ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (h ∘ ℓ) (t : ℂ) = 0 :=
      (hev'.mono fun t ht => hreal t ht).frequently
    exact hmap.frequently hfr
  have hzero := hφ.eqOn_zero_of_preconnected_of_frequently_eq_zero hDc.isPreconnected h0 hfreq hI
  exact hzero

open Matrix in
/-- **The identity theorem on the polydisc of the real form**: two holomorphic functions on the polydisc `‖A(b)‖ < r`
of the functions on a finite set with values in the matrices, which agree at the points with values in `𝔤`, agree at
the points with values in `𝔤^c`. -/
theorem eq_of_real_polydisc {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {ι : Type*} [Fintype ι] {r : ℝ}
    {f g : (ι → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 r))
    (hreal : ∀ A : ι → Matrix (Fin N) (Fin N) ℂ, (∀ i, A i ∈ G.lie) → A ∈ Metric.ball 0 r → f A = g A)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (hA : ∀ i, A i ∈ G.lieC) (hAr : A ∈ Metric.ball 0 r) : f A = g A := by
  have hdec : ∀ X : Matrix (Fin N) (Fin N) ℂ, X ∈ G.lieC → ∃ a ∈ G.lie, ∃ b ∈ G.lie, X = a + Complex.I • b ∧ ‖a‖ ≤ ‖X‖ := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, b, hb, rfl, ?_⟩
    have hs : (a + Complex.I • b).conjTranspose = a - Complex.I • b := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ha.1, hb.1, Complex.star_def, Complex.conj_I,
        neg_smul, ← sub_eq_add_neg]
    have e : a = (1 / 2 : ℂ) • ((a + Complex.I • b) + (a + Complex.I • b).conjTranspose) := by
      rw [hs]; module
    calc ‖a‖ = ‖(1 / 2 : ℂ) • ((a + Complex.I • b) + (a + Complex.I • b).conjTranspose)‖ := by rw [← e]
      _ ≤ ‖(1 / 2 : ℂ)‖ * (‖a + Complex.I • b‖ + ‖(a + Complex.I • b).conjTranspose‖) := by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖a + Complex.I • b‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]; norm_num; ring
  choose a ha b hb hab hna using fun i => hdec (A i) (hA i)
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.1 hAr)
  have hAe : A = (fun i => a i) + Complex.I • (fun i => b i) := funext fun i => hab i
  have haB : (fun i => a i) ∈ Metric.ball (0 : ι → Matrix (Fin N) (Fin N) ℂ) r := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    intro i
    exact lt_of_le_of_lt (hna i) ((pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 hAr) i)
  have h := zero_of_real_line (h := fun X => f X - g X) Metric.isOpen_ball (convex_ball 0 r)
    (hf.sub hg) haB (by rw [← hAe]; exact hAr) (fun t ht => by
      show f _ - g _ = 0
      rw [hreal ((fun i => a i) + (t : ℂ) • fun i => b i)
        (fun i => hG.add_mem _ (ha i) _ (GaugeGroup.smul_mem_lie G (hb i) t)) ht, sub_self])
  rw [hAe]
  exact sub_eq_zero.1 h
