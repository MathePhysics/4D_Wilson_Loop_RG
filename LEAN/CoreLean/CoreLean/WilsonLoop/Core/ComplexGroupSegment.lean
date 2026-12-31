module

public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# Holomorphic transformations with values in the complex group

Core, `prop:chain-membership`(iii): a transformation which is holomorphic along the segment from `-i` to `i`, and which has its values in `G` at the real points near zero, has its values in `G^c` near the segment.

* `eventually_mem_complexified_of_real`: this statement, by continuation along the segment.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open AverageHolo ParamExp

/-- A holomorphic function on a ball with values in `𝔤^c` at points which accumulate at a point of the ball has them on the ball. -/
theorem mem_lieC_of_frequently {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {f : ℂ → Matrix (Fin N) (Fin N) ℂ} {w c : ℂ} {ε : ℝ} (hw : w ∈ Metric.ball c ε) (hf : ∀ z ∈ Metric.ball c ε, AnalyticAt ℂ f z) (h : ∃ᶠ z in 𝓝[≠] w, f z ∈ G.lieC) :
    ∀ z ∈ Metric.ball c ε, f z ∈ G.lieC := by
  obtain ⟨q, hq⟩ := (GaugeGroup.lieCSubmodule hG).exists_isCompl
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin N) (Fin N) ℂ →L[ℂ] q, ∀ X, p X = 0 ↔ X ∈ G.lieC := by
    refine ⟨LinearMap.toContinuousLinearMap (Submodule.projectionOnto q (GaugeGroup.lieCSubmodule hG) hq.symm), fun X ↦ ?_⟩
    rw [LinearMap.coe_toContinuousLinearMap', ← LinearMap.mem_ker, Submodule.ker_projectionOnto]
    exact Iff.rfl
  have ha : AnalyticOnNhd ℂ (fun z ↦ p (f z)) (Metric.ball c ε) := fun z hz ↦ (p.analyticAt _).comp_of_eq (hf z hz) rfl
  intro z hz
  exact (hp _).1 (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball c ε).isPreconnected hw (h.mono fun x hx ↦ (hp _).2 hx) hz)

/-- **A holomorphic transformation which is real at the real points near `0` has its values in `G^c` near the segment.** -/
theorem eventually_mem_complexified_of_real {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {f : ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hf : ∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ (f z : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hr : ∀ᶠ x : ℝ in 𝓝 0, f x ∈ G.carrier) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), f z ∈ G.complexified := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨δ, hδ, hlog⟩ : ∃ δ > 0, ∀ W : Matrix (Fin N) (Fin N) ℂ, dist W 1 < δ → ∀ V ∈ G.complexified ⊔ G.carrier, (V : Matrix (Fin N) (Fin N) ℂ) = W → LogM W ∈ G.lieC :=
    Metric.eventually_nhds_iff.1 G.eventually_logM_mem_lieC_of_mem_sup
  -- near a point of the segment one value in `G^c` and quotients in `G^c` or `G` at an accumulating set suffice
  have loc (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∃ ε > 0, ∀ w ∈ Metric.ball ((y : ℂ) * Complex.I) ε, f w ∈ G.complexified → (∃ᶠ z in 𝓝[≠] w, f z ∈ G.complexified ⊔ G.carrier) → ∀ z ∈ Metric.ball ((y : ℂ) * Complex.I) ε, f z ∈ G.complexified := by
    obtain ⟨Q, hQ⟩ : ∃ Q : ℂ × ℂ → Matrix (Fin N) (Fin N) ℂ, ∀ z, Q z = (f z.1 : Matrix (Fin N) (Fin N) ℂ) * ((f z.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val := ⟨_, fun _ ↦ rfl⟩
    have hc : ContinuousAt Q ((y : ℂ) * Complex.I, (y : ℂ) * Complex.I) := by
      rw [funext hQ]
      have h₁ : Tendsto (fun z : ℂ × ℂ ↦ (f z.1 : Matrix (Fin N) (Fin N) ℂ)) (𝓝 ((y : ℂ) * Complex.I, (y : ℂ) * Complex.I)) (𝓝 (f (y * Complex.I) : Matrix (Fin N) (Fin N) ℂ)) := (hf y hy).continuousAt.tendsto.comp (continuous_fst.tendsto _)
      have h₂ : Tendsto (fun z : ℂ × ℂ ↦ ((f z.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val) (𝓝 ((y : ℂ) * Complex.I, (y : ℂ) * Complex.I)) (𝓝 ((f (y * Complex.I))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val) := (hf y hy).val_units_inv.continuousAt.tendsto.comp (continuous_snd.tendsto _)
      exact h₁.mul h₂
    have h₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I, (y : ℂ) * Complex.I), dist (Q z) 1 < min δ 1 := by
      have h := hc.eventually (Metric.ball_mem_nhds _ (lt_min hδ one_pos))
      rwa [hQ, Units.mul_inv] at h
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h₁
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (hf y hy).eventually_analyticAt
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw hwG hfr z hz ↦ ?_⟩
    have hnear (z : ℂ) (hz : z ∈ Metric.ball ((y : ℂ) * Complex.I) (min ε₁ ε₂)) : dist (((f z * (f w)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) 1 < min δ 1 := by
      have h := hb₁ (y := (z, w)) (max_lt ((Metric.mem_ball.1 hz).trans_le (min_le_left _ _)) ((Metric.mem_ball.1 hw).trans_le (min_le_left _ _)))
      rwa [hQ] at h
    have hm := mem_lieC_of_frequently (G := G) hG (f := fun z ↦ LogM ((f z * (f w)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) hw (fun z hz ↦ by
        have h := hnear z hz
        rw [dist_eq_norm] at h
        exact (analyticOnNhd_LogM _ (h.trans_le (min_le_right _ _))).comp_of_eq ((hb₂ ((Metric.mem_ball.1 hz).trans_le (min_le_right _ _))).mul analyticAt_const) rfl)
      ((hfr.and_eventually (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw))).mono fun z hz ↦
        hlog _ ((hnear z hz.2).trans_le (min_le_left _ _)) _ (mul_mem hz.1 (inv_mem (Subgroup.mem_sup_left hwG))) rfl) z hz
    have h := hnear z hz
    rw [dist_eq_norm] at h
    have e : f z = expU (Complex.I • ((1 / Complex.I : ℂ) • LogM ((f z * (f w)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) * f w := by
      rw [expU_I_smul_logM (h.trans_le (min_le_right _ _)), inv_mul_cancel_right]
    rw [e]
    exact mul_mem (expU_mem_complexified hG ((GaugeGroup.lieCSubmodule hG).smul_mem _ hm)) hwG
  obtain ⟨u, hu⟩ : ∃ u : Set ℝ, u = {y : ℝ | ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), f z ∈ G.complexified} := ⟨_, rfl⟩
  have hct : Continuous fun y : ℝ ↦ (y : ℂ) * Complex.I := by fun_prop
  have huo : IsOpen u := by
    rw [hu, isOpen_iff_mem_nhds]
    exact fun y hy ↦ (hct.tendsto y).eventually hy.eventually_nhds
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu0 : (0 : ℝ) ∈ u := by
    rw [hu]
    obtain ⟨ε, hε, h⟩ := loc 0 h0
    have hz : ((0 : ℝ) : ℂ) * Complex.I = 0 := by rw [Complex.ofReal_zero, zero_mul]
    have hf0 : f 0 ∈ G.carrier := by simpa only [Complex.ofReal_zero] using hr.self_of_nhds
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ Complex.ofReal_ne_zero.2 hx⟩
      exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
    rw [hz] at h
    change ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), f z ∈ G.complexified
    rw [hz]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz'
    exact h 0 (Metric.mem_ball_self hε) (G.carrier_le_complexified hf0) (ht.frequently ((hr.filter_mono nhdsWithin_le_nhds).frequently.mono fun x hx ↦ Subgroup.mem_sup_right hx)) z hz'
  have hsub : Icc (-1 : ℝ) 1 ⊆ u := by
    refine isPreconnected_Icc.subset_of_closure_inter_subset huo ⟨0, h0, hu0⟩ fun y hy ↦ ?_
    obtain ⟨ε, hε, h⟩ := loc y hy.2
    obtain ⟨y', hy', hyu⟩ := mem_closure_iff_nhds.1 hy.1 _ (hct.tendsto y (Metric.ball_mem_nhds _ hε))
    rw [hu] at hyu ⊢
    have hyu' : ∀ᶠ z in 𝓝 ((y' : ℂ) * Complex.I), f z ∈ G.complexified := hyu
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hε) (h _ hy' hyu'.self_of_nhds ((hyu'.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz ↦ Subgroup.mem_sup_left hz))
  intro y hy
  have h := hsub hy
  rw [hu] at h
  exact h

end CoreLean.WilsonLoop
