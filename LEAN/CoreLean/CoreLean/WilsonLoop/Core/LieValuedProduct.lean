module

public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic

/-!
# Values in the complexified Lie algebra near a segment in a product

Core, `prop:chain-membership`(iii), `prop:parameter-field`: the fields of a chain are holomorphic in the parameters and along the family of pairs together. At the members of the segment from `-i` to `i` and at all parameters near a point they have values in `𝔤^c`, hence also at all members near the segment.

* `eventually_mem_lieC_prod`: **a holomorphic function of `(s, z)` with values in `𝔤^c` at the `z` of the segment**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **A holomorphic function of `(s, z)` with values in `𝔤^c` at the `z` of the segment** from `-i` to `i`, for all `s` near `s₀`, has them near `(s₀, yi)`: for fixed `s` the component transversal to `𝔤^c` is holomorphic in `z` on a disc about `yi` whose radius does not depend on `s`, and it vanishes near `yi`. -/
theorem eventually_mem_lieC_prod {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] (hG : G.LieInput) {f : 𝓔 × ℂ → Matrix (Fin N) (Fin N) ℂ} {s₀ : 𝓔} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hf : AnalyticAt ℂ f (s₀, (y : ℂ) * Complex.I))
    (h : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (-1 : ℝ) 1, f (s, (t : ℂ) * Complex.I) ∈ G.lieC) : ∀ᶠ q in 𝓝 (s₀, (y : ℂ) * Complex.I), f q ∈ G.lieC := by
  obtain ⟨q, hq⟩ : ∃ q : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ), IsCompl (GaugeGroup.lieCSubmodule hG) q := (GaugeGroup.lieCSubmodule hG).exists_isCompl
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin N) (Fin N) ℂ →L[ℂ] q, ∀ X, p X = 0 ↔ X ∈ G.lieC := by
    refine ⟨LinearMap.toContinuousLinearMap (Submodule.projectionOnto q (GaugeGroup.lieCSubmodule hG) hq.symm), fun X ↦ ?_⟩
    rw [LinearMap.coe_toContinuousLinearMap', ← LinearMap.mem_ker, Submodule.ker_projectionOnto]
    exact Iff.rfl
  obtain ⟨U, hU, V, hV, hUV⟩ : ∃ U ∈ 𝓝 s₀, ∃ V ∈ 𝓝 ((y : ℂ) * Complex.I), U ×ˢ V ⊆ {q : 𝓔 × ℂ | AnalyticAt ℂ f q} := mem_nhds_prod_iff.1 hf.eventually_analyticAt
  obtain ⟨r, hr, hrV⟩ : ∃ r > 0, Metric.ball ((y : ℂ) * Complex.I) r ⊆ V := Metric.mem_nhds_iff.1 hV
  have hmem : (y : ℂ) * Complex.I ∈ Metric.ball ((y : ℂ) * Complex.I) r := Metric.mem_ball_self hr
  rw [nhds_prod_eq]
  refine ((Filter.Eventually.and hU h).prod_mk (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) hr)).mono fun e he ↦ ?_
  obtain ⟨⟨hs, hseg⟩, hz⟩ : (e.1 ∈ U ∧ ∀ t ∈ Icc (-1 : ℝ) 1, f (e.1, (t : ℂ) * Complex.I) ∈ G.lieC) ∧ e.2 ∈ Metric.ball ((y : ℂ) * Complex.I) r := he
  have hslice : ∀ z ∈ Metric.ball ((y : ℂ) * Complex.I) r, AnalyticAt ℂ (fun w : ℂ ↦ f (e.1, w)) z := fun z hz' ↦
    AnalyticAt.fun_comp_of_eq (g := f) (f := fun w : ℂ ↦ (e.1, w)) (x := z) (hUV (mk_mem_prod hs (hrV hz'))) (analyticAt_const.prod analyticAt_id) rfl
  have hp₁ : AnalyticOnNhd ℂ (fun w : ℂ ↦ p (f (e.1, w))) (Metric.ball ((y : ℂ) * Complex.I) r) := fun z hz' ↦
    AnalyticAt.fun_comp_of_eq (g := p) (f := fun w : ℂ ↦ f (e.1, w)) (x := z) (p.analyticAt _) (hslice z hz') rfl
  have hp₂ : (fun w : ℂ ↦ p (f (e.1, w))) =ᶠ[𝓝 ((y : ℂ) * Complex.I)] 0 :=
    (eventually_mem_lieC (f := fun w : ℂ ↦ f (e.1, w)) hG hy (hslice _ hmem) hseg).mono fun w hw ↦ (hp _).2 hw
  exact (hp _).1 (hp₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hmem hp₂ hz)

end CoreLean.WilsonLoop

end
