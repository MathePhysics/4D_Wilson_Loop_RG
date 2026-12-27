module

public import CoreLean.WilsonLoop.Core.HessianContinuous
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.StepWeights

/-!
# Continuity of the mean transports and of the gauge-fixing function

The mean transport `m({𝐔(Γ)}_{Γ ∈ 𝐆(y, x)})` of `def:group-mean` is continuous on the domain of the
mean (Core, `lem:group-mean`; `Scales.continuousOn_meanTrans`), which is closed.  So a family of
gauge fields `x ↦ V(x)` continuous at `x₀` whose members lie in the domain of the mean at a point
`z` for every `x` near `x₀` has continuous transports `V(x)(y, x)` of the rule `m` at `x₀`, and so
has the gauge-fixing function `𝐆(𝖯, V(x))` of `eq:gauge-fixing-function` if the members lie in the
domain of the mean at every point which it reads.  The membership is asked at each `x` near `x₀`,
not only at `x₀`: on the boundary of the domain the rule `m` jumps to the axial transport.

## Main statements

* `TransportRule.continuousAt_meanOfRadius_transport`, `TransportRule.continuousAt_mean_transport`:
  the transports of the rule `m` along a continuous family in the domain of the mean.
* `TransportRule.continuousAt_gaugeFixingFunction_meanOfRadius`,
  `TransportRule.continuousAt_gaugeFixingFunction_mean`: the gauge-fixing function of the rule
  `m` along such a family.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:group-mean`, `lem:group-mean`,
  `def:transports`, `eq:gauge-fixing-function`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace TransportRule

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {S : Scales} {ρ : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
  {X : Type*} [TopologicalSpace X] {V : X → GField G (S.cellNum n)} {x₀ : X}

/-- **The transports of the rule `m` are continuous along a continuous family in the domain of the
mean** (Core, `lem:group-mean`): if `x ↦ V(x)` is continuous at `x₀` and `V(x)` lies in the
domain of the mean of the radius `ρ` at `z` for every `x` near `x₀`, the transport `V(x)(y, z)` of
`meanOfRadius` is continuous at `x₀` (`Scales.continuousOn_meanTrans`). -/
theorem continuousAt_meanOfRadius_transport (hρ : G.IsMeanRadius ρ) {z : Site (S.cellNum n)}
    (hV : ContinuousAt V x₀) (hm : ∀ᶠ x in 𝓝 x₀, S.MeanDomain hn ρ (V x).toConfig z) :
    ContinuousAt (fun x ↦ ((meanOfRadius S hρ).transport n hn (V x) z : GLN)) x₀ := by
  have hc : ContinuousAt (fun x ↦ S.meanTrans hn (V x).toConfig z) x₀ := by
    have h := (S.continuousOn_meanTrans hn hρ.le_inv_1024 z).continuousWithinAt hm.self_of_nhds
    exact h.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨GField.continuous_toConfig.continuousAt.comp hV, hm⟩)
  refine hc.congr (hm.mono fun x hx ↦ ?_)
  exact (meanOfRadius_transport_of_meanDomain hρ hn hx).symm

/-- **The transports of the rule `m` of the Core are continuous along a continuous family in the
domain of the mean** of the radius `ϱ_m` (`continuousAt_meanOfRadius_transport`). -/
theorem continuousAt_mean_transport {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    {z : Site (S.cellNum n)} (hV : ContinuousAt V x₀)
    (hm : ∀ᶠ x in 𝓝 x₀, S.MeanDomain hn (GaugeGroup.meanRadiusOf r) (V x).toConfig z) :
    ContinuousAt (fun x ↦ ((mean S hr hG).transport n hn (V x) z : GLN)) x₀ :=
  continuousAt_meanOfRadius_transport (hr.isMeanRadius hG) hV hm

/-- **The gauge-fixing function of the rule `m` is continuous along a continuous family in the
domain of the mean** (Core, `eq:gauge-fixing-function` with `lem:group-mean`): if `V(x)` lies in
the domain of the mean of the radius `ρ` at every point of `𝖯` off the centres, for every `x`
near `x₀`, then `𝐆(𝖯, V(x))` is continuous at `x₀`. -/
theorem continuousAt_gaugeFixingFunction_meanOfRadius (hρ : G.IsMeanRadius ρ)
    {P : Finset (S.cells (n + 1) hn).Idx} (hV : ContinuousAt V x₀)
    (hm : ∀ z ∈ S.offCentrePoints n hn P,
      ∀ᶠ x in 𝓝 x₀, S.MeanDomain hn ρ (V x).toConfig z) :
    ContinuousAt (fun x ↦ (meanOfRadius S hρ).gaugeFixingFunction n hn P (V x)) x₀ := by
  unfold gaugeFixingFunction
  refine tendsto_finsetSum _ fun z hz ↦ ?_
  have h := continuousAt_meanOfRadius_transport hρ hV (hm z hz)
  exact continuousAt_const.sub (Complex.continuous_re.continuousAt.comp
    ((continuous_ntr.comp Units.continuous_val).continuousAt.comp h))

/-- **The gauge-fixing function of the rule `m` of the Core is continuous along a continuous
family in the domain of the mean** of the radius `ϱ_m`
(`continuousAt_gaugeFixingFunction_meanOfRadius`). -/
theorem continuousAt_gaugeFixingFunction_mean {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    {P : Finset (S.cells (n + 1) hn).Idx} (hV : ContinuousAt V x₀)
    (hm : ∀ z ∈ S.offCentrePoints n hn P,
      ∀ᶠ x in 𝓝 x₀, S.MeanDomain hn (GaugeGroup.meanRadiusOf r) (V x).toConfig z) :
    ContinuousAt (fun x ↦ (mean S hr hG).gaugeFixingFunction n hn P (V x)) x₀ :=
  continuousAt_gaugeFixingFunction_meanOfRadius (hr.isMeanRadius hG) hV hm

end TransportRule

end WilsonLoop

end CoreLean
