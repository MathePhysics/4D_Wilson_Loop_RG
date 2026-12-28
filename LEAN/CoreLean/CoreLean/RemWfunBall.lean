module

public import CoreLean.GD14
public import CoreLean.RAF32

@[expose] public section

/-! # `𝖶` is holomorphic on a ball of the `𝔤^c`-valued rows

`lem:remainder-local`(i), proof: "both sides are holomorphic for `g‖A‖_∞ < r_*` by `eq:fluctuation-remainder`". The
potential `𝖶(b) = ½⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + H₁b)`, `𝒜₁ = F₁(proj H₁b)`, is holomorphic at every `𝔤^c`-valued row field `b`
with `B_H‖b‖ < a₄`: then `‖H₁b‖ ≤ B_H‖b‖ < a₄` (the lift bound of the chart), so `F₁` is holomorphic at `proj H₁b`
(`RetainedFixedOneAnalytic`) and, near `b`, `𝒜₁` is a `𝔤^c`-valued form of norm at most `a₄` (the fixed point); hence
`𝒜₁ + H₁b` is `𝔤^c`-valued of norm less than `2a₄`, which is less than the radius of the potential, where `𝖵_π` is
holomorphic (`RetainedPotentialProperties`).
* `Wfun_analyticAt_small`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {Ω : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- **`𝖶` is holomorphic at a `𝔤^c`-valued row field `b` with `B_H‖b‖ < a₄`.** -/
theorem Wfun_analyticAt_small (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (hFA : RetainedFixedOneAnalytic d)
    (hPot : RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val))
    {b : Rows} (hb : ∀ c, b c ∈ G.lieC)
    (hbs : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b < a₄) :
    AnalyticAt ℂ (Wfun hG d) b := by
  -- the lift and its norm
  have hval : ∀ b' : Rows, (liftProj hG U b').val = retainedCriticalLiftOne hG U b' := fun b' =>
    piF1_univ_lieC hG (lift_lieC hG U b')
  have hLb : landauFieldNorm U (fun _ => 1) (liftProj hG U b).val < a₄ := by
    rw [hval]
    exact lt_of_le_of_lt (d.lift_bound b hb).2 hbs
  have hc : Continuous (fun b' : Rows => ‖retainedDivergenceFixedFieldEquiv hG U (liftProj hG U b')‖) :=
    continuous_norm.comp ((retainedDivergenceFixedFieldEquiv hG U).continuous.comp (liftProj hG U).continuous)
  have hev : ∀ᶠ b' in 𝓝 b, landauFieldNorm U (fun _ => 1) (liftProj hG U b').val < a₄ := by
    have h0 : ‖retainedDivergenceFixedFieldEquiv hG U (liftProj hG U b)‖ < a₄ := by
      rw [retainedDivergenceFixedFieldEquiv_norm hG U]; exact hLb
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with b' hb'
    rwa [retainedDivergenceFixedFieldEquiv_norm hG U] at hb'
  -- the first fixed point along `b`
  have hgA : AnalyticAt ℂ (fun b' : Rows => d.F₁ (liftProj hG U b')) b :=
    ((hFA _ hLb.le).1).comp ((liftProj hG U).analyticAt b)
  have hfix := (d.fixed _ hLb.le).2
  have hFmem : ∀ μ x, d.F₁ (liftProj hG U b) μ x ∈ G.lieC := (mem_lieForms hG).1 hfix.2.2.1
  have hFn : landauFieldNorm U (fun _ => 1) (d.F₁ (liftProj hG U b)) ≤ a₄ := hfix.2.2.2.1
  -- the argument of the potential
  have hsum : ∀ μ x, (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b) μ x ∈ G.lieC := fun μ x =>
    (G.lieCSubmodule hG).add_mem (hFmem μ x) (lift_lieC hG U b μ x)
  have hPval : (retainedLieProjection hG (d.F₁ (liftProj hG U b) +
      (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne (ΩD := Ω) hG U)) b)).val =
      d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b := piF1_univ_lieC hG hsum
  have hlt : landauValueNorm (fun _ => 1) (-1) (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b) <
      retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B := by
    have h1 : landauValueNorm (fun _ => 1) (-1) (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b) ≤
        landauFieldNorm U (fun _ => 1) (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b) := le_max_left _ _
    have h2 := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) (d.F₁ (liftProj hG U b))
      (retainedCriticalLiftOne hG U b)
    have h3 : landauFieldNorm U (fun _ => 1) (retainedCriticalLiftOne hG U b) < a₄ := by
      rw [← hval]; exact hLb
    have h4 := d.argument_small
    linarith only [h1, h2, h3, hFn, h4]
  have hball : retainedLieProjection hG (d.F₁ (liftProj hG U b) +
      (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne (ΩD := Ω) hG U)) b) ∈
      {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) <
        retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B} := by
    rw [Set.mem_setOf_eq, hPval]
    exact hlt
  have hPa : AnalyticAt ℂ (fun b' : Rows => retainedLieProjection hG (d.F₁ (liftProj hG U b') +
      (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne (ΩD := Ω) hG U)) b')) b :=
    ((retainedLieProjection hG).analyticAt _).comp
      (hgA.add ((LinearMap.toContinuousLinearMap (retainedCriticalLiftOne (ΩD := Ω) hG U)).analyticAt b))
  have hVa := (hPot.1 _ hball).comp_of_eq hPa rfl
  have hQa := bilinear_analyticAt (pairCLM S) (LinearMap.toContinuousLinearMap (GammaOp hG Ω U)) hgA
  -- near `b`, `𝒜₁ + H₁b'` is `𝔤^c`-valued, so the projection does not change it
  have hEq : (fun b' : Rows =>
      (1 / 2 : ℂ) * pairCLM S (d.F₁ (liftProj hG U b'))
        ((LinearMap.toContinuousLinearMap (GammaOp hG Ω U)) (d.F₁ (liftProj hG U b'))) +
      ((fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val) ∘
        (fun b' : Rows => retainedLieProjection hG (d.F₁ (liftProj hG U b') +
          (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne (ΩD := Ω) hG U)) b'))) b') =ᶠ[𝓝 b] Wfun hG d := by
    filter_upwards [hev] with b' hb'
    have hW' : ∀ μ x, d.F₁ (liftProj hG U b') μ x ∈ G.lieC := (mem_lieForms hG).1 ((d.fixed _ hb'.le).2).2.2.1
    have hs' : ∀ μ x, (d.F₁ (liftProj hG U b') + retainedCriticalLiftOne hG U b') μ x ∈ G.lieC := fun μ x =>
      (G.lieCSubmodule hG).add_mem (hW' μ x) (lift_lieC hG U b' μ x)
    have hv' : (retainedLieProjection hG (d.F₁ (liftProj hG U b') +
        (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne (ΩD := Ω) hG U)) b')).val =
        d.F₁ (liftProj hG U b') + retainedCriticalLiftOne hG U b' := piF1_univ_lieC hG hs'
    show (1 / 2 : ℂ) * pairCLM S (d.F₁ (liftProj hG U b'))
        ((LinearMap.toContinuousLinearMap (GammaOp hG Ω U)) (d.F₁ (liftProj hG U b'))) +
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D (retainedLieProjection hG (d.F₁ (liftProj hG U b') +
        (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne (ΩD := Ω) hG U)) b')).val = Wfun hG d b'
    rw [hv']
    simp only [pairCLM_apply, LinearMap.coe_toContinuousLinearMap', liftProj_apply, Wfun]
  exact (hQa.add hVa).congr hEq

end

end RetainedUnit
end CoreLean
