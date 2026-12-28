module

public import CoreLean.RAF20

@[expose] public section

/-! # `prop:action-fluctuation`, RAF21: `𝖶` is holomorphic and vanishes to the third order

For the chart `d` of `thm:critical` at a critical `U` (`𝔊J = 0`), with the properties of `𝖵_π` (`prop:potential`) and the
analyticity of the first fixed point (RAF11a): the function `𝖶(b) = ½⟨𝒜₁(b), Γ𝒜₁(b)⟩ + 𝖵_π(𝒜₁(b) + 𝔄(b))`,
`𝔄(b) = H₁b`, `𝒜₁(b) = 𝒜₁(proj 𝔄(b))`, is analytic at `0` and vanishes to the third order there. Near `0` it agrees with
`½⟨𝒜₁, Γ𝒜₁⟩ + f(proj(𝒜₁ + 𝔄))` (`f = 𝖵_π` on the `𝔤^c`-valued forms; `𝒜₁ + 𝔄` takes values in `𝔤^c` on the ball of the
fixed point), to which `bilinear_cubic`, `cubic_comp` and `cubic_add` apply. The pairing and `Γ` enter as continuous
bilinear and linear maps `Bc`, `Γc`.
* `piF1_univ_lieC`, `bilinear_analyticAt`, `fixedLift_facts`, `potential_part_eq`, `fluctuation_potential_order`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "LiftL[" hG "," U "]" => (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne hG U))

/-- `b ↦ proj H₁b`, the argument of the first fixed point in `𝖶`. -/
def liftProj (hG : G.LieInput) (U : Cfg) : Rows →L[ℂ] Lie[hG] :=
  (retainedLieProjection hG).comp (LinearMap.toContinuousLinearMap (retainedCriticalLiftOne hG U))

omit [NeZero N] in
/-- The projection onto `𝔤^c` fixes the `𝔤^c`-valued forms. -/
theorem piF1_univ_lieC (hG : G.LieInput) {X : Forms} (hX : ∀ μ x, X μ x ∈ G.lieC) :
    piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S))) X = X := by
  funext μ x
  unfold piF1
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Set.indicator_of_mem (show x ∈ bondsOf (Set.univ : Set (Site (SequenceAverages.N0 S))) μ from
    ⟨Set.mem_univ _, Set.mem_univ _⟩)]
  exact RelativeAverage.piProj_self hG (hX μ x)

/-- A quadratic form along an analytic map is analytic. -/
theorem bilinear_analyticAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (Bc : F →L[ℂ] F →L[ℂ] ℂ) (Γc : F →L[ℂ] F) {g : E → F} {x : E} (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun b => (1 / 2 : ℂ) * Bc (g b) (Γc (g b))) x := by
  have h1 : AnalyticAt ℂ (fun b => (g b, Γc (g b))) x := hg.prod ((Γc.analyticAt _).comp hg)
  have h2 : AnalyticAt ℂ (fun p : F × F => Bc p.1 p.2) (g x, Γc (g x)) := Bc.analyticAt_bilinear _
  exact analyticAt_const.mul (h2.comp_of_eq h1 rfl)

/-- `𝒜₁(b) = 𝒜₁(proj H₁b)` is analytic at `0`, vanishes there, and has derivative `0` there. -/
theorem fixedLift_facts (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (ha : 0 ≤ a₄) (hFA : RetainedFixedOneAnalytic d)
    (hGJ : retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) = 0)
    (hN0 : retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val) 0 = 0)
    (hNan : AnalyticAt ℂ (retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)) 0)
    (hN1 : fderiv ℂ (retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)) 0 = 0) :
    AnalyticAt ℂ (fun b : Rows => d.F₁ (liftProj hG U b)) 0 ∧ d.F₁ (liftProj hG U (0 : Rows)) = 0 ∧
      fderiv ℂ (fun b : Rows => d.F₁ (liftProj hG U b)) 0 = 0 := by
  have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U, ContinuousLinearEquiv.map_zero, norm_zero]
  have hL0 : liftProj hG U (0 : Rows) = 0 := map_zero _
  have hFan := (hFA 0 (hn.trans_le ha)).1
  have hF0 := fixedOne_zero hG d ha hGJ hN0
  refine ⟨hFan.comp_of_eq ((liftProj hG U).analyticAt 0) hL0, by rw [hL0, hF0], ?_⟩
  have hF1 : HasFDerivAt d.F₁ (fderiv ℂ d.F₁ (liftProj hG U (0 : Rows))) (liftProj hG U (0 : Rows)) := by
    rw [hL0]; exact hFan.differentiableAt.hasFDerivAt
  have hc := hF1.comp (0 : Rows) (liftProj hG U).hasFDerivAt
  rw [hL0, fixedOne_fderiv_zero hG d ha hFA hGJ hN0 hNan hN1, ContinuousLinearMap.zero_comp] at hc
  exact hc.fderiv

/-- Near `0`, `𝖵_π(𝒜₁ + 𝔄) = f(proj(𝒜₁ + 𝔄))`. -/
theorem potential_part_eq (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (ha : 0 < a₄) :
    (fun b : Rows => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
        (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) =ᶠ[𝓝 0]
      fun b => (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)
        (retainedLieProjection hG (d.F₁ (liftProj hG U b) + LiftL[hG, U] b)) := by
  have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U, ContinuousLinearEquiv.map_zero, norm_zero]
  have hc : ContinuousAt (fun b : Rows => ‖retainedDivergenceFixedFieldEquiv hG U (liftProj hG U b)‖) 0 :=
    (continuous_norm.comp ((retainedDivergenceFixedFieldEquiv hG U).continuous.comp
      (liftProj hG U).continuous)).continuousAt
  have h0 : ‖retainedDivergenceFixedFieldEquiv hG U (liftProj hG U (0 : Rows))‖ < a₄ := by
    rw [map_zero, retainedDivergenceFixedFieldEquiv_norm hG U, hn]; exact ha
  filter_upwards [hc.eventually (gt_mem_nhds h0)] with b hb
  rw [retainedDivergenceFixedFieldEquiv_norm hG U] at hb
  have hW : ∀ μ x, d.F₁ (liftProj hG U b) μ x ∈ G.lieC := (mem_lieForms hG).1 ((d.fixed _ hb.le).2).2.2.1
  have hL := lift_lieC hG U b
  have hsum : ∀ μ x, (d.F₁ (liftProj hG U b) + LiftL[hG, U] b) μ x ∈ G.lieC := fun μ x =>
    (G.lieCSubmodule hG).add_mem (hW μ x) (hL μ x)
  have hval : (retainedLieProjection hG (d.F₁ (liftProj hG U b) + LiftL[hG, U] b)).val =
      d.F₁ (liftProj hG U b) + LiftL[hG, U] b := piF1_univ_lieC hG hsum
  show _ = retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
    (retainedLieProjection hG (d.F₁ (liftProj hG U b) + LiftL[hG, U] b)).val
  rw [hval]
  rfl

/-- **`𝖶` is holomorphic at `0` and vanishes to the third order.** -/
theorem fluctuation_potential_order (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ r : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (ha : 0 < a₄) (hFA : RetainedFixedOneAnalytic d)
    (hGJ : retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) = 0)
    (hPot : RetainedPotentialProperties hG r
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val))
    (h0r : (0 : Lie[hG]) ∈ {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) < r})
    (Bc : Forms →L[ℂ] Forms →L[ℂ] ℂ) (Γc : Forms →L[ℂ] Forms) :
    AnalyticAt ℂ (fun b : Rows =>
      (1 / 2 : ℂ) * Bc (d.F₁ (liftProj hG U b)) (Γc (d.F₁ (liftProj hG U b))) +
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
        (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) 0 ∧
    RetainedPotentialCubic (fun b : Rows =>
      (1 / 2 : ℂ) * Bc (d.F₁ (liftProj hG U b)) (Γc (d.F₁ (liftProj hG U b))) +
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
        (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) := by
  obtain ⟨hgA, hg0, hg1⟩ := fixedLift_facts hG d ha.le hFA hGJ hPot.2.2.2.1 (hPot.2.1 0 h0r) hPot.2.2.2.2.1
  have hQ := bilinear_cubic Bc Γc hgA.contDiffAt hg0 hg1
  have hQa := bilinear_analyticAt Bc Γc hgA
  have hP0 : retainedLieProjection hG (d.F₁ (liftProj hG U (0 : Rows)) + LiftL[hG, U] (0 : Rows)) = 0 := by
    rw [hg0, map_zero, add_zero, map_zero]
  have hPa : AnalyticAt ℂ (fun b : Rows => retainedLieProjection hG (d.F₁ (liftProj hG U b) + LiftL[hG, U] b)) 0 :=
    ((retainedLieProjection hG).analyticAt _).comp (hgA.add ((LiftL[hG, U]).analyticAt 0))
  have hfa : AnalyticAt ℂ (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val) 0 :=
    hPot.1 0 h0r
  have hV := cubic_comp hP0 hfa.contDiffAt hPa.contDiffAt hPot.2.2.1.1 hPot.2.2.1.2.1
    (fun u v => by rw [hPot.2.2.1.2.2]; simp)
  have hVa := hfa.comp_of_eq hPa hP0
  have hEq : (fun b : Rows =>
      (1 / 2 : ℂ) * Bc (d.F₁ (liftProj hG U b)) (Γc (d.F₁ (liftProj hG U b))) +
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D
        (d.F₁ (liftProj hG U b) + retainedCriticalLiftOne hG U b)) =ᶠ[𝓝 0] fun b =>
      (1 / 2 : ℂ) * Bc (d.F₁ (liftProj hG U b)) (Γc (d.F₁ (liftProj hG U b))) +
      ((fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val) ∘
        (fun b : Rows => retainedLieProjection hG (d.F₁ (liftProj hG U b) + LiftL[hG, U] b))) b := by
    filter_upwards [potential_part_eq hG d ha] with b hb
    exact congrArg (HAdd.hAdd _) hb
  refine ⟨(hQa.add hVa).congr hEq.symm, cubic_congr hEq ?_⟩
  exact cubic_add (f₁ := fun b : Rows =>
      (1 / 2 : ℂ) * Bc (d.F₁ (liftProj hG U b)) (Γc (d.F₁ (liftProj hG U b))))
    hQa.contDiffAt hVa.contDiffAt hQ hV

end

end CoreLean.WalkLocal
