module

public import CoreLean.RAF18
public import CoreLean.RAF11a
public import CoreLean.RetainedCriticalZero

@[expose] public section

/-! # `prop:action-fluctuation`, RAF19: the first fixed point vanishes to the second order

Proof of `prop:action-fluctuation`, *the order of `𝖶`*: "At `𝔄 = 0` the map `Φ₁` … is `A ↦ −𝔊J − 𝔊𝖭_π(A)`, and `𝔊J = 0`
…; since `𝖭_π(0) = 0`, `𝒜₁(0) = 0`. The equation `𝒜₁ = −𝔊𝖭_π(𝒜₁ + 𝔄)`, in which `𝖭_π` vanishes to the second order,
then shows … that the homogeneous parts of the orders `0` and `1` of `𝒜₁` vanish". Here `𝒜₁(A) = d.F₁ A`:
`d.F₁ 0 = 0` by the uniqueness of the fixed point (`Φ₁(0) = 0`), and `(d.F₁)'(0) = 0` by differentiating the fixed-point
equation `d.F₁ B = −𝔊∇𝖵_π(proj d.F₁ B + B)`, valid near `0` (`RetainedFixedOneAnalytic`), since `(∇𝖵_π)'(0) = 0`.
* `fixedOne_zero`, `fixedOne_eq_near_zero`, `fixedOne_fderiv_zero`. -/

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
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- **`𝒜₁(0) = 0`.** -/
theorem fixedOne_zero (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (ha : 0 ≤ a₄)
    (hGJ : retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) = 0)
    (hN : retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val) 0 = 0) :
    d.F₁ 0 = 0 := by
  have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U, ContinuousLinearEquiv.map_zero, norm_zero]
  have hBall := (d.fixed (0 : Lie[hG]) (hn.trans_le ha)).2
  have hFix : retainedDivergenceFixedMapOne hG Ω U (current (aC S) hG U) d.D 0 0 = 0 := by
    unfold retainedDivergenceFixedMapOne
    simp only [add_zero]
    rw [hN, map_zero, hGJ, neg_zero, sub_zero]
  exact (hBall.2.2.2.2.1 (0 : Lie[hG]) (hn.trans_le ha) hFix).symm

/-- **The equation of the first fixed point near `0`**: `d.F₁ B = −𝔊∇𝖵_π(proj d.F₁ B + B)`. -/
theorem fixedOne_eq_near_zero (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (ha : 0 ≤ a₄) (hFA : RetainedFixedOneAnalytic d)
    (hGJ : retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) = 0) :
    ∀ᶠ B in 𝓝 (0 : Lie[hG]), d.F₁ B = -retainedFluctuationCovariance hG Ω U (current (aC S) hG U)
      (retainedPotentialGradient hG
        (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)
        (retainedLieProjection hG (d.F₁ B) + B)) := by
  have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U, ContinuousLinearEquiv.map_zero, norm_zero]
  filter_upwards [(hFA 0 (hn.trans_le ha)).2] with B hB
  have h1 : retainedDivergenceFixedMapOne hG Ω U (current (aC S) hG U) d.D B (retainedLieProjection hG (d.F₁ B)) =
      -retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) -
        retainedFluctuationCovariance hG Ω U (current (aC S) hG U)
          (retainedPotentialGradient hG
            (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)
            (retainedLieProjection hG (d.F₁ B) + B)) := rfl
  have h2 := h1.symm.trans hB
  rw [hGJ, neg_zero, zero_sub] at h2
  exact h2.symm

/-- **`𝒜₁'(0) = 0`.** -/
theorem fixedOne_fderiv_zero (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (ha : 0 ≤ a₄) (hFA : RetainedFixedOneAnalytic d)
    (hGJ : retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) = 0)
    (hN0 : retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val) 0 = 0)
    (hNan : AnalyticAt ℂ (retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)) 0)
    (hN1 : fderiv ℂ (retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)) 0 = 0) :
    fderiv ℂ d.F₁ 0 = 0 := by
  have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U, ContinuousLinearEquiv.map_zero, norm_zero]
  have hEq : d.F₁ =ᶠ[𝓝 (0 : Lie[hG])] fun B => -retainedFluctuationCovariance hG Ω U (current (aC S) hG U)
      (retainedPotentialGradient hG
        (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)
        (retainedLieProjection hG (d.F₁ B) + B)) :=
    fixedOne_eq_near_zero hG d ha hFA hGJ
  rw [hEq.fderiv_eq]
  have hF0 := fixedOne_zero hG d ha hGJ hN0
  have hF1 : HasFDerivAt d.F₁ (fderiv ℂ d.F₁ 0) 0 :=
    ((hFA 0 (hn.trans_le ha)).1.differentiableAt).hasFDerivAt
  have hin : HasFDerivAt (fun B : Lie[hG] => retainedLieProjection hG (d.F₁ B) + B)
      ((retainedLieProjection hG).comp (fderiv ℂ d.F₁ 0) + ContinuousLinearMap.id ℂ _) 0 :=
    ((retainedLieProjection hG).hasFDerivAt.comp 0 hF1).add (hasFDerivAt_id 0)
  have hp : retainedLieProjection hG (d.F₁ 0) + 0 = 0 := by rw [hF0, map_zero, add_zero]
  have hNd : HasFDerivAt (retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val))
      (0 : Lie[hG] →L[ℂ] Forms) (retainedLieProjection hG (d.F₁ 0) + 0) := by
    rw [hp, ← hN1]
    exact hNan.differentiableAt.hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun B : Lie[hG] => retainedLieProjection hG (d.F₁ B) + B) (0 : Lie[hG]) hNd hin
  have hG' := (LinearMap.toContinuousLinearMap
    (retainedFluctuationCovariance hG Ω U (current (aC S) hG U))).hasFDerivAt.comp (0 : Lie[hG]) hcomp
  have hneg := hG'.neg
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, neg_zero] at hneg
  exact hneg.fderiv

end

end CoreLean.WalkLocal
