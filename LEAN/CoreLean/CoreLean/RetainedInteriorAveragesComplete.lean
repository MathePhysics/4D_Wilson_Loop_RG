import CoreLean.RetainedInteriorAverages
import CoreLean.RetainedInteriorStraddlingMirror

/-! The interior-averages lemma with common constants and both orientations. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedInteriorAverages

open Lattices SeqDom SequenceAverages RetainedGauge RetainedAxialSmallness
  RetainedInteriorStraddling RetainedRegionalRegularAverages RetainedStraddlingRegularity

variable {N : ℕ}

private theorem axial_smallness_weaken {G : GaugeGroup N} {h : ℕ} {c c' : ℝ}
    (hcc : c' ≤ c) (H : MeanAxialSmallnessAt G h c) :
    MeanAxialSmallnessAt G h c' := by
  intro n _ V₀ V y μ α₀ α₁
  dsimp only
  intro hn hV₀ hV hα₀ hSmall hP₀ hP hAx₁ hAx₂ hRel b hb hb'
  exact H V₀ V y μ α₀ α₁ hn hV₀ hV hα₀ (hSmall.trans hcc) hP₀ hP hAx₁ hAx₂ hRel b hb hb'

private theorem straddling_weaken {G : GaugeGroup N} {h : ℕ} {c c' ρ : ℝ}
    {exteriorRight : Bool} (hcc : c' ≤ c) (H : InteriorStraddlingSideAt exteriorRight G h c ρ) :
    InteriorStraddlingSideAt exteriorRight G h c' ρ := by
  intro n _ V₀ V y μ α₀ α₁
  dsimp only
  intro hn hV₀ hV hα₀ hSmall hPlaq hα₁ hP₀ hP hAx hBond hRel b hb hb'
  exact H V₀ V y μ α₀ α₁ hn hV₀ hV hα₀ (hSmall.trans hcc) hPlaq hα₁
    hP₀ hP hAx hBond hRel b hb hb'

/-- The interior-averages lemma with constants depending only on the gauge
group and the block factor. The same-parent stopping rule supplies the
one-block estimate without a lower bound on the domain block size. -/
theorem retained_interior_averages [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₂ cax ρG : ℝ, 0 < c₂ ∧ 0 < cax ∧ 0 < ρG ∧
      ∀ S : SeqDom, hS S = h → InteriorAveragesAt S hG c₂ cax ρG := by
  obtain ⟨ε, hε, hRegional⟩ := retained_regional_regular_averages G hGc h hh
  obtain ⟨cAx, hcAx, hAxSmall⟩ := retained_axial_smallness_mean G hGc h hh
  obtain ⟨cOne, hcOne, hOne⟩ := retained_axial_smallness_one_block G hGc h hh
  obtain ⟨cStr, ρG, hcStr, hρG, hStraddle⟩ := retained_interior_straddling_side G hGc h hh
  let L : ℝ := (2 * h + 1 : ℕ)
  let c₂ := ε / L ^ 2
  let cax := min cAx (min cOne cStr)
  have hL : 0 < L := by positivity
  refine ⟨c₂, cax, ρG, div_pos hε (by positivity), lt_min hcAx (lt_min hcOne hcStr), hρG, ?_⟩
  intro S hS'
  subst h
  intro U₀ U α₀ α₁ hRM hU₀ hU hAx hData hα₀ hα₁ hαc hPlaq hα₁bound hSmall
  have hL' : L = (S.L : ℝ) := by
    dsimp [L]
    rw [← L_eq]
  have hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    rw [← hL', mul_comm]
    exact (le_div_iff₀ (pow_pos hL 2)).1 hαc
  have hcOne' : cax ≤ cOne := (min_le_right _ _).trans (min_le_left _ _)
  have hcStr' : cax ≤ cStr := (min_le_right _ _).trans (min_le_right _ _)
  have hOneSmall : 2 * (S.L : ℝ) ^ 2 * α₀ ≤ cOne :=
    ((le_add_of_nonneg_right (by unfold interiorRadius; positivity)).trans hSmall).trans hcOne'
  have hSmall' : 2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax := by
    have h₁ : 0 ≤ 48 * Real.pi * (S.L : ℝ) * α₁ := by positivity
    have h₀ : 0 ≤ 5 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by positivity
    unfold interiorRadius at hSmall
    linarith only [h₁, h₀, hSmall]
  have hMirror : MirrorTerminal S U₀ U α₀ α₁ := by
    dsimp only [MirrorTerminal]
    intro j hj y μ hOut hIn x hx hx'
    exact retained_interior_straddling_mirror_from_regular S hG U₀ U hRegional
      (straddling_weaken hcStr' (hStraddle false)) hRM hAx hU₀ hU hData hj y μ hOut hIn
      hα₀ hαε hSmall' hPlaq hα₁bound ⟨x, μ, true⟩ hx hx'
  exact retained_interior_averages_from_mirror S hG U₀ U hRegional
    (axial_smallness_weaken (min_le_left _ _) hAxSmall) (hOne .mean)
    (straddling_weaken hcStr' (hStraddle true)) hU₀ hU hα₀ hα₁ hαε hOneSmall hSmall
    hPlaq hα₁bound hRM hAx hData hMirror

end CoreLean.RetainedInteriorAverages
