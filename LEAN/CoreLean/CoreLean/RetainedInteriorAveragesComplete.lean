module

public import CoreLean.RetainedInteriorAverages
public import CoreLean.RetainedInteriorStraddlingMirror

@[expose] public section

/-! The interior-averages lemma with common constants and both orientations. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedInteriorAverages

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialSmallness
  RetainedInteriorStraddling RetainedRegionalRegularAverages RetainedStraddlingRegularity

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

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

/-- Uniform thresholds for the interior relative averages, with both
orientations evaluated through the regional parent observations. -/
theorem retained_interior_averages_data [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε c₂ cax ρG : ℝ, 0 < c₂ ∧ 0 < cax ∧ 0 < ρG ∧
      RegionalAveragesAt G h ε ∧
      c₂ * ((2 * h + 1 : ℕ) : ℝ)^2 ≤ ε ∧
      ∀ (S : SeqDom), hS S = h → ∀ (U₀ U : Config N (SequenceAverages.N0 S)) (α₀ α₁ : ℝ),
        5 * S.L ≤ S.R * S.L^S.mM →
        ParentAveragingChart S G U₀ α₀ → ParentAveragingChart S G U α₀ →
        InAxialGauge S .mean U₀ U →
        (∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ α₁) →
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c₂ →
        2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ)^2) →
        α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
        2 * (S.L : ℝ)^2 * α₀ + interiorRadius S N α₀ α₁ ≤ cax →
        InteriorAveragesData S U₀ U α₀ α₁ := by
  obtain ⟨ε, hε, hRegional⟩ := retained_regional_regular_averages G hGc h hh
  obtain ⟨cAx, hcAx, hAxSmall⟩ := retained_axial_smallness_mean G hGc h hh
  obtain ⟨cOne, hcOne, hOne⟩ := retained_axial_smallness_one_block G hGc h hh
  obtain ⟨cStr, ρG, hcStr, hρG, hStraddle⟩ := retained_interior_straddling_side G hGc h hh
  let L : ℝ := (2 * h + 1 : ℕ)
  let c₂ := ε / L ^ 2
  let cax := min cAx (min cOne cStr)
  have hL : 0 < L := by positivity
  refine ⟨ε,c₂,cax,ρG,div_pos hε (by positivity),lt_min hcAx (lt_min hcOne hcStr),hρG,hRegional,?_,?_⟩
  · change (ε / L^2) * L^2 ≤ ε
    exact (div_mul_cancel₀ ε (pow_ne_zero 2 hL.ne')).le
  intro S hS'
  subst h
  intro U₀ U α₀ α₁ hRM hU₀ hU hAx hData hα₀ hα₁ _ hPlaq hα₁bound hSmall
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
    exact retained_interior_straddling_mirror_from_parent S U₀ U
      (straddling_weaken hcStr' (hStraddle false)) hRM hAx hU₀ hU hData hj y μ hOut hIn
      hα₀ hSmall' hPlaq hα₁bound ⟨x, μ, true⟩ hx hx'
  exact retained_interior_data_from_parent S U₀ U
    (axial_smallness_weaken (min_le_left _ _) hAxSmall) (hOne .mean)
    (straddling_weaken hcStr' (hStraddle true)) hU₀ hU hα₀ hα₁ hOneSmall hSmall
    hPlaq hα₁bound hRM hAx hData hMirror

/-- The interior-averages lemma with the same thresholds on the whole torus. -/
theorem retained_interior_averages [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₂ cax ρG : ℝ, 0 < c₂ ∧ 0 < cax ∧ 0 < ρG ∧
      ∀ S : SeqDom, hS S = h → InteriorAveragesAt S hG c₂ cax ρG := by
  obtain ⟨ε,c₂,cax,ρG,hc₂,hcax,hρG,hRegional,hε,hInterior⟩ :=
    retained_interior_averages_data G hGc h hh
  refine ⟨c₂,cax,ρG,hc₂,hcax,hρG,?_⟩
  intro S hS'
  intro U₀ U α₀ α₁ hRM hU₀ hU hAx hData hα₀ hα₁ hαc hPlaq hα₁bound hSmall
  have hL : S.L = 2*h+1 := by rw [L_eq S,hS']
  have hBound : (S.L : ℝ)^2 * α₀ ≤ ε := by
    rw [mul_comm,hL]
    exact (mul_le_mul_of_nonneg_right hαc (sq_nonneg _)).trans hε
  have hRM₄ : 4*S.L ≤ S.R*S.L^S.mM := by omega
  have hParent₀ := ParentAveragingChart.ofRegular S hG U₀ (hS'.symm ▸ hRegional) hU₀ hα₀ hBound hRM₄
  have hParent := ParentAveragingChart.ofRegular S hG U (hS'.symm ▸ hRegional) hU hα₀ hBound hRM₄
  have H := hInterior S hS' U₀ U α₀ α₁ hRM hParent₀ hParent hAx hData hα₀ hα₁ hαc hPlaq hα₁bound hSmall
  exact H.torus S hG U₀ U hParent₀ hParent hU₀ hU hAx

end CoreLean.RetainedInteriorAverages
