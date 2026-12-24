module

public import CoreLean.RetainedStraddlingRegularity

@[expose] public section

/-! The regular-field straddling bound when the left parent is exterior. -/

namespace CoreLean.RetainedStraddlingRegularity

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths BlockPaths RelativeAverage AxialReference BoxGeometry RetainedGauge RetainedAxialSmallness
  RetainedInteriorStraddling RetainedRegionalRegularAverages RetainedCloseTransports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The same straddling bound when the first parent is exterior and the second parent
lies in the next domain. The local gauge proof is shared between the two orderings. -/
theorem retained_interior_straddling_mirror_from_parent {G : GaugeGroup N}
    (S : SeqDom) (U₀ U : Cfg[S]) {cax ρG α₀ α₁ : ℝ}
    (hLocal : InteriorStraddlingSideAt false G (hS S) cax ρG)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hU₀ : ParentAveragingChart S G U₀ α₀) (hU : ParentAveragingChart S G U α₀)
    (hData : ∀ c : LBond S,
      ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (hOut : levelPoint S (j + 1) y ∉ S.Ω (j + 1))
    (hIn : levelPoint S (j + 1) (y + unit _ μ) ∈ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let V₀ := averaged S U₀ j
    let V := averaged S U j
    0 ≤ α₀ →
    2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
    ∀ b : Bond (nn (hS S) S.mT S.k j),
      b.site ∈ block z (hS S) → b.plus ∈ block (nextCentre z (hS S) μ) (hS S) →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * (S.L : ℝ)) * α₁ + 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
  intro z V₀ V hα₀ hSmall hPlaq hα₁ b hb₁ hb₂
  obtain ⟨_, hG₀, hP₀⟩ := hU₀.endpoints hj y μ (Or.inr hIn)
  obtain ⟨_, hG', hP'⟩ := hU.endpoints hj y μ (Or.inr hIn)
  exact retained_interior_straddling_of_level_plaquettes_side false S U₀ U hLocal hRM hAx hData
    hj y μ hIn hOut hG₀ hG' hα₀ hSmall hPlaq hα₁ hP₀ hP' b hb₁ hb₂

/-- The exterior-first estimate under the whole-torus regularity hypotheses. -/
theorem retained_interior_straddling_mirror_from_regular {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U₀ U : Cfg[S]) {ε cax ρG α₀ α₁ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hLocal : InteriorStraddlingSideAt false G (hS S) cax ρG)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hU₀ : RegularField S hG U₀ α₀) (hU : RegularField S hG U α₀)
    (hData : ∀ c : LBond S,
      ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (hOut : levelPoint S (j + 1) y ∉ S.Ω (j + 1))
    (hIn : levelPoint S (j + 1) (y + unit _ μ) ∈ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let V₀ := averaged S U₀ j
    let V := averaged S U j
    0 ≤ α₀ → (S.L : ℝ) ^ 2 * α₀ ≤ ε →
    2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
    ∀ b : Bond (nn (hS S) S.mT S.k j),
      b.site ∈ block z (hS S) → b.plus ∈ block (nextCentre z (hS S) μ) (hS S) →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * (S.L : ℝ)) * α₁ + 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
  intro z V₀ V hα₀ hαε
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM := by omega
  exact retained_interior_straddling_mirror_from_parent S U₀ U hLocal hRM hAx
    (ParentAveragingChart.ofRegular S hG U₀ hRegional hU₀ hα₀ hαε hRM₄)
    (ParentAveragingChart.ofRegular S hG U hRegional hU hα₀ hαε hRM₄) hData hj y μ hOut hIn hα₀

end

end CoreLean.RetainedStraddlingRegularity
