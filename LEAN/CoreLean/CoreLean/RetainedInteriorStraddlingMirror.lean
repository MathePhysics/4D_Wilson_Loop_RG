import CoreLean.RetainedStraddlingRegularity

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
  intro z V₀ V hα₀ hαε hSmall hPlaq hα₁ b hb₁ hb₂
  let yLeft := levelPoint S (j + 1) y
  let yRight := levelPoint S (j + 1) (y + unit _ μ)
  have hBend : yRight = S.bend (j + 1) yLeft μ := by
    dsimp only [yRight, yLeft]
    rw [levelPoint_step S (Nat.succ_le_of_lt hj) y μ, SeqDom.bend]
    congr 1
    funext ν
    simp [SequenceIndex.step, Pi.single_apply]
  have hNear : dist yLeft yRight ≤ sp S.L S.k (j + 1) := by
    rw [hBend]
    exact S.dist_bend (j + 1) yLeft μ
  have hRM₄ : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRegion (x : Fin 4 → ℤ) (hx : Rg (hS S) (j + 1) μ 0 x) :
      S.ef (parentRegionSite S j y x) ∈ S.Ω j := by
    have hFar := (dist_triangle (S.ef (parentRegionSite S j y x)) yLeft yRight).trans
      (add_le_add (parentRegionSite_distance S hj μ y x hx) hNear)
    have hInside : dist (S.ef (parentRegionSite S j y x)) yRight ≤ 3 * sp S.L S.k (j + 1) := by
      linarith only [hFar, (Lattices.sp_pos (k := S.k) S.Lpos (j + 1)).le]
    exact S.layer_bonds_i_four hRM₄ (Nat.succ_le_of_lt hj) hIn hInside
  obtain ⟨hG₀, hP₀⟩ := retained_parent_box_regular_at_scale S hG U₀ hRegional hU₀
    hα₀ hαε hj y μ le_rfl hj.le hRegion
  obtain ⟨hG', hP'⟩ := retained_parent_box_regular_at_scale S hG U hRegional hU
    hα₀ hαε hj y μ le_rfl hj.le hRegion
  exact retained_interior_straddling_of_level_plaquettes_side false S U₀ U hLocal hRM hAx hData
    hj y μ hIn hOut hG₀ hG' hα₀ hSmall hPlaq hα₁
    (by simpa only [Nat.sub_self, pow_zero, mul_one] using hP₀)
    (by simpa only [Nat.sub_self, pow_zero, mul_one] using hP') b hb₁ hb₂

end

end CoreLean.RetainedStraddlingRegularity
