module

public import CoreLean.WilsonLoop.Core.GaugeFieldCones

/-!
# The domains of the averages at small complex moves

The averages of a small complex move `e^{ia₀X}F` of a gauge field `F` with small plaquettes on a
support are in the domain of the mean below the bonds of the layers (Core, `lem:chart-domain`).  So
the covariance of the operators under a complex gauge transformation `u` holds if the configuration
and its transform by `u` are both such moves, without a bound of `u` (Core, `lem:complex-minimisers`).

## Main statements

* `CoreLean.RetainedVariational.exists_qGood1_of_move`: the domain of the averages.
* `CoreLean.RetainedVariational.chartBoth_goodBoth_of_qGood1`: the two conditions of the covariance.

## References

* Core `lem:complex-minimisers`, `def:gauged-move`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths PairConcrete
  BlockPaths RetainedGauge RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The averages of a small complex move of a gauge field with small plaquettes on a support** are
in the domain of the mean below each bond of the scale `j` with an end in `Ω_j`.  The configuration
`V` is the move on the bonds of the support `W`, and arbitrary on the others. -/
theorem exists_qGood1_of_move [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → 2 ≤ S.mT →
      ∀ W : Set (Site (SequenceAverages.N0 S)), SupportCollar S W → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ F : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G F →
      ∀ α s : ℝ, 0 ≤ α → 0 < s → (S.L : ℝ) ^ 2 * α ≤ c → (S.L : ℝ) * s ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω i ∩ W) μ ν x →
        hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k i) ^ 2) →
      ∀ X : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ W → x + unit _ μ ∈ W → X μ x ∈ G.lieC) →
      (∀ i μ x, x ∈ S.ef ⁻¹' S.Ω i ∩ W → x + unit _ μ ∈ S.ef ⁻¹' S.Ω i ∩ W →
        sp S.L S.k i * ‖X μ x‖ ≤ s) →
      ∀ V : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ W → x + unit _ μ ∈ W → V μ x = expU ((Complex.I * aC S) • X μ x) * F μ x) →
      ∀ j ≤ S.k, ∀ (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4),
        (levelPoint S j y ∈ S.Ω j ∨ levelPoint S j (y + unit _ μ) ∈ S.Ω j) →
        SFCov.QGood1 (hS S) S.mT S.k V j μ y := by
  obtain ⟨c, hc, hQ⟩ := supported_QGood1 G hG hGc h hh
  refine ⟨c, hc, ?_⟩
  intro S hSh hmT W hW hRM F hF α s hα hs₀ hαc hsc hP X hX hXs V hV j hj y μ hy
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Config N (SequenceAverages.N0 S), F₀ = supportedConfigValue S W
    (RetainedSmallField.supportMove (restrictSupport S W F) fun b ↦ X b.1.1 b.1.2) := ⟨_, rfl⟩
  have h₀ : SFCov.QGood1 (hS S) S.mT S.k F₀ j μ y := by
    rw [hF₀]
    refine hQ S hSh hmT W hW hRM (restrictSupport S W F) (fun b ↦ hF b.1.1 b.1.2)
      (fun b ↦ X b.1.1 b.1.2) (fun b ↦ hX _ _ b.2.1 b.2.2) α s hα hs₀ hαc hsc
      (fun i μ ν x hμν hx ↦ ?_) (fun i b hb ↦ hXs i _ _ hb.1 hb.2) j hj y μ hy
    rw [RetainedSmallField.plaq_restrict_eq' S W F
      ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩]
    exact hP i μ ν x hμν hx
  -- the two configurations agree on the bonds of the support
  have hFV (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ W) (hx' : x + unit _ μ ∈ W) :
      F₀ μ x = V μ x := by
    have h₁ : F₀ μ x = RetainedSmallField.supportMove (restrictSupport S W F)
        (fun b ↦ X b.1.1 b.1.2) ⟨(μ, x), hx, hx'⟩ := by
      rw [hF₀]
      unfold supportedConfigValue
      exact dite_eq_left (show SupportCont.BondOf W μ x from ⟨hx, hx'⟩)
    rw [h₁, hV μ x hx hx']
    rfl
  rcases j with _ | d
  · trivial
  obtain ⟨a, ha⟩ : ∃ a : Bool, levelPoint S (d + 1) (if a then y + unit _ μ else y) ∈ S.Ω (d + 1) := by
    rcases hy with hy | hy
    · exact ⟨false, by simpa using hy⟩
    · exact ⟨true, by simpa using hy⟩
  have hregion := layer_bond_region S W hW hRM hj μ y ha
  have htop : LevelsBridge.baseOf (hS S) S.mT S.k (fun σ ↦ (y σ).val) (d + 1) (d + 1) = y := by
    funext σ
    simp [LevelsBridge.baseOf]
  have hcone := RetainedRegionalRegularAverages.coneB_of_region (hS S) S.mT S.k (d + 1) μ hj
    (RetainedSmallField.level_size_all S hmT) (fun σ ↦ (y σ).val) (fun i x ↦ F₀ i x = V i x)
    (fun ρ x hx r₀ r₁ ↦ by
      refine hFV ρ _ (hregion x r₀).2 ?_
      have h₁ := (hregion _ r₁).2
      rwa [← RegularAverages.img_unit _ hx ρ] at h₁)
  rw [htop] at hcone
  exact SFCov.QGood1_local (RetainedSmallField.level_size_all S hmT) (d + 1) μ y hcone h₀

/-- **The two conditions of the covariance of the operators** hold if the averages of the
configuration and of its transform are in the domain of the mean below the bonds of the layers. -/
theorem chartBoth_goodBoth_of_qGood1 {S : SeqDom} (hmT : 2 ≤ S.mT)
    {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → (Mat)ˣ}
    (hV : ∀ j ≤ S.k, ∀ (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4),
      (levelPoint S j y ∈ S.Ω j ∨ levelPoint S j (y + unit _ μ) ∈ S.Ω j) →
      SFCov.QGood1 (hS S) S.mT S.k V j μ y)
    (hVu : ∀ j ≤ S.k, ∀ (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4),
      (levelPoint S j y ∈ S.Ω j ∨ levelPoint S j (y + unit _ μ) ∈ S.Ω j) →
      SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) j μ y) :
    SFCov.ChartBoth S V u ∧ SFBounds.GoodBoth S V u := by
  have hsize := RetainedSmallField.level_size_all S hmT
  have hsize' (l : ℕ) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l := by have := hsize l; omega
  constructor
  · intro p
    have hp : levelPoint S p.1.1 (crd S p.1.1 p.1.2) ∈ S.Ω p.1.1 := by
      rw [levelPoint_crd S p.2.1 p.2.2.1.2]; exact p.2.2.1.1
    exact ⟨SFCov.QChart_of_QGood1 _ _ _ hsize' V _ 0 _ (hV _ p.2.1 _ 0 (Or.inl hp)),
      SFCov.QChart_of_QGood1 _ _ _ hsize' (V.gauge u) _ 0 _ (hVu _ p.2.1 _ 0 (Or.inl hp))⟩
  · intro c
    have hc : levelPoint S c.1.1 (crd S c.1.1 c.1.2.1) ∈ S.Ω c.1.1 ∨
        levelPoint S c.1.1 (crd S c.1.1 c.1.2.1 + unit _ c.1.2.2) ∈ S.Ω c.1.1 := by
      rw [levelPoint_step S c.2.1, levelPoint_crd S c.2.1 c.2.2.1]
      exact c.2.2.2.1
    exact ⟨hV _ c.2.1 _ _ hc, hVu _ c.2.1 _ _ hc⟩

end CoreLean.RetainedVariational
