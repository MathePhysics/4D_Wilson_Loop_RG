module

public import CoreLean.CubeRepCharts
public import CoreLean.LP4i
public import CoreLean.P3B26b
public import CoreLean.PropagatorsCorCovarianceCone
public import CoreLean.RetainedBaseFieldBounds
public import CoreLean.RetainedVariationalRows
public import CoreLean.RetainedVariationalSupportedGeometry
public import CoreLean.RetainedVariationalTangent
public import CoreLean.WalkAverageCharts
public import CoreLean.WilsonLoop.Core.LiftCovariance

/-!
# The averages of a gauge field with small plaquettes on a support

Let `W` be a support, and let `F` be a gauge field on the whole lattice whose plaquettes are small
on `W`.  Then the averages of `F` at the points and bonds of the determining set are in the domain
of the mean, for `F` and for each gauge transform of it by a function with values in `G`.  These
are the conditions of the covariance of the operators (`LiftCovHyp.of_charts`).

## Main statements

* `CoreLean.RetainedVariational.exists_qGood1_of_plaquettes`: the averages at a bond with an end in
  `Ω_j`.
* `CoreLean.RetainedVariational.exists_chartBoth_goodBoth`: the two conditions of the covariance.
* `CoreLean.RetainedVariational.determiningBlockPlaquetteChart_of_baseFieldBounds`: the plaquettes of
  a block of the determining set.
* `CoreLean.RetainedVariational.exists_hasFDerivAt_relativeAverage`: the derivative of the relative
  average at zero.

## References

* Core `lem:block-average-transports`, `lem:continuation-independence`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths PairConcrete
  BlockPaths RetainedGauge RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The averages of a gauge field with small plaquettes on a support** are in the domain of the
mean below each bond of the scale `j` with an end in `Ω_j`. -/
theorem exists_qGood1_of_plaquettes (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → 2 ≤ S.mT →
      ∀ W : Set (Site (SequenceAverages.N0 S)), SupportCollar S W → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ F : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G F →
      ∀ α : ℝ, 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω i ∩ W) μ ν x →
        hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k i) ^ 2) →
      ∀ j ≤ S.k, ∀ (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4),
        (levelPoint S j y ∈ S.Ω j ∨ levelPoint S j (y + unit _ μ) ∈ S.Ω j) →
        SFCov.QGood1 (hS S) S.mT S.k F j μ y := by
  obtain ⟨c, hc, hQ⟩ := supported_QGood1 G hG hGc h hh
  refine ⟨c, hc, ?_⟩
  intro S hSh hmT W hW hRM F hF α hα hαc hP j hj y μ hy
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Config N (SequenceAverages.N0 S),
    F₀ = supportedConfigValue S W (restrictSupport S W F) := ⟨_, rfl⟩
  have hmove : supportedConfigValue S W (RetainedSmallField.supportMove (restrictSupport S W F)
      (fun _ ↦ 0)) = F₀ := by
    rw [hF₀]
    refine congrArg (supportedConfigValue S W) (funext fun b ↦ ?_)
    simp only [RetainedSmallField.supportMove, smul_zero, expU_zero, one_mul]
  have h₀ : SFCov.QGood1 (hS S) S.mT S.k F₀ j μ y := by
    rw [← hmove]
    refine hQ S hSh hmT W hW hRM (restrictSupport S W F) (fun b ↦ hF b.1.1 b.1.2) (fun _ ↦ 0)
      (fun _ ↦ G.lie_subset_lieC G.zero_mem_lie) α (c / S.L) hα (div_pos hc hL₀) hαc
      (mul_div_cancel₀ c hL₀.ne').le (fun i μ ν x hμν hx ↦ ?_) (fun i b _ ↦ ?_) j hj y μ hy
    · rw [RetainedSmallField.plaq_restrict_eq' S W F
        ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩]
      exact hP i μ ν x hμν hx
    · rw [norm_zero, mul_zero]; exact (div_pos hc hL₀).le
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
    (RetainedSmallField.level_size_all S hmT) (fun σ ↦ (y σ).val) (fun i x ↦ F₀ i x = F i x)
    (fun ρ x hx r₀ r₁ ↦ by
      rw [hF₀]
      refine support_config_value_on S W F ρ _ ⟨(hregion x r₀).2, ?_⟩
      have h₁ := (hregion _ r₁).2
      rwa [← RegularAverages.img_unit _ hx ρ] at h₁)
  rw [htop] at hcone
  exact SFCov.QGood1_local (RetainedSmallField.level_size_all S hmT) (d + 1) μ y hcone h₀

/-- **The two conditions of the covariance of the operators** hold for a gauge field with small
plaquettes on a support and a gauge transformation with values in `G`. -/
theorem exists_chartBoth_goodBoth (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → 2 ≤ S.mT →
      ∀ W : Set (Site (SequenceAverages.N0 S)), SupportCollar S W → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ F : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G F →
      ∀ α : ℝ, 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω i ∩ W) μ ν x →
        hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k i) ^ 2) →
      ∀ u : Site (SequenceAverages.N0 S) → (Mat)ˣ, (∀ x, u x ∈ G.carrier) →
        SFCov.ChartBoth S F u ∧ SFBounds.GoodBoth S F u := by
  obtain ⟨c, hc, hQ⟩ := exists_qGood1_of_plaquettes G hG hGc h hh
  refine ⟨c, hc, ?_⟩
  intro S hSh hmT W hW hRM F hF α hα hαc hP u hu
  have hgood := hQ S hSh hmT W hW hRM F hF α hα hαc hP
  have hsize := RetainedSmallField.level_size_all S hmT
  have hsize' (l : ℕ) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l := by have := hsize l; omega
  have hgauge (j : ℕ) (hj : j ≤ S.k) (ρ : Fin 4) (y : Site (nn (hS S) S.mT S.k j))
      (h : SFCov.QGood1 (hS S) S.mT S.k F j ρ y) :
      SFCov.QGood1 (hS S) S.mT S.k (F.gauge u) j ρ y :=
    SFCov.QGood1_gauge_unitary F u (fun x ↦ G.unitary _ (hu x)) j hj ρ y h
  constructor
  · intro p
    have h₁ := hgood p.1.1 p.2.1 (crd S p.1.1 p.1.2) 0 (Or.inl (by
      rw [levelPoint_crd S p.2.1 p.2.2.1.2]; exact p.2.2.1.1))
    exact ⟨SFCov.QChart_of_QGood1 _ _ _ hsize' F _ 0 _ h₁,
      SFCov.QChart_of_QGood1 _ _ _ hsize' (F.gauge u) _ 0 _ (hgauge _ p.2.1 0 _ h₁)⟩
  · intro c
    have h₁ := hgood c.1.1 c.2.1 (crd S c.1.1 c.1.2.1) c.1.2.2 (by
      rw [levelPoint_step S c.2.1, levelPoint_crd S c.2.1 c.2.2.1]
      exact c.2.2.2.1)
    exact ⟨h₁, hgauge _ c.2.1 _ _ h₁⟩

/-- The plaquettes of a field with the bounds `eq:base-setting` on a set which contains a set `W`. -/
theorem hs_plaq_sub_one_le_of_baseFieldBounds {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
    {W Z : Set (Site (SequenceAverages.N0 S))} (hWZ : W ⊆ Z)
    {F : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hB : WalkLocal.RetainedBaseFieldBounds (S := S) hG Z F α) {i : ℕ} (hi : i ≤ S.k)
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : PlaqIn (S.ef ⁻¹' S.Ω i ∩ W) μ ν x) :
    hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k i) ^ 2 := by
  have h {z : Site (SequenceAverages.N0 S)} (hz : z ∈ S.ef ⁻¹' S.Ω i ∩ W) :
      z ∈ Z ∩ S.toDomSeq.Ω i := ⟨hWZ hz.2, S.mem_toDomSeq_Ω.2 hz.1⟩
  exact (hB i hi).1 μ ν x ⟨h hx.1, h hx.2.1, h hx.2.2.1, h hx.2.2.2⟩

/-- **The plaquettes of a block of the determining set** of a field with the bounds
`eq:base-setting` on a set which contains a support. -/
theorem determiningBlockPlaquetteChart_of_baseFieldBounds {G : GaugeGroup N} {hG : G.LieInput}
    {S : SeqDom} {W Z : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hWZ : W ⊆ Z) {F : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hα : 0 ≤ α) (hB : WalkLocal.RetainedBaseFieldBounds (S := S) hG Z F α) {p : BPt S}
    (hp : 1 ≤ p.val.1) : DeterminingBlockPlaquetteChart S p F α := by
  refine determiningBlock_chart_plaquettes_local S p hp (by exact_mod_cast hRM) F hα W
    (fun x hx hd ↦ ?_) fun μ ν x _ hx ↦ ?_
  · rcases Nat.lt_or_ge 1 p.val.1 with h₁ | h₁
    · refine hW x (S.ef x) (S.Ω_anti (by omega : 1 ≤ p.val.1 - 1) hx) ?_
      rw [dist_self]
      exact mul_nonneg zero_le_two (Lattices.sp_pos S.Lpos 1).le
    · have h₂ : p.val.1 = 1 := le_antisymm h₁ hp
      rw [h₂] at hd
      exact hW x p.val.2 (S.Ω_anti hp p.2.2.1.1) hd
  · exact hs_plaq_sub_one_le_of_baseFieldBounds hWZ hB ((Nat.sub_le _ _).trans p.2.1)
      ⟨⟨hx.1.2, hx.1.1⟩, ⟨hx.2.1.2, hx.2.1.1⟩, ⟨hx.2.2.1.2, hx.2.2.1.1⟩, ⟨hx.2.2.2.2, hx.2.2.2.1⟩⟩

/-- **The relative average has the derivative `Q` at zero** at a gauge field with the bounds
`eq:base-setting` on a set which contains a support. -/
theorem exists_hasFDerivAt_relativeAverage (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W Z : Set (Site (SequenceAverages.N0 S)), SupportCollar S W → W ⊆ Z →
      ∀ F : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G F →
      ∀ α : ℝ, 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c →
      WalkLocal.RetainedBaseFieldBounds (S := S) hG Z F α →
      HasFDerivAt (relativeAverage S F)
        (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) F).toContinuousLinearMap 0 := by
  obtain ⟨c, hc, hR⟩ := retained_relativeAverage_rows_at_zero_of_row_plaquettes G hGc h hh
  refine ⟨c, hc, fun S hSh hRM W Z hW hWZ F hF α hα hαc hB ↦ ?_⟩
  have hrow (c : LBond S) := hR S hSh hRM F α hα hαc hF c fun μ ν x hμν hx ↦ by
    have hpos : 0 < c.scale := by
      by_contra h₀
      exact no_plaquette_at_scale_zero S c (by omega) μ ν x hμν
        ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩
    have hmem := support_positive_row S hW hRM c hpos
    have hin {y : Site (SequenceAverages.N0 S)} (hy : y ∈ (S.ef ⁻¹' S.Ω (c.scale - 1)) ∩
        SFBounds.Xc S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.val.2.2) : y ∈ S.ef ⁻¹' S.Ω (c.scale - 1) ∩ W :=
      ⟨hy.1, support_row_inside S hW hRM c hmem hy.2⟩
    exact hs_plaq_sub_one_le_of_baseFieldBounds hWZ hB ((Nat.sub_le _ _).trans c.property.1)
      ⟨hin hx.1, hin hx.2.1, hin hx.2.2.1, hin hx.2.2.2⟩
  exact (relativeAverage_expansion_at_zero_of_rows S F (fun c ↦ (hrow c).1) fun c ↦ (hrow c).2).2

end CoreLean.RetainedVariational
