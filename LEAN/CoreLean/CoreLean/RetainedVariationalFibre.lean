module

public import CoreLean.RetainedVariationalRepresentative
public import CoreLean.RetainedVariationalNeighbourhood

@[expose] public section

/-! The relative average describes the fibres of the physical layer data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  LatticeKappa RetainedAdmissiblePair RelativeAverage WalkLocal LatticePaths LevelsBridge
  RegularAverages SFBounds BoxGeometry AxialStraightLattice BlockFormDirichlet.LayerBump Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

private theorem relativeAverage_scaled_bound_of_chart (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S])
    (A : Forms[S]) (c : LBond S) (b : Fin 4 → ℤ) {α t : ℝ}
    (hb : baseOf (hS S) S.mT S.k b c.scale c.scale = crd S c.scale c.val.2.1)
    (hChart : AdmissibleChartLevels G S U (aC S • A) c.scale c.val.2.2 b α t) :
    ‖(c.ac : ℂ) • relativeAverage S U A c‖ ≤ 2 * t := by
  let n := c.scale
  let d := c.val.2.2
  let base := baseOf (hS S) S.mT S.k b n
  let V := VBchain (hS S) S.mT S.k G U
  have hTop : img (hS S) (base n) n 0 = crd S n c.val.2.1 := by
    rw [img, show qt (hS S) n 0 = 0 by funext i; simp [qt], ofs_zero]
    exact hb
  have hB := Bseq_eq_BchainV_on_chart S U (aC S • A) n c.property.1 d b
    (fun l hl => RetainedInteriorAveragesStep.level_size S (hl.trans_le c.property.1)) V
    (fun l hl μ x hx => (hChart.1 l hl μ x hx).1) n le_rfl d 0 (RB_top S n d)
  have hNorm := hChart.2.2.1 n le_rfl d 0 (RB_top S n d)
  rw [scaledRelativeAverage_eq_remMap]
  change ‖Bseq (hS S) S.mT S.k (fun _ => True) logUnit U (aC S • A) n d
    (crd S n c.val.2.1)‖ ≤ 2 * t
  rw [← hTop, hB]
  change ‖BchainV (hS S) S.mT S.k V (aC S • A) n d (img (hS S) (base n) n 0)‖ ≤
    2 * t * (((((2 * hS S + 1 : ℕ) : ℝ)) ^ (n - n)))⁻¹ at hNorm
  simpa only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] using hNorm

/-- The row identity and the data fibre use the same small chart of the
canonical representative. -/
theorem retained_constraintChart_data_fibre_and_row_identity_of_local_charts (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      (∀ (c : LBond S) μ ν x, μ ≠ ν →
        PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) →
      (∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
        ∀ c, LayerConstraintIdentityAt S U A
          (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A))) c) ∧
      (∀ (A B : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
        (∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε) →
        (layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) ↔
          relativeAverage S U A = relativeAverage S U B)) ∧
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
        (∀ μ x, A μ x ∈ G.lie) →
        (constraintChartMove S U A ∈ DataFibre S G (layerData S U) ↔ relativeAverage S U A = 0) := by
  obtain ⟨r, hr, hRows⟩ := retained_layerConstraintChart_of_row_plaquettes G hGc h hh
  obtain ⟨c₄, _, s, C₁, C₂, _, _, hs, _, _, _, _, _, hPairs⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (2 * h)))
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let q := min r (Real.log 2 / 4)
  have hq : 0 < q := lt_min hr (div_pos (Real.log_pos one_lt_two) (by norm_num))
  let ε := min (s / 2) (q / L)
  have hε : 0 < ε := lt_min (half_pos hs) (div_pos hq hLpos)
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM U α hα hαε hU hP hRowP
  have hSeqL : (S.L : ℝ) = L := by simpa only [L, hS'] using (Lr_hS S).symm
  have hεs : ε ≤ s / 2 := min_le_left _ _
  have htq : (S.L : ℝ) * ε ≤ q := by
    rw [hSeqL, mul_comm]
    exact (le_div_iff₀ hLpos).mp (min_le_right _ _)
  have hεr : ε ≤ r := ((min_le_right _ _).trans (div_le_self hq.le hL)).trans (min_le_left _ _)
  have hαs : (S.L : ℝ)^2 * α ≤ s := (hαε.trans hεs).trans (half_le_self hs.le)
  have hPair (A : Forms[S]) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) :
      AdmissiblePairAt G S U 0 A c₄ C₁ C₂ :=
    (hPairs S hS' U 0 A α hα hαs hU hP fun μ x =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hs).le,
        (hA μ x).le.trans hεs⟩).1
  have hChart (A : Forms[S]) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) :
      (∀ c, LayerConstraintIdentityAt S U A
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A))) c) ∧
      ∀ c : LBond S, ‖(c.ac : ℂ) • relativeAverage S U A c‖ < Real.log 2 := by
    have hRowsA := hRows S hS' (fun l hl => RetainedInteriorAveragesStep.level_size S hl)
      hRM U α ε hα (hαε.trans hεr) hU hε.le (htq.trans (min_le_left _ _)) A hA
    have hRowData (c : LBond S) : LayerConstraintIdentityAt S U A
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A))) c ∧
        ‖(c.ac : ℂ) • relativeAverage S U A c‖ < Real.log 2 := by
      obtain ⟨b, hb, hRow⟩ := hRowsA c (hRowP c)
      have hue := relativeAverage_scaled_bound_of_chart S G U A c b hb hRow
      have ht := htq.trans (min_le_right _ _ : q ≤ Real.log 2 / 4)
      have hLog : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact ⟨constraintChartMove_series_identity S G U A (hPair A hA) hRM c b hb hRow,
        hue.trans_lt (by linarith only [ht, hLog])⟩
    exact ⟨fun c => (hRowData c).1, fun c => (hRowData c).2⟩
  have hData (A B : Forms[S]) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε)
      (hB : ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε) :
      layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) ↔
        relativeAverage S U A = relativeAverage S U B :=
    constraintChartMove_series_data_iff S U A B (hChart A hA).1 (hChart B hB).1
      (hChart A hA).2 (hChart B hB).2
  refine ⟨fun A hA => (hChart A hA).1,hData, fun A hA hLie => ?_⟩
  have hZero (μ : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖(0 : Forms[S]) μ x‖ < ε := by
    simpa only [Pi.zero_apply, norm_zero, mul_zero] using hε
  have hX₀ : relativeAverage S U 0 = 0 := by
    funext c
    simp only [relativeAverage, RemainderLink.Cseq_zero, map_zero, Pi.zero_apply, smul_zero, add_zero]
  have hEq := hData A 0 hA hZero
  rw [constraintChartMove_zero, hX₀] at hEq
  exact ⟨fun hMem => hEq.1 hMem.2, fun hX =>
    ⟨(constraintChartMove_real_axial S G U A (hPair A hA) hU hLie).1, hEq.2 hX⟩⟩

/-- In a uniform small chart the relative averages and the data fibres of
the canonical representatives have the same equality relation. -/
theorem retained_constraintChart_data_fibre_of_local_charts (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      (∀ (c : LBond S) μ ν x, μ ≠ ν →
        PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) →
      (∀ (A B : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
        (∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε) →
        (layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) ↔
          relativeAverage S U A = relativeAverage S U B)) ∧
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
        (∀ μ x, A μ x ∈ G.lie) →
        (constraintChartMove S U A ∈ DataFibre S G (layerData S U) ↔ relativeAverage S U A = 0) := by
  obtain ⟨ε,hε,hRows⟩ := retained_constraintChart_data_fibre_and_row_identity_of_local_charts G hGc h hh
  exact ⟨ε,hε,fun S hS hRM U α hα hSmall hU hBlock hP => (hRows S hS hRM U α hα hSmall hU hBlock hP).2⟩

/-- Equality of relative averages for a globally regular reference field. -/
theorem retained_constraintChart_data_fibre (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) →
      (∀ (A B : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
        (∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε) →
        (layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) ↔
          relativeAverage S U A = relativeAverage S U B)) ∧
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
        (∀ μ x, A μ x ∈ G.lie) →
        (constraintChartMove S U A ∈ DataFibre S G (layerData S U) ↔ relativeAverage S U A = 0) := by
  obtain ⟨ε, hε, hFibre⟩ := retained_constraintChart_data_fibre_of_local_charts G hGc h hh
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM U α hα hSmall hU hP
  have hRMreal : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  refine hFibre S hS' hRM U α hα hSmall hU
    (fun p hp => determiningBlock_chart_plaquettes S p hp hRMreal U hα hP) ?_
  intro c μ ν x hμν hx
  exact hP (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1) μ ν x hμν
    ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩

end

end CoreLean.RetainedVariational
