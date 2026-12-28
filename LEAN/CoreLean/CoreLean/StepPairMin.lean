module

public import CoreLean.LP3e
public import CoreLean.ZoneFull
public import CoreLean.NearZone
public import CoreLean.PolarisationChart
public import CoreLean.RAF3

@[expose] public section

/-! # Critical configurations of the torus are minimal at the number `a^v₀` of a pair setting

The minimal configurations of a step are formed with the number `a^v₀` of `prop:action-fluctuation`, those of
`def:regular-terms`(iii) and `lem:minimal-sums` with the number of the pair setting. A configuration which is critical for
the sequence `𝖲_j` and regular with a small constant is minimal for its own data with the number of the pair setting
(`pair_minimal_of_critical`): `prop:comparison`(i) (`restrict_minimal_of_critical`) for `𝖲_j` and the minimal sequence of
`𝕋`, whose problem has one critical orbit (`DerivedConstants.Good`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages RetainedUnit

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Critical configurations are minimal at the number of the pair setting** (see the module documentation). -/
theorem pair_minimal_of_critical (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a : ℝ, 0 < a ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (U : Config N (SequenceAverages.N0 S)),
      RegularField (fullSeq S j hj) hG U a → CriticalField (fullSeq S j hj) hG U →
      (∀ c, layerData (fullSeq S j hj) U c ∈ G.carrier) →
      MinimalField (fullSeq S j hj) hG Q.P.aV0 (layerData (fullSeq S j hj) U) U := by
  have hP := hP₀
  obtain ⟨-, -, -, haV0, haV1, -, -⟩ := hP
  have hh : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; have := R₀.three_le_L; omega
  obtain ⟨c, hc, hR⟩ := supported_regular_data_of_plaq G hGc (hS R₀) hh
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hL2 : (0 : ℝ) < (R₀.L : ℝ) ^ 2 := by positivity
  obtain ⟨a, ha, h1, h2, h3⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ P₀.aV0 ∧ (R₀.L : ℝ) ^ 2 * a ≤ c ∧ 2 * ((R₀.L : ℝ) ^ 2 * a) ≤ P₀.aV1 := by
    refine ⟨min P₀.aV0 (min (c / (R₀.L : ℝ) ^ 2) (P₀.aV1 / (2 * (R₀.L : ℝ) ^ 2))), by positivity, min_le_left _ _, ?_, ?_⟩
    · exact (le_div_iff₀' hL2).1 ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← mul_assoc]
      exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, ha, ?_⟩
  intro S Q hSL hSame hϱ hM j hj1 hj U hU hUc hUd
  have e0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, hOrb⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj (isCubeUnion_univ S S.mM (j - 1))
  have hTL : ((zoneT S Q univ j hj).L : ℝ) = R₀.L := by show (S.L : ℝ) = _; rw [hSL]
  -- the data of `U` on the minimal sequence are regular
  have hreg : SupportedRegularData (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (layerData (zoneT S Q univ j hj) U) (2 * (((zoneT S Q univ j hj).L : ℝ) ^ 2 * a)) := by
    refine hR (zoneT S Q univ j hj) hTh _ hcol hRM U hU.1 a ha.le (by rw [hTL]; exact h2) fun i μ ν x hμν hx => ?_
    have hx' : PlaqIn ((fullSeq S j hj).ef ⁻¹' (fullSeq S j hj).Ω i) μ ν x := by
      have e : (zoneT S Q univ j hj).Ω i = (fullSeq S j hj).Ω i := zone_univ_Ω_eq S Q hj i
      have h : PlaqIn ((zoneT S Q univ j hj).ef ⁻¹' (zoneT S Q univ j hj).Ω i) μ ν x :=
        ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
      rwa [e] at h
    by_cases hi : i ≤ S.k
    · exact (hU.2 i hi).1 μ ν x hμν hx'
    · have h : (fullSeq S j hj).ef x ∈ (fullSeq S j hj).Ω i := hx'.1
      rw [(fullSeq S j hj).Ω_top i (not_le.1 hi)] at h
      exact absurd h (Set.notMem_empty _)
  have horb := hOrb (layerData (zoneT S Q univ j hj) U) _ (by positivity) (by rw [hTL, e1]; exact h3)
    (fun cb => hUd (zoneFullBond S Q hj cb)) hreg
  have hRF : 2 * (fullSeq S j hj).L ≤ (fullSeq S j hj).R * (fullSeq S j hj).L ^ (fullSeq S j hj).mM := by
    show 2 * S.L ≤ S.R * S.L ^ S.mM
    have h4 : 2 * S.L ≤ S.L ^ S.mM := by
      calc 2 * S.L ≤ 2 * (27 + S.L) * 1 := by omega
        _ ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ S.Lpos)
        _ ≤ S.L ^ S.mM := hM
    exact h4.trans (Nat.le_mul_of_pos_left _ S.one_le_R)
  have hmin := (restrict_minimal_of_critical G hG hGc hconn (S := fullSeq S j hj) hRF (zoneT S Q univ j hj) rfl rfl rfl
    (fun i x hx => by
      have e : (zoneT S Q univ j hj).Ω i = (fullSeq S j hj).Ω i := zone_univ_Ω_eq S Q hj i
      rw [← e]; exact hx)
    ((zoneT S Q univ j hj).ef ⁻¹' univ) hcol hRM Set.univ (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) U
    (aV0 := Q.P.aV0) hU.1 (regularField_baseBounds (fullSeq S j hj) U (by rw [e0]; exact haV0.le)
      (retained_regularField_mono hG _ _ (h1.trans e0.ge) hU)) hUc horb).1
  have h := minimalField_full_of_zone S (Q := Q) (hj := hj) (by rw [e0]; exact haV0.le) hmin
  exact h

end RetainedSmallField
end CoreLean

end

end
