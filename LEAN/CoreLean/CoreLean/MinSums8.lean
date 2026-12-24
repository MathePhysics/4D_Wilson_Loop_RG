module

public import CoreLean.MinSums7

@[expose] public section

/-! # `lem:minimal-sums`(ii), MS8: `e^{ia₀𝓗_m(B_m)}` is a minimal configuration of `𝖲_i`

BALABAN_CORE.tex, proof of `lem:minimal-sums`(ii): "Proposition `prop:comparison`(i) applies with `𝖲_m` as the first
sequence and `𝖲_j` with the support `𝕋` as the second, whose domains are contained in those of the first, and with `𝐔'` in
the place of `U`: the averages of `𝐔'` on the layer `T^{(j)}` of `𝖲_j` are the data `e^{iB_j}`, […] a constant for which
Theorem `thm:background-field` holds. So `𝐔'` is a minimal configuration of `𝖲_j` for `e^{iB_j}`."

The first sequence is the minimal sequence of `𝕋` of the order `m` (the support `𝕋`, `zoneT S Q univ m`), the second
that of the order `i ≤ m`; the domains `Ω_{i'}` of the second are those of the first for `i' ≤ i` and empty above. The
configuration `E = e^{ia₀𝓗_m(B)}` is critical and regular for the first (`zone_real_regular`, MS7), lies in `G`, and its
averages on the layer of the second are `e^{iB_i}` with a real `B_i`, `‖B_i‖_∞ ≤ K‖B‖_∞` (`zone_data_exp`, MS7). These data
are regular with the constant `C_{MD}‖B_i‖_∞` (`retained_background_moved_supported_regular`), so that the orbit statement
of the second sequence holds at them (`zone_setting_facts`). Proposition `prop:comparison`(i)
(`retained_comparison_base_in_orbit`) gives that `E` is minimal for the supported problem of the second sequence, hence
a minimal configuration of `fullSeq S i` for `e^{iB_i}` (`minimalField_full_of_zone`).
* `zone_comparison`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`prop:comparison`(i) for the minimal sequences of `𝕋`** (see the module documentation). -/
theorem zone_comparison (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {i m : ℕ}, 1 ≤ i → i ≤ m → ∀ (hi : i ≤ S.k) (hm : m ≤ S.k) (c : ZoneChart S Q univ m hm)
      (B : LBond (zoneT S Q univ m hm) → G.lieCSubmodule hG), (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ρ →
      ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∃ Bi : LBond (zoneT S Q univ i hi) → G.lieCSubmodule hG, (∀ cb, (Bi cb : Mat) ∈ G.lie) ∧ ‖Bi‖ ≤ K * ‖B‖ ∧
      (∀ cb, layerData (zoneT S Q univ i hi) (zoneE (S := S) c (dataL hG _ B)) cb =
        expU (Complex.I • (Bi cb : Mat))) ∧
      MinimalField (fullSeq S i hi) hG Q.P.aV0
        (fun c' => expU (Complex.I • dataL hG _ Bi ((zoneFullBond S Q hi).symm c')))
        (zoneE (S := S) c (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q univ i hi))) := by
  classical
  obtain ⟨ρd, K, hρd, hK, hData⟩ := zone_data_exp G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rA, CM, hrA, hCM, hReg⟩ := zone_real_regular G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rM, CD, hrM, hCD5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, -, -⟩ := hP₀'
  have hCD : 0 < CD := by linarith only [hCD5]
  -- the radius
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min ρd rA) (min rM (P₀.aV1 / CD) / (K + 1)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]; exact lt_min (lt_min hρd hrA) (div_pos (lt_min hrM (div_pos haV1 hCD)) (by linarith only [hK]))
  have hρρd : ρ ≤ ρd := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρA : ρ ≤ rA := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρK : (K + 1) * ρ ≤ min rM (P₀.aV1 / CD) := by
    have : ρ ≤ min rM (P₀.aV1 / CD) / (K + 1) := by rw [hρdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith only [hK])] at this; linarith only [this]
  refine ⟨ρ, K, hρ, hK, ?_⟩
  intro S Q hSL hSame hϱ hM i m hi1 him hi hm c B hBl hB hBc
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have hm1 : 1 ≤ m := hi1.trans him
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBc
  -- the data of `E` on the layer of `𝖲_i`
  obtain ⟨Bi, hBir, hBin, hexp⟩ := hData S Q hSL hSame hϱ hM hi1 him hi hm c B hBl (hB.trans_le hρρd) hBc
  -- `E` is critical and regular for `𝖲_m`
  obtain ⟨hcritE, hregE, hαE⟩ := hReg S Q hSL hSame hϱ hM hm1 hm c (dataL hG _ B) hBl
    (by rw [norm_dataL]; exact hB.le.trans hρA) hBd
  set E : Config N (SequenceAverages.N0 S) := zoneE (S := S) c (dataL hG _ B) with hEd
  have e0 : supportedConfigValue (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ) E) = E :=
    supportedConfigValue_univ _ _
  have hEbd := hregE.2
  rw [e0] at hEbd
  have hBounds : RetainedBaseFieldBounds hG ((zoneT S Q univ m hm).ef ⁻¹' univ) E Q.P.aV0 :=
    retainedBaseFieldBounds_mono hEbd hαE
  have hLinks : ∀ μ x, x ∈ bondsOf ((zoneT S Q univ m hm).ef ⁻¹' univ) μ → E μ x ∈ G.carrier :=
    fun μ x hx => hregE.1 ⟨(μ, x), hx⟩
  -- the two sequences
  obtain ⟨hcolm, hRMm, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hm1 hm (isCubeUnion_univ S S.mM (m - 1))
  obtain ⟨hcoli, hRMi, -, -, hWidei, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hi1 hi (isCubeUnion_univ S S.mM (i - 1))
  obtain ⟨hV0G, hV0reg, -⟩ :=
    zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hi1 hi (isCubeUnion_univ S S.mM (i - 1))
  have hTL : (zoneT S Q univ i hi).L = R₀.L := hSL
  -- the data `e^{iB_i}` and their orbit
  have hBi : ‖dataL hG _ Bi‖ ≤ min rM (P₀.aV1 / CD) := by
    rw [norm_dataL]
    have h1 : K * ‖B‖ ≤ (K + 1) * ρ :=
      mul_le_mul (by linarith only) hB.le (norm_nonneg _) (by linarith only [hK])
    linarith only [hBin, h1, hρK]
  have hVeq : layerData (zoneT S Q univ i hi) E =
      retainedBackgroundMovedData (zoneV0 S Q univ i hi) (dataL hG _ Bi) := by
    funext cb
    rw [hexp cb]
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
    rfl
  obtain ⟨hG', hregV⟩ := hMD (zoneT S Q univ i hi) hTL hRMi univ hWidei (zoneV0 S Q univ i hi) ‖dataL hG _ Bi‖
    (norm_nonneg _) (hBi.trans (min_le_left _ _)) (hV0reg _ (norm_nonneg _)) hV0G (dataL hG _ Bi) le_rfl hBir
  have hεV : CD * ‖dataL hG _ Bi‖ ≤ Q.P.aV1 := by
    rw [e_aV1]
    have := hBi.trans (min_le_right _ _)
    rw [le_div_iff₀ hCD] at this; linarith only [this]
  have hOrb := hOrbC _ _ (by positivity) hεV hG' hregV
  rw [← hVeq] at hOrb
  -- `prop:comparison`(i)
  have hcomp := retained_comparison_base_in_orbit (zoneT S Q univ m hm) (zoneT S Q univ i hi) hG hComplex rfl rfl rfl
    ((zoneT S Q univ m hm).ef ⁻¹' univ) ((zoneT S Q univ i hi).ef ⁻¹' univ) E hcolm hcoli hRMm hRMi Q.P.aV0
    (Q.P.B₃ * (CD * ‖dataL hG _ Bi‖)) hcritE hBounds hLinks
  have hNest : ∀ i' (x : Site (SequenceAverages.N0 (zoneT S Q univ m hm))),
      (zoneT S Q univ i hi).ef x ∈ (zoneT S Q univ i hi).Ω i' →
        (zoneT S Q univ m hm).ef x ∈ (zoneT S Q univ m hm).Ω i' := by
    intro i' x hx
    have hx' : S.ef x ∈ (if i' ≤ i then minimalDomain S Q.P.m₁ Q.mc univ i' else ∅) := hx
    show S.ef x ∈ (if i' ≤ m then minimalDomain S Q.P.m₁ Q.mc univ i' else ∅)
    by_cases h : i' ≤ i
    · rw [if_pos h] at hx'; rw [if_pos (h.trans him)]; exact hx'
    · rw [if_neg h] at hx'; exact hx'.elim
  obtain ⟨hmin, -⟩ := hcomp hNest (fun x _ => mem_univ _) hOrb
  refine ⟨Bi, hBir, hBin, hexp, ?_⟩
  have hfull := minimalField_full_of_zone S Q hi (by rw [e_aV0]; exact haV0.le) hmin
  have hd : (fun c' => layerData (zoneT S Q univ i hi) E ((zoneFullBond S Q hi).symm c')) =
      fun c' => expU (Complex.I • dataL hG _ Bi ((zoneFullBond S Q hi).symm c')) := funext fun c' => hexp _
  rw [hd] at hfull
  exact hfull

end RetainedSmallField
end CoreLean

end
