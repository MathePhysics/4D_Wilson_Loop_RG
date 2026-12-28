module

public import CoreLean.WilsonLoop.Core.PolarisationDictionary
public import CoreLean.WilsonLoop.Core.TrivialLabelBackground
public import CoreLean.WilsonLoop.Core.TrivialLabelMeasure
public import CoreLean.MinSums1
public import CoreLean.RelativeAverageG

@[expose] public section

/-!
# The minimal configurations of the torus as functions of the block field

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): for a field `V` near `1` on the lattice `T^{(j)}` the data of the sequence
`Ω_1 = ⋯ = Ω_j = 𝕋` are `e^{iB}` with the small real field `B = B(V)`, the logarithm of `V` (`blockLog`), which is continuous in `V`
(`continuousOn_blockLog`), and every minimal configuration for `V` is a transform of the representative `e^{ia₀𝓗_j(B)}` of the chart
(`exists_minimal_orbit_blockLog`).
-/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages SequenceIndex RetainedGauge RetainedVariational RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (Q hj) in
/-- **The logarithm of a field on `T^{(j)}`**, `B(V)(c) = i⁻¹ log V(c)`, as data of the chart of the torus. -/
def blockLog (V : GField G m) (cb : LBond (zoneT S Q univ j hj)) : G.lieCSubmodule hG :=
  lieCProj hG ((1 / Complex.I) • LogM ((blockData V (fullSeq S j hj) (zoneFullBond S Q hj cb) : GLN) : Mat))

/-- The values of the data given by a field near `1` are near `1`. -/
theorem norm_blockData_sub_one_lt [NeZero m] {δ : ℝ} (hδ : 0 < δ) {V : GField G m} (hV : V ∈ GField.nearOne G m δ) (S' : SeqDom) (c : LBond S') :
    ‖((blockData V S' c : GLN) : Mat) - 1‖ < δ := by
  unfold blockData
  split_ifs with h
  · exact hV _ _
  · rw [Units.val_one, sub_self, norm_zero]
    exact hδ

omit [NeZero N] in
theorem blockData_mem (V : GField G m) (S' : SeqDom) (c : LBond S') : blockData V S' c ∈ G.carrier := by
  unfold blockData
  split_ifs
  · exact SetLike.coe_mem _
  · exact G.carrier.one_mem

/-- **The logarithm is continuous near `1`.** -/
theorem continuousOn_blockLog [NeZero m] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ContinuousOn (blockLog (G := G) (m := m) Q hj) (GField.nearOne G m δ) := by
  refine continuousOn_pi.2 fun cb => ?_
  have h1 : Continuous fun V : GField G m => ((blockData V (fullSeq S j hj) (zoneFullBond S Q hj cb) : GLN) : Mat) := by
    unfold blockData
    split_ifs
    · exact Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply _).comp (continuous_apply _)))
    · exact continuous_const
  refine (lieCProj hG).continuous.comp_continuousOn ((continuous_const_smul (1 / Complex.I)).comp_continuousOn ?_)
  exact analyticOnNhd_LogM.continuousOn.comp h1.continuousOn fun V hV => (norm_blockData_sub_one_lt hδ hV _ _).trans_le hδ1

/-- **The minimal configurations for a field `V` near `1` are transforms of the representative of the chart** at the logarithm of `V`, which is a real
field as small as we want. -/
theorem exists_minimal_orbit_blockLog (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj)
    (m : ℕ) [NeZero m] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ V ∈ GField.nearOne G m δ, (∀ cb, (blockLog Q hj V cb : Mat) ∈ G.lie) ∧ ‖blockLog Q hj V‖ < ε ∧
      blockData V (fullSeq S j hj) = (fun c' => expU (Complex.I • (blockLog Q hj V ((zoneFullBond S Q hj).symm c') : Mat))) ∧
      ∀ U : Config N (SequenceAverages.N0 S), MinimalField (fullSeq S j hj) hG Q.P.aV0 (blockData V (fullSeq S j hj)) U →
        ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧ U = (zoneE (S := S) c (dataL hG _ (blockLog Q hj V))).gauge w := by
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_minimal_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rl, hrl, hrl4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  have hy : 0 < min (min r₃ ε) (Q.P.C_d * cubeEps S Q) := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos
    unfold cubeEps; positivity
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    rw [e]; exact hP₀.2.2.2.1.le
  obtain ⟨y, hyd⟩ : ∃ y, y = min (min r₃ ε) (Q.P.C_d * cubeEps S Q) := ⟨_, rfl⟩
  rw [← hyd] at hy
  have hδ : 0 < min rl (y / 4) := lt_min hrl (by positivity)
  refine ⟨min rl (y / 4), hδ, (min_le_left _ _).trans (hrl4.trans (by norm_num)), fun V hV => ?_⟩
  have hd := fun cb => hlog _ (blockData_mem V (fullSeq S j hj) (zoneFullBond S Q hj cb)) _
    (norm_blockData_sub_one_lt hδ hV (fullSeq S j hj) (zoneFullBond S Q hj cb)).le (min_le_left _ _)
  have hval : ∀ cb, (blockLog Q hj V cb : Mat) = (1 / Complex.I) • LogM ((blockData V (fullSeq S j hj) (zoneFullBond S Q hj cb) : GLN) : Mat) := fun cb =>
    lieCProj_coe hG (GaugeGroup.lie_subset_lieC (hd cb).1)
  have hreal : ∀ cb, (blockLog Q hj V cb : Mat) ∈ G.lie := fun cb => by rw [hval]; exact (hd cb).1
  have hnorm : ‖blockLog Q hj V‖ < y := by
    refine (pi_norm_lt_iff hy).2 fun cb => ?_
    have h1 : ‖(blockLog Q hj V cb : Mat)‖ ≤ Real.pi / 2 * min rl (y / 4) := by rw [hval]; exact (hd cb).2.1
    have h2 : Real.pi / 2 * min rl (y / 4) ≤ Real.pi / 2 * (y / 4) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h3 : Real.pi / 2 * (y / 4) < 4 / 2 * (y / 4) := mul_lt_mul_of_pos_right (by linarith only [Real.pi_lt_four]) (by positivity)
    exact (h1.trans h2).trans_lt (by linarith only [h3, hy])
  have hy1 : y ≤ min r₃ ε := hyd.trans_le (min_le_left _ _)
  have hy2 : ‖blockLog Q hj V‖ < Q.P.C_d * cubeEps S Q := hnorm.trans_le (hyd.trans_le (min_le_right _ _))
  have hexp : blockData V (fullSeq S j hj) = (fun c' => expU (Complex.I • (blockLog Q hj V ((zoneFullBond S Q hj).symm c') : Mat))) := funext fun c' => by
    obtain ⟨cb, rfl⟩ := (zoneFullBond S Q hj).surjective c'
    rw [Equiv.symm_apply_apply]
    refine Units.ext ?_
    have h1 := exp_LogM ((norm_blockData_sub_one_lt hδ hV (fullSeq S j hj) (zoneFullBond S Q hj cb)).trans_le
      ((min_le_left _ _).trans (hrl4.trans (by norm_num))))
    rw [← h1, (hd cb).2.2, ← hval cb]
    rfl
  refine ⟨hreal, hnorm.trans_le (hy1.trans (min_le_right _ _)), hexp, fun U hU => ?_⟩
  have hdata : blockData V (fullSeq S j hj) =
      fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ (blockLog Q hj V)) ((zoneFullBond S Q hj).symm c') := hexp.trans (funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one, dataL_apply])
  rw [hdata] at hU
  exact hOrb S Q hSL hSame hϱ hM hj1 hj c (dataL hG _ (blockLog Q hj V)) (fun cb => by rw [dataL_apply]; exact hreal cb)
    (by rw [norm_dataL]; exact hnorm.le.trans (hy1.trans (min_le_left _ _))) (by rw [norm_dataL]; exact hy2) U (zone_of_minimalField_full S Q hj haV0 hU)

/-- **Small real data `e^{iB}` are the data of a field near `1`** on the lattice `T^{(j)}`, since the bonds of the layers of the sequence
`Ω_1 = ⋯ = Ω_j = 𝕋` are the bonds of `T^{(j)}`. -/
theorem exists_blockData_eq (Q : PairSetting hG S) (hj : j ≤ S.k) (hm : nn (hS S) S.mT S.k j = m) {δ ε : ℝ} (hε1 : ε ≤ 1) (hεδ : 2 * ε < δ)
    {B : LBond (fullSeq S j hj) → Mat} (hB : ∀ c, B c ∈ G.lie) (hBε : ∀ c, ‖B c‖ ≤ ε) :
    ∃ V ∈ GField.nearOne G m δ, blockData V (fullSeq S j hj) = fun c => expU (Complex.I • B c) := by
  refine ⟨fun μ y => ⟨expU (Complex.I • B (zoneFullBond S Q hj (levelBondEquiv S Q hj hm (μ, y)))), expU_mem_of_lie (hB _)⟩, fun μ y => ?_, ?_⟩
  · have h1 : ‖Complex.I • B (zoneFullBond S Q hj (levelBondEquiv S Q hj hm (μ, y)))‖ ≤ ε := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact hBε _
    exact ((BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans (exp_sub_one_le_two_mul (norm_nonneg _) h1 hε1)).trans_lt hεδ
  · funext c
    obtain ⟨cb, rfl⟩ := (zoneFullBond S Q hj).surjective c
    obtain ⟨⟨μ, y⟩, rfl⟩ := (levelBondEquiv S Q hj hm).surjective cb
    have h1 : crd S j (levelPoint S j (y.cast hm.symm)) = y.cast hm.symm := RetainedInteriorStraddling.levelCoordinates S hj _
    have h2 : (crd S j (levelPoint S j (y.cast hm.symm))).cast hm = y := by rw [h1, Site.cast_cast, Site.cast_rfl]
    refine (dite_eq_left hm).trans ?_
    exact congrArg (fun z => expU (Complex.I • B (zoneFullBond S Q hj (levelBondEquiv S Q hj hm (μ, z))))) h2

end CoreLean.WilsonLoop
