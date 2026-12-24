module

public import CoreLean.NestedBoxes3
public import CoreLean.NearSum

@[expose] public section

/-! # `lem:nested-boxes`(i): the data of `e^{ia₀𝓗(B)}` on the smaller box

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(i): "… by its part (vi) at the trivial field,
`‖M^i(e^{ia₀𝓗(B)})(c) − id‖ ⩽ C'_3C_𝓗σ(B)`."

The configuration `e^{ia₀𝓗(B)}` of the chart of `Z'` (`zoneE`) agrees on the bonds of `Z` with the move of the trivial
configuration by `A(0) = 𝓗(B)` (`nearA_zero`, with the reference form `𝔥 = 𝓗(B)` and `𝐀 = 0`); so its data at the
retained bonds of `Z` are `e^{iB^Z}` with `B^Z = boxB Q Z j hj 𝓗(B) 0` (`boxB_small`, `supportSetting_restricted_data`),
of the norm `K·10Lβ` where `a_j‖𝓗(B)‖ ⩽ β` on the bonds of `Z` (`boxB_bound`).
* `zoneE_data_Z`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The data of `e^{ia₀𝓗(B)}` on the retained bonds of `Z`** (see the module documentation). -/
theorem zoneE_data_Z (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat), ‖B‖ < Q.P.C_d * cubeEps S Q →
      (∀ cb, B cb ∈ G.lieC) → ∀ β : ℝ, 0 < β → 10 * β ≤ c →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖zoneH c' B μ x‖ ≤ β) →
      ‖boxB Q Z j hj (zoneH c' B) 0‖ ≤ K * (10 * β) ∧
      ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
        layerData (zoneT S Q Z j hj) (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
          expU (Complex.I • boxB Q Z j hj (zoneH c' B) 0 cb) := by
  classical
  obtain ⟨cb, Kb, hcb, hKb, hBB⟩ := boxB_bound G hG hGc R₀ P₀ hP₀
  have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨min (1 / 32) (min (cb / R₀.L) (Real.log 2 / (2 * R₀.L * (Kb + 1)))),
    Kb * R₀.L, lt_min (by norm_num) (lt_min (by positivity) (by positivity)), by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM Z Z' j hj1 hj hZ c' B hBr hBl β hβ hβc hH
  have hSL' : (S.L : ℝ) = R₀.L := by rw [hSL]
  have hc1 : 10 * β ≤ 1 / 32 := hβc.trans (min_le_left _ _)
  have hc2 : 10 * β ≤ cb / R₀.L := hβc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : 10 * β ≤ Real.log 2 / (2 * R₀.L * (Kb + 1)) := hβc.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨-, -, hAll⟩ := c'.move
  obtain ⟨-, hHl, -⟩ := hAll B hBr hBl
  have hHl' : ∀ μ x, zoneH c' B μ x ∈ G.lieC := fun μ x => hHl μ x
  -- the bound and the definedness of `B^Z`
  have h32 : 32 * (9 * β + β) ≤ 1 := by linarith only [hc1]
  have hLc : (S.L : ℝ) * (9 * β + β) ≤ cb := by
    rw [hSL']
    have := mul_le_mul_of_nonneg_left hc2 hL.le
    rw [mul_div_cancel₀ _ hL.ne'] at this
    linarith only [this]
  have hKl : Kb * ((S.L : ℝ) * (9 * β + β)) < Real.log 2 := by
    rw [hSL']
    have h1 : R₀.L * (10 * β) ≤ Real.log 2 / (2 * (Kb + 1)) := by
      have := mul_le_mul_of_nonneg_left hc3 hL.le
      have e : (R₀.L : ℝ) * (Real.log 2 / (2 * R₀.L * (Kb + 1))) = Real.log 2 / (2 * (Kb + 1)) := by
        field_simp
      linarith only [this, e]
    have h2 : Kb * (Real.log 2 / (2 * (Kb + 1))) < Real.log 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hlog, hKb]
    have h3 : Kb * (R₀.L * (9 * β + β)) ≤ Kb * (Real.log 2 / (2 * (Kb + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) hKb
    linarith only [h2, h3]
  have hA0 : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      sp S.L S.k j * ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ ≤ β := fun μ x _ => by
    rw [show ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ = 0 by simp, mul_zero]; exact hβ.le
  obtain ⟨hdef, hnorm, -⟩ := hBB S Q hSL hSame hϱ hM hj1 hj hZ (zoneH c' B) 0 β β hβ.le hβ h32 hLc hKl
    (fun _ _ => (G.lieCSubmodule hG).zero_mem) hHl' hA0 hH
  refine ⟨by rw [show Kb * R₀.L * (10 * β) = Kb * ((S.L : ℝ) * (9 * β + β)) by rw [hSL']; ring]; exact hnorm,
    fun cbd hcbd => ?_⟩
  -- the two configurations agree on the bonds of `Z`
  have ha := a0_pos S
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have ha0j : a0 S ≤ sp S.L S.k j := ha0 ▸ sp_mono (S := S) (Nat.zero_le j)
  have hr : restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
      (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
      restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
        (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA (zoneH c' B) 0)) := by
    funext b
    obtain ⟨⟨μ, x⟩, hb⟩ := b
    have h1 : a0 S * ‖zoneH c' B μ x‖ < 1 / 4 := by
      have h2 := hH μ x hb
      have h3 := mul_le_mul_of_nonneg_right ha0j (norm_nonneg (zoneH c' B μ x))
      linarith only [h2, h3, hc1]
    have e1 : nearA (zoneH c' B) 0 μ x = zoneH c' B μ x := nearA_zero S (zoneH c' B) μ x h1
    have e2 : (zoneE (S := S) c' B) μ x = expU (Complex.I • (aC S • zoneH c' B μ x)) * 1 := by
      unfold zoneE
      rw [zoneOne_value S Q Z' hj]
      rfl
    show (zoneE (S := S) c' B) μ x = expU (Complex.I • (aC S • nearA (zoneH c' B) 0 μ x)) * 1
    rw [e2, e1]
  have h1 := supportSetting_restricted_data (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) hcol hRM
    (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cbd hcbd
  have h2 := supportSetting_restricted_data (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) hcol hRM
    (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA (zoneH c' B) 0)) cbd hcbd
  refine h1.symm.trans ((congrArg (fun U => layerData (zoneT S Q Z j hj)
    (supportedConfigValue (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) U) cbd) hr).trans (h2.trans ?_))
  exact boxB_small Q Z hj (zoneH c' B) 0 hcol hRM hdef cbd hcbd

end RetainedSmallField
end CoreLean

end
