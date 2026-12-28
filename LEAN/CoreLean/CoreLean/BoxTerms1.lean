module

public import CoreLean.BoxFunction1
public import CoreLean.BoxData2
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:box-terms`(i): the configuration of a box in the gauge of a cube is small

BALABAN_CORE.tex (`959793639893`), `lem:box-terms`: "(i) If `𝐔` is a gauge field and `𝐀` has its values in `𝔤`, the
gauge field `e^{ia₀𝐀}e^{ia₀𝔥}` on the bonds of `Z` is small on `Z` in the trivial gauge, with the function `B^Z`", with
the proof: "By Lemma `lem:box-data`(i) the function `B^Z` has its values in `𝔤`, `M^i(e^{ia₀𝐀}e^{ia₀𝔥})(c) = e^{iB^Z(c)}`
at the bonds of the layers by its definition, and `‖B^Z‖_∞ ⩽ b₁ < r_Z`."

The configuration is `e^{ia₀A(𝐀)} = moveC 1 (a₀A(𝐀))`, `A(𝐀) = (ia₀)^{−1}log(e^{ia₀𝐀}e^{ia₀𝔥})` (`nearA`); with the
hypotheses of `lem:box-data` in the unit `a_j` on the bonds of `Z` (`a_j‖𝐀‖ ⩽ α`, `a_j‖𝔥‖ ⩽ β`, the gain `h` of the core
being in `α` and `β`), `boxB_small` gives the data, `boxB_real` the values in `𝔤`, and `boxB_bound` the bound
`‖B^Z‖_∞ ⩽ K·L(9α + β)`, which is `< r_Z` for every `r_Z` above it (the core's `b₁ < r_Z`). The gauge `v = 1` does not
change the configuration.
* `box_terms_i`. -/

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
/-- **`lem:box-terms`(i)** (see the module documentation). -/
theorem box_terms_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (α β : ℝ), 0 ≤ β → 0 < α → (S.L : ℝ) * (9 * α + β) ≤ c →
      (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, h μ x ∈ G.lie) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ β) →
      ‖boxB Q Z j hj h A‖ ≤ K * ((S.L : ℝ) * (9 * α + β)) ∧
      ∀ rZ : ℝ, K * ((S.L : ℝ) * (9 * α + β)) < rZ →
        SmallInGauge Q Z j hj rZ (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)) (fun _ => 1)
          (boxB Q Z j hj h A) := by
  classical
  obtain ⟨cB, K, hcB, hK, hBB⟩ := boxB_bound G hG hGc R₀ P₀ hP₀
  obtain ⟨cR, hcR, hBR⟩ := boxB_real G hG hGc R₀ P₀ hP₀
  refine ⟨min (min cB cR) (min (1 / 32) (1 / (2 * (K + 1)))), K, lt_min (lt_min hcB hcR) (lt_min (by norm_num)
    (by positivity)), hK, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ h A α β hβ hα hc hA hh hAb hhb
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hs0 : 0 ≤ 9 * α + β := by positivity
  have hsL : 9 * α + β ≤ (S.L : ℝ) * (9 * α + β) := le_mul_of_one_le_left hs0 hL1
  have h32 : 32 * (9 * α + β) ≤ 1 := by
    have := (hsL.trans hc).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have hcB' : (S.L : ℝ) * (9 * α + β) ≤ cB := hc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hlog : K * ((S.L : ℝ) * (9 * α + β)) < Real.log 2 := by
    have h1 : (S.L : ℝ) * (9 * α + β) ≤ 1 / (2 * (K + 1)) := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : K * ((S.L : ℝ) * (9 * α + β)) ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK
    have h3 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith only [hK]
    have h4 := Real.log_two_gt_d9
    linarith only [h2, h3, h4]
  have hAC : ∀ μ x, A μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hA μ x)
  have hhC : ∀ μ x, h μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (hh μ x)
  obtain ⟨hdef, hbd, -⟩ := hBB S Q hSL hSame hϱ hM hj1 hj hZ h A α β hβ hα h32 hcB' hlog hAC hhC hAb hhb
  have hre := hBR S Q hSL hSame hϱ hM hj1 hj hZ h A α β hβ hα
    ((hsL.trans hc).trans ((min_le_left _ _).trans (min_le_right _ _))) hA hh hAb hhb
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hsm := boxB_small Q Z hj h A hcol hRM hdef
  refine ⟨hbd, fun rZ hrZ => ⟨fun _ => G.carrier.one_mem, hre, lt_of_le_of_lt hbd hrZ, fun cb hcb => ?_⟩⟩
  have e1 : Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj))
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))
        (fun _ => 1) =
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) := by
    funext μ x; simp [Config.gauge]
  show layerData (zoneT S Q Z j hj) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj))
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))
        (fun _ => 1)) cb = _
  rw [e1]
  exact hsm cb hcb

end RetainedSmallField
end CoreLean

end
