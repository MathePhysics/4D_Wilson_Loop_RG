module

public import CoreLean.MinSums2

@[expose] public section

/-! # `lem:minimal-sums`: the parts (i), (iii) on `𝗌`, and (iv) with one radius

BALABAN_CORE.tex, `lem:minimal-sums`. The parts (i), the identity `𝗌(rB) = 𝗌(B)` of (iii), and (iv) hold on one
polydisc `‖B‖ < ϱ`, the polydisc of (i) on which `𝗌` is holomorphic (`minimal_sums_i`, `polPhi_iso_ball`,
`minimal_sums_iv`). The objects are those of `MinSums1`: the minimal configurations of `fullSeq S j`, the chart `c` of
the minimal sequence of `𝕋`, `𝗌 = polPhi`, the transport of the data under an isometry `isoData`.

The radius is `ϱ = min{κ min{α₀, α₁}, C_dε_*}` (`minimal_sums_i`). The other parts: the pairs of the minimal
configurations (MinSums6), (ii) (MinSums9), the last statement of (iii) (MinSums10), the first statement of (iii)
(MinSums11); all four parts with one `a₆`: `minimal_sums_complete` (MinSums12).
* `minimal_sums`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:minimal-sums`(i), (iii) on `𝗌`, and (iv)** (see the module documentation and `minimal_sums_i`). -/
theorem minimal_sums (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ κ : ℝ, 0 < a₆ ∧ 0 < κ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∃ ϱ : ℝ, ϱ = min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q) ∧ 0 < ϱ ∧
      -- (i): the pairs `𝔭_X(B)` lie in the spaces
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ →
        ∀ X, currentPair S hG X (zoneE (S := S) c (dataL hG _ B)) ∈ pairSpace₂ Q j X α₀ α₁) ∧
      -- (i): `U_j(e^{iB})` is a minimal configuration of `𝖲_j` for `e^{iB}`
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
        MinimalField (fullSeq S j hj) hG Q.P.aV0
          (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c')))
          ((zoneEc c (dataL hG _ B)).gauge (zoneU S Q hj c (dataL hG _ B)))) ∧
      ∀ {E₀ κ : ℝ} (F : RegularTerms Q j α₀ α₁ E₀ κ),
        -- (i): `𝗌` is holomorphic on the polydisc
        (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ → AnalyticAt ℂ (polPhi S c F.E) B) ∧
        -- (i): the minimal configurations and the sums
        (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
          ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
            MinimalField (fullSeq S j hj) hG Q.P.aV0
              (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
            (∃ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
              U = (zoneEc c (dataL hG _ B)).gauge w) ∧
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z = polPhi S c F.E B) ∧
        -- (iii): `𝗌(rB) = 𝗌(B)` on the polydisc
        (∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
          (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
          (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), ‖B‖ < ϱ →
          polPhi S c F.E (isoData P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) B) = polPhi S c F.E B) ∧
        -- (iv)
        ∀ {ϱ₀ : ℝ}, 0 < ϱ₀ →
          (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ₀ →
            (polPhi S c F.E B - polPhi S c F.E 0).im = 0) →
          (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
            (polPhi S c F.E B - polPhi S c F.E 0).im = 0) ∧
          (SimpleLie hG → ∀ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
            (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
              polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
            (∀ b b', P b b' = P b' b) →
            (∀ b b', (P b b').im = 0) ∧ (Cover.polBeta S Q hj P).im = 0) := by
  obtain ⟨a₆, κ, ha₆, hκ, hI⟩ := minimal_sums_i G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, κ, ha₆, hκ, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a
  obtain ⟨ϱ, hϱeq, hϱ, hmem, hmin, hF⟩ := hI S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hα₀a hα₁a
  refine ⟨ϱ, hϱeq, hϱ, hmem, hmin, fun {E₀ κ'} F => ?_⟩
  obtain ⟨hAn, hU⟩ := hF F
  refine ⟨hAn, hU, fun P t ht B hB =>
    polPhi_iso_ball G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ F hAn P ht B hB,
    fun {ϱ₀} hϱ₀ h0 => minimal_sums_iv S c F.E hϱ hϱ₀ hAn h0⟩

end RetainedSmallField
end CoreLean
