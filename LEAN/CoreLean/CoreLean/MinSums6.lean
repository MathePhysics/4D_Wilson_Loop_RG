module

public import CoreLean.MinSums1

@[expose] public section

/-! # `lem:minimal-sums`(i), MS6: the pairs of every minimal configuration lie in the spaces

BALABAN_CORE.tex, `lem:minimal-sums`(i): "every minimal configuration `U` of `𝖲_j` for `e^{iB}` has its pairs
`(U|_X, J(U)|_X)` in the spaces `𝔘^c_j(X; α₀, α₁)`", for real `B` with `‖B‖_∞ < ϱ`.

Proof: a minimal configuration of `fullSeq S j` for `e^{iB}` is `(e^{ia₀𝓗_j(B)})^w` with `w` with values in `G`
(`zone_minimal_orbit`, with `zone_of_minimalField_full`), and `e^{ia₀𝓗_j(B)} = e^{ia₀𝐀}·id` with the `𝔤^c`-valued field
`𝐀 = 𝓗_j(B)` (`zoneE_eq`), whose bounds `eq:shift-domain` on `X` are at most `C_H‖B‖_∞` (`zone_field_linear`), hence at most
`c₁₅ min{α₀, α₁}` for `‖B‖_∞ < κ min{α₀, α₁}`, `κ = c₁₅/C_H`. So the pair of `(e^{ia₀𝐀})^w` lies in the space
(`gauge_field_pair_mem`, MS5). The radius is `min{κ min{α₀, α₁}, C_dε_*}`, with `a₆` such that `κa₆` is at most the radius
`r₃` of `zone_minimal_orbit`.
* `gauge_pairs_mem` (for every transform `(e^{ia₀𝓗_j(B)})^w`), `minimal_pairs_mem`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The pairs of the transforms of `e^{ia₀𝓗_j(B)}` by `G`-valued gauge transformations lie in the spaces**, for
`‖B‖_∞ < min{κ min{α₀, α₁}, C_dε_*}` (see the module documentation). -/
theorem gauge_pairs_mem (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ κ : ℝ, 0 < a₆ ∧ 0 < κ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ →
      ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q) →
      ∀ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) →
        ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X ((zoneE (S := S) c (dataL hG _ B)).gauge w)) := by
  classical
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hGF⟩ := gauge_field_pair_classes G hG hGc hconn R₀ P₀ hP₀
  have hFL := zone_field_linear G hG hGc hconn R₀ P₀ hP₀
  have hCH := zoneLinC_pos R₀ P₀
  refine ⟨a₆, c₁₅ / zoneLinC R₀ P₀, ha₆, div_pos hc₁₅ hCH, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a B hB w hwG X
  have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans_le (min_le_right _ _)
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  -- the bounds of the field: `C_H‖B‖ ⩽ c₁₅ min{α₀, α₁}`
  have hc : zoneLinC R₀ P₀ * ‖B‖ ≤ c₁₅ * min α₀ α₁ := by
    have h1 : zoneLinC R₀ P₀ * ‖B‖ ≤ zoneLinC R₀ P₀ * (c₁₅ / zoneLinC R₀ P₀ * min α₀ α₁) :=
      mul_le_mul_of_nonneg_left (hB.le.trans (min_le_left _ _)) hCH.le
    have e : zoneLinC R₀ P₀ * (c₁₅ / zoneLinC R₀ P₀ * min α₀ α₁) = c₁₅ * min α₀ α₁ := by field_simp
    linarith only [h1, e]
  have hFB := hFL S Q hSL hSame hϱb hM hβd hj1 hj c B hBr X
  have hFB' : FieldBounds S X j (fun _ _ => 1) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG (zoneHK c B)) :=
    ⟨hFB.sup.trans hc, hFB.grad.trans hc, hFB.holder.trans hc⟩
  rw [zoneE_eq c hBr]
  exact hGF S Q hSL hSame hϱb hM hj hα₀ hα₁ hα₀a hα₁a X (zoneHK c B) hFB' w hwG

/-- **`lem:minimal-sums`(i), the pairs of the minimal configurations** (see the module documentation). -/
theorem minimal_pairs_mem (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ κ : ℝ, 0 < a₆ ∧ 0 < κ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ →
      ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) →
        ‖B‖ < min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q) →
      ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
        MinimalField (fullSeq S j hj) hG Q.P.aV0
          (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
        ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X U) := by
  classical
  obtain ⟨a₆, κ, ha₆, hκ, hGP⟩ := gauge_pairs_mem G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_minimal_orbit G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min a₆ (r₃ / κ), κ, lt_min ha₆ (div_pos hr₃ hκ), hκ, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a B hBl hB U hU X
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    have hP₀' := hP₀
    obtain ⟨-, -, -, h, -⟩ := hP₀'
    rw [e]; exact h.le
  have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans_le (min_le_right _ _)
  have hBr' : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBr
  -- `κ min{α₀, α₁} ⩽ r₃`
  have hB₃ : ‖B‖ ≤ r₃ := by
    have h1 : min α₀ α₁ ≤ r₃ / κ := (min_le_left _ _).trans (hα₀a.trans (min_le_right _ _))
    have h2 : κ * min α₀ α₁ ≤ κ * (r₃ / κ) := mul_le_mul_of_nonneg_left h1 hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at h2
    exact (hB.le.trans (min_le_left _ _)).trans h2
  have hdata : (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) =
      fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B)
        ((zoneFullBond S Q hj).symm c') := funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
  rw [hdata] at hU
  have hUz := zone_of_minimalField_full S Q hj haV0 hU
  obtain ⟨w, hwG, hUw⟩ := hOrb S Q hSL hSame hϱb hM hj1 hj c (dataL hG _ B) hBl
    (by rw [norm_dataL]; exact hB₃) hBr' U hUz
  rw [hUw]
  show InClasses Q j X α₀ α₁ (currentPair S hG X ((zoneE (S := S) c (dataL hG _ B)).gauge w))
  exact hGP S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
    (hα₁a.trans (min_le_left _ _)) B hB w hwG X

end RetainedSmallField
end CoreLean

end
