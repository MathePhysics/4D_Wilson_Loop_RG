module

public import CoreLean.BoxFunction5

@[expose] public section

/-! # The pairs at which the box functions read their terms

BALABAN_CORE.tex, `lem:box-function`(i): the box function `𝐄̃_X(B)` of a term reads the term at the pair of the
configuration `e^{ia₀𝓗(B)}` of the chart, restricted to `X`, and this pair lies in the space `𝔘^c_j(X; α₀, α₁)` of the term
for `‖B‖ < 2c₂₀ min{α₀, α₁}`: the field bound of `prop:near-derivatives` on `X` and `field_term_facts` (as in the proof of
`invReal_term`). It is needed where two terms are known to correspond at the pairs of the space only.
* `zone_pair_mem`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N]

/-- **The pair of the box function lies in the space of the term** (see the module documentation). -/
theorem zone_pair_mem (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a c₂₀ : ℝ, 0 < a ∧ 0 < c₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (_ : RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
    ∀ B : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG, ‖B‖ < 2 * c₂₀ * min α₀ α₁ →
      ‖B‖ < Q.P.C_d * cubeEps S Q →
      restrictPair S X (zoneE c (dataL hG _ B)) (current (aC S) hG (zoneE c (dataL hG _ B))) ∈ pairSpace₂ Q j X α₀ α₁ := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆f, c₁₅f, ha₆f, hc₁₅f, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = min 1 (c₁₅f / c₁₅) := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqd]; exact lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := by rw [hqd]; exact min_le_left _ _
  have hqc : c₁₅ * q ≤ c₁₅f := by
    have : q ≤ c₁₅f / c₁₅ := by rw [hqd]; exact min_le_right _ _
    rw [le_div_iff₀ hc₁₅] at this; linarith only [this]
  refine ⟨min a₆ a₆f, c₂₀ * q, lt_min ha₆ ha₆f, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c X hXl hfar α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz B hB hBr
  have hα₀f : α₀ ≤ a₆f := hα₀a.trans (min_le_right _ _)
  have hα₁f : α₁ ≤ a₆f := hα₁a.trans (min_le_right _ _)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hmn6 : min α₀ α₁ ≤ a₆ := (min_le_left _ _).trans (hα₀a.trans (min_le_left _ _))
  have hq₁ : ‖B‖ < 2 * c₂₀ * (q * min α₀ α₁) := by linarith only [hB]
  obtain ⟨hfld, -, -⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c
  have hα' : 0 < q * min α₀ α₁ := by positivity
  have hα'6 : q * min α₀ α₁ ≤ a₆ := (mul_le_of_le_one_left hmn0.le hq1).trans hmn6
  obtain ⟨-, hx, -⟩ := hfld (X' := X) hfar (α₀ := q * min α₀ α₁) (α₁ := q * min α₀ α₁) (Sb := 0) hα' hα'
    hα'6 hα'6 (fun _ => 0) (fun _ _ => ⟨analyticAt_const, by simp⟩)
  rw [min_self] at hx
  have hxB' : xNormF S X j Q.βd (liftForm hG (zoneHK c B)) ≤ c₁₅f * min α₀ α₁ :=
    (hx B hq₁).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hqc hmn0.le)
  have h := (hFT S Q hSL hSame hϱ hM (hjn.trans hnk) hα₀.le hα₁.le hα₀f hα₁f T X hXl z hz (zoneHK c B)
    (fieldBounds_of_xNormF S hxB')).1
  rw [zoneE_eq c hBr]
  exact h

end RetainedSmallField
end CoreLean
