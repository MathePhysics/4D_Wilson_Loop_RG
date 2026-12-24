module

public import CoreLean.DT5

@[expose] public section

/-! # `cor:direct-terms`, with common constants

Part (i) (`direct_terms_i`) and the last statement (`direct_terms_last`) with the same `a₆` and `α₂ = c₁₅min{α₀, α₁}`,
which is how they are used together: their statements as propositions in the constants (`DirectTermsI`,
`DirectTermsLast`), both monotone (smaller `a₆` and `c₁₅` keep them, with the bound of (i) read at the smaller `c₁₅`),
and the corollary (`cor_direct_terms`); parts (ii) and (iii) are `FieldBounds.scale`, `ZetaBounds.scale`, and
`direct_terms_iii`, without constants.
* `DirectTermsI`, `DirectTermsLast`, `DirectTermsI.mono`, `DirectTermsLast.mono`, `cor_direct_terms`. -/

open Set Metric Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The statement of `cor:direct-terms`(i) with the constants `a₆` and `c₁₅`. -/
def DirectTermsI (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (a₆ c₁₅ : ℝ) : Prop :=
  ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {h c : ℝ}, 0 < h → 0 ≤ c → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ →
      -- the bound, the vanishing, and the invariance
      (∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
        PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
        ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) →
          FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H → ∀ {t : ℂ}, ‖t‖ ≤ 1 →
        ‖directTerm S hG T.E z q H ζ t‖ ≤
            3 * (1 + 3 * c) * (h / (c₁₅ * min α₀ α₁)) * (E₀ * Real.exp (-κ * linearSize S j X)) ∧
          ((∀ x ∈ fineSet S X, ζ x = 0) → directTerm S hG T.E z q H ζ t = 0) ∧
          ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
            directTerm S hG T.E z (gaugePair S u q) (AdF1 u H) ζ t = directTerm S hG T.E z q H ζ t) ∧
      -- the holomorphy
      ∀ {m : ℕ} (cc : Fin m → ℂ) (rr : Fin m → ℝ) (qf : (Fin m → ℂ) → PairOn (N := N) S X)
        (Hf : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 S)) (tf : (Fin m → ℂ) → ℂ),
        DifferentiableOn ℂ (fun w => pairCoords S (qf w)) (polydisc cc rr) →
        DifferentiableOn ℂ Hf (polydisc cc rr) → DifferentiableOn ℂ tf (polydisc cc rr) →
        (∀ w ∈ polydisc cc rr, (∃ (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat),
          PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (qf w) U A' ∧
          FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h (Hf w)) ∧
          (∀ μ x, Hf w μ x ∈ G.lieC) ∧ ‖tf w‖ ≤ 1) →
        DifferentiableOn ℂ (fun w => directTerm S hG T.E z (qf w) (Hf w) ζ (tf w)) (polydisc cc rr)

/-- The last statement of `cor:direct-terms` with the constants `a₆` and `c₁₅`. -/
def DirectTermsLast (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (a₆ c₁₅ : ℝ) : Prop :=
  ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {U₁ Un : Config N (SequenceAverages.N0 S)}, (∀ μ x, U₁ μ x ∈ G.carrier) →
    ∀ {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (currentPair S hG X U₁) U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lie) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    (∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧ Un = (expMul (aC S) H U₁).gauge u) →
    ∀ {ι : Type} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ), (∀ i, ZetaBounds S X j c (ζ i)) →
      (∀ y, ∑ i, ζ i y = 1) →
      T.E X (currentPair S hG X Un) z - T.E X (currentPair S hG X U₁) z =
        ∑ i, ∫ t in (0 : ℝ)..1, directTerm S hG T.E z (currentPair S hG X U₁) H (ζ i) t

/-- **(i) holds with smaller constants.** -/
theorem DirectTermsI.mono {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
    {a₆ c₁₅ a₆' c₁₅' : ℝ} (h : DirectTermsI G hG R₀ P₀ a₆ c₁₅) (ha : a₆' ≤ a₆) (hc : c₁₅' ≤ c₁₅)
    (hc' : 0 < c₁₅') : DirectTermsI G hG R₀ P₀ a₆' c₁₅' := by
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz h' c hh hc0 hhα ζ hζ
  have hm : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁
  have hhα' : h' ≤ c₁₅ * min α₀ α₁ / 3 :=
    hhα.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hm) (by norm_num))
  obtain ⟨hpart, hholo⟩ := h S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans ha) (hα₁a.trans ha) T hX hz hh hc0 hhα' hζ
  refine ⟨fun hq H hH hF t ht => ?_, hholo⟩
  obtain ⟨hb, hv, hi⟩ := hpart hq hH hF ht
  refine ⟨?_, hv, hi⟩
  have hm1 : 0 < c₁₅' * min α₀ α₁ := by linarith only [hh, hhα]
  have hm2 : 0 < c₁₅ * min α₀ α₁ := by linarith only [hh, hhα']
  have hK : 0 < 3 * (1 + 3 * c) * (h' / (c₁₅ * min α₀ α₁)) := mul_pos (by linarith only [hc0]) (div_pos hh hm2)
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) := (mul_nonneg_iff_of_pos_left hK).1 ((norm_nonneg _).trans hb)
  refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith only [hc0])) hE)
  exact div_le_div_of_nonneg_left hh.le hm1 (mul_le_mul_of_nonneg_right hc hm)

/-- **The last statement holds with smaller constants.** -/
theorem DirectTermsLast.mono {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
    {a₆ c₁₅ a₆' c₁₅' : ℝ} (h : DirectTermsLast G hG R₀ P₀ a₆ c₁₅) (ha : a₆' ≤ a₆) (hc : c₁₅' ≤ c₁₅) :
    DirectTermsLast G hG R₀ P₀ a₆' c₁₅' := by
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ Un hU₁ U A' hq H hH h' c hh hc0 hhα
  have hm : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁
  exact h S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans ha) (hα₁a.trans ha) T hX hz hU₁ hq hH hh hc0
    (hhα.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hm) (by norm_num)))

/-- **`cor:direct-terms`**: (i) and the last statement with common constants `a₆` and `c₁₅`. -/
theorem cor_direct_terms (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ DirectTermsI G hG R₀ P₀ a₆ c₁₅ ∧ DirectTermsLast G hG R₀ P₀ a₆ c₁₅ := by
  obtain ⟨a₁, c₁, ha₁, hc₁, hI⟩ := direct_terms_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, ha₂, hc₂, hL⟩ := direct_terms_last G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min a₁ a₂, min c₁ c₂, lt_min ha₁ ha₂, lt_min hc₁ hc₂, ?_, ?_⟩
  · exact DirectTermsI.mono (G := G) (c₁₅ := c₁) (a₆ := a₁) hI (min_le_left _ _) (min_le_left _ _) (lt_min hc₁ hc₂)
  · exact DirectTermsLast.mono (G := G) (c₁₅ := c₂) (a₆ := a₂) hL (min_le_right _ _) (min_le_right _ _)

end RetainedSmallField
end CoreLean

end
