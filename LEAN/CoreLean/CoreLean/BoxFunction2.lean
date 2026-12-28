module

public import CoreLean.NearDerivatives
public import CoreLean.BoxFunction1
public import CoreLean.BoxRetainedOrbit
public import CoreLean.NearActionInv

@[expose] public section

/-! # `lem:box-function`: the invariance of the two kinds of `𝖥̃`

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-function`(i): "For a term, `𝖥̃(B_{v'}) = 𝖥̃(B_v)` by the last
statement of Proposition `prop:near-derivatives`(iii). For the action the argument is that of the proposition … and the
action with the weight `h^{(j)}_z` is invariant under the gauge transformations."

The relation of the data is given on the retained bonds of `Z` only (`BoxFunction1`), and the argument of
`prop:near-derivatives`(iii) is repeated with it: by `zone_real_orbit_R` the configurations `e^{ia₀𝓗(Bᵢ)}` of the
chart agree on the bonds of `Z` up to a gauge transformation `w` with values in `G`. For a term the pair of the first on
`X` lies in `𝔘^c_j(X; α₀, α₁)` at the radius `2c₂₀q·min{α₀, α₁}`, `q = min{1, c^f_{15}/c₁₅}` (the field bound on `X` of
`prop:near-derivatives` and `field_term_facts`, as in `term_compare`), and the terms agree (`term_gauge_of_bonds`); for
the action the plaquettes of the weight lie in `Z` (`actionW_eq_of_plaq`, `actionW_gauge`).

* `invReal_term`: `InvReal` for `𝐄̃_X = nearTerm c 𝐄 X z` on the ball of the radius `min{r_I, c_I min{α₀, α₁}}`;
* `invReal_action`: `InvReal` for `B ↦ A(h, W^Z_j(B))` on the ball of the radius `min{r₃, C_dε}`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The relation of `InvReal` is that of the moved data of `zone_real_orbit_R`, the reference data being trivial. -/
lemma rel_moved {S : SeqDom} {hG : G.LieInput} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (B₁ B₂ : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG)
    (g : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ)
    (hrel : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      g (bondMinus _ cb) * expU (Complex.I • (B₁ cb : Mat)) * (g (bondPlus _ cb))⁻¹ =
        expU (Complex.I • (B₂ cb : Mat))) :
    ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      gaugeLayerData (zoneT S Q Z j hj) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) (dataL hG _ B₁)) g cb =
        retainedBackgroundMovedData (zoneV0 S Q Z j hj) (dataL hG _ B₂) cb := by
  intro cb hcb
  rw [zoneV0_one (G := G) (hG := hG) S Q Z hj]
  show g (bondMinus (zoneT S Q Z j hj) cb) * (expU (Complex.I • (B₁ cb : Mat)) * 1) *
    (g (bondPlus (zoneT S Q Z j hj) cb))⁻¹ = expU (Complex.I • (B₂ cb : Mat)) * 1
  rw [mul_one, mul_one]
  exact hrel cb hcb

open Classical in
/-- **The invariance of the terms** (see the module documentation). -/
theorem invReal_term (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a cI rI : ℝ, 0 < a ∧ 0 < cI ∧ 0 < rI ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      InvReal Q Z j (hjn.trans hnk) (min rI (cI * min α₀ α₁)) (nearTerm c T.E X z) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆f, c₁₅f, ha₆f, hc₁₅f, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_real_orbit_R G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = min 1 (c₁₅f / c₁₅) := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqd]; exact lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := by rw [hqd]; exact min_le_left _ _
  have hqc : c₁₅ * q ≤ c₁₅f := by
    have : q ≤ c₁₅f / c₁₅ := by rw [hqd]; exact min_le_right _ _
    rw [le_div_iff₀ hc₁₅] at this; linarith only [this]
  refine ⟨min a₆ a₆f, 2 * c₂₀ * q, min r₃ (P₀.C_d * (P₀.aV1' / P₀.C_d')), lt_min ha₆ ha₆f, by positivity,
    lt_min hr₃ (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c X hXl hfar α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz
    B₁ B₂ hB₁ hB₂ hn₁ hn₂ g hg hrel
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans (min_le_left _ _)
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans (min_le_left _ _)
  have hα₀f : α₀ ≤ a₆f := hα₀a.trans (min_le_right _ _)
  have hα₁f : α₁ ≤ a₆f := hα₁a.trans (min_le_right _ _)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hmn6 : min α₀ α₁ ≤ a₆ := (min_le_left _ _).trans hα₀6
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hr₁ : ‖B₁‖ < min r₃ (P₀.C_d * (P₀.aV1' / P₀.C_d')) := hn₁.trans_le (min_le_left _ _)
  have hr₂ : ‖B₂‖ < min r₃ (P₀.C_d * (P₀.aV1' / P₀.C_d')) := hn₂.trans_le (min_le_left _ _)
  have hq₁ : ‖B₁‖ < 2 * c₂₀ * (q * min α₀ α₁) := by
    have := hn₁.trans_le (min_le_right _ _); linarith only [this]
  -- the configurations of the chart are gauge transforms of each other on the bonds of `Z`
  obtain ⟨w, hwG, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ c (dataL hG _ B₁) (dataL hG _ B₂) hB₁ hB₂
    (by rw [norm_dataL]; exact hr₁.le.trans (min_le_left _ _))
    (by rw [norm_dataL]; exact hr₂.le.trans (min_le_left _ _))
    (by rw [norm_dataL, hCdQ]; exact hr₁.trans_le (min_le_right _ _))
    (by rw [norm_dataL, hCdQ]; exact hr₂.trans_le (min_le_right _ _)) g hg (rel_moved Q Z _ B₁ B₂ g hrel)
  have hYW : ∀ b ∈ supportBondSet S (S.ef ⁻¹' Z), zoneE c (dataL hG _ B₂) b.1 b.2 =
      ((zoneE c (dataL hG _ B₁)).gauge w) b.1 b.2 := fun b hb => by
    have h := congrFun hW ⟨b, hb⟩
    have hv : supportedConfigValue (zoneT S Q Z j (hjn.trans hnk)) ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j (hjn.trans hnk)) ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)
          (zoneE (S := S) c (dataL hG _ B₁) : Config N (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk)))))
          b.1 b.2 = zoneE c (dataL hG _ B₁) b.1 b.2 := by
      unfold supportedConfigValue
      exact dite_eq_left_of_eq_true (eq_true hb)
    exact h.trans (congrArg (fun M => w b.2 * M * (w (b.2 + unit (SequenceAverages.N0 S) b.1))⁻¹) hv)
  -- the pair of the first configuration on `X` lies in the domain of the term
  obtain ⟨hfld, -, -⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c
  have hα' : 0 < q * min α₀ α₁ := by positivity
  have hα'6 : q * min α₀ α₁ ≤ a₆ := (mul_le_of_le_one_left hmn0.le hq1).trans hmn6
  obtain ⟨-, hx, -⟩ := hfld (X' := X) hfar (α₀ := q * min α₀ α₁) (α₁ := q * min α₀ α₁) (Sb := 0) hα' hα'
    hα'6 hα'6 (fun _ => 0) (fun _ _ => ⟨analyticAt_const, by simp⟩)
  rw [min_self] at hx
  have hp₁ : restrictPair S X (zoneE c (dataL hG _ B₁)) (current (aC S) hG (zoneE c (dataL hG _ B₁))) ∈
      T.dom.set X := by
    have hxB' : xNormF S X j Q.βd (liftForm hG (zoneHK c B₁)) ≤ c₁₅f * min α₀ α₁ :=
      (hx B₁ hq₁).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hqc hmn0.le)
    have h := (hFT S Q hSL hSame hϱ hM (hjn.trans hnk) hα₀ hα₁ hα₀f hα₁f T X hXl z hz (zoneHK c B₁)
      (fieldBounds_of_xNormF S hxB')).1
    rw [zoneE_eq c (by rw [hCdQ]; exact hr₁.trans_le (min_le_right _ _))]
    exact h
  exact term_gauge_of_bonds S T hXl hz (zoneE c (dataL hG _ B₁)) (zoneE c (dataL hG _ B₂)) w hwG hComplex hYW
    (interior_of_far S Q hM (hj1.trans hjn) hfar) hp₁
    (zoneE_pair_real c X (by rw [hCdQ]; exact hr₁.trans_le (min_le_right _ _)) hB₁)

open Classical in
/-- **The invariance of the action terms** (see the module documentation). -/
theorem invReal_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j hj) (h : Site (SequenceAverages.N0 S) → ℝ),
      (∀ x, h x ≠ 0 → ∀ μ ν : Fin 4, S.ef x ∈ Z ∧ S.ef (x + unit _ μ) ∈ Z ∧ S.ef (x + unit _ ν) ∈ Z ∧
        S.ef (x + unit _ μ + unit _ ν) ∈ Z) →
      InvReal Q Z j hj (min r₃ (Q.P.C_d * cubeEps S Q)) (fun B => actionW h (zoneE c (dataL hG _ B))) := by
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_real_orbit_R G hG hGc hconn R₀ P₀ hP₀
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c h hcorner B₁ B₂ hB₁ hB₂ hn₁ hn₂ g hg hrel
  obtain ⟨w, -, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj hZ c (dataL hG _ B₁) (dataL hG _ B₂) hB₁ hB₂
    (by rw [norm_dataL]; exact hn₁.le.trans (min_le_left _ _)) (by rw [norm_dataL]; exact hn₂.le.trans (min_le_left _ _))
    (by rw [norm_dataL]; exact hn₁.trans_le (min_le_right _ _)) (by rw [norm_dataL]; exact hn₂.trans_le (min_le_right _ _))
    g hg (rel_moved Q Z hj B₁ B₂ g hrel)
  have hYW : ∀ b ∈ supportBondSet S (S.ef ⁻¹' Z), zoneE c (dataL hG _ B₂) b.1 b.2 =
      ((zoneE c (dataL hG _ B₁)).gauge w) b.1 b.2 := fun b hb => by
    have h := congrFun hW ⟨b, hb⟩
    have hv : supportedConfigValue (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c (dataL hG _ B₁) : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
          b.1 b.2 = zoneE c (dataL hG _ B₁) b.1 b.2 := by
      unfold supportedConfigValue
      exact dite_eq_left_of_eq_true (eq_true hb)
    exact h.trans (congrArg (fun M => w b.2 * M * (w (b.2 + unit (SequenceAverages.N0 S) b.1))⁻¹) hv)
  refine (actionW_eq_of_plaq h ((zoneE c (dataL hG _ B₁)).gauge w) (zoneE c (dataL hG _ B₂))
    fun x hx μ ν => ?_).trans (actionW_gauge h _ w)
  obtain ⟨c1, c2, c3, c4⟩ := hcorner x hx μ ν
  have c4' : S.ef (x + unit _ ν + unit _ μ) ∈ Z := by rw [add_right_comm]; exact c4
  exact plaq_eq_of_bonds _ _ μ ν x (hYW (μ, x) ⟨c1, c2⟩) (hYW (ν, x + unit _ μ) ⟨c2, c4⟩)
    (hYW (μ, x + unit _ ν) ⟨c3, c4'⟩) (hYW (ν, x) ⟨c1, c3⟩)

end RetainedSmallField
end CoreLean

end
