module

public import CoreLean.NearTermCompare
public import CoreLean.NearDerivIIIComplex

@[expose] public section

/-! # The terms of the torus and of the cube agree through the data map

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "the pairs agree on `X ⊂ □^{∼2}`
up to this gauge transformation, the currents at the interior bonds of `X` being formed from plaquettes in `□₀`. So
`𝐄(X, U_j(e^{iB}), z) = 𝐄̃_{X,z}(𝓑(B))` for real `B`, and by holomorphy for complex `B`."

For `X ∈ 𝐃_j`, `X ⊂ □^{∼2}`, `z ∈ T^{(j)} ∩ X`, and small real `B`: the data `𝓑(B)` are real (`calB_real`) and small
(`calB_small`), and they are the data of `e^{ia₀𝓗(B)}` on the retained bonds of `□₀` (`calB_data`); so the
configurations of the two charts agree on the bonds of `□₀` up to a gauge transformation `w` with values in `G`
(`torus_cube_orbit_data`). The bonds of `X` are interior bonds of `□₀` (`cube2_far`, `interior_of_far`), and the pair of
the torus configuration on `X` lies in `𝔘^c_j(X; α₀, α₁)` (`field_term_facts`, with the bound of the field on `X` of
`prop:near-derivatives`(v) at the radius `α' = min{1, c^f_{15}/c₁₅}·min{α₀, α₁}`), so that the terms agree
(`term_gauge_of_bonds`). Both sides are holomorphic in `B` on the ball of the radius `min{r₀, κ min{α₀, α₁}}`
(`prop:near-derivatives`(ii) for the two charts, `calB_facts`), so they agree there (`real_points_lieC`):
`term_compare`.
* `cube_torus_gauge`, `term_compare`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The configurations of the two charts agree on the bonds of `□₀` up to a gauge transformation** at the data `B`
and `𝓑(B)`, for small real `B` (`calB_real`, `calB_small`, `calB_data`, `torus_cube_orbit_data`). -/
theorem cube_torus_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c_u : ZoneChart S Q univ j hj) (c : ZoneChart S Q (cube0 S n k) j hj)
      (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < r₀ →
    ∃ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      ∀ b ∈ supportBondSet S (S.ef ⁻¹' cube0 S n k),
        zoneE c (calB (k := k) c_u B) b.1 b.2 = ((zoneE c_u (dataL hG _ B)).gauge w) b.1 b.2 := by
  classical
  obtain ⟨ρ, M, hρ, hM, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rR, hrR, hReal⟩ := calB_real G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₄, hr₄, hTCO⟩ := torus_cube_orbit_data G hG hGc hconn R₀ P₀ hP₀
  have hM1 : 0 < M + 1 := by linarith only [hM]
  have hMρ : 0 ≤ M / ρ := by positivity
  refine ⟨min (min ρ rR) (min r₄ (min (r₄ * ρ / (M + 1)) (ρ ^ 2 / (2 * (M + 1))))),
    lt_min (lt_min hρ hrR) (lt_min hr₄ (lt_min (by positivity) (by positivity))), ?_⟩
  intro S Q hSL hSame hϱ hM' hβd n hn k j hj1 hjn hj c_u c B hBl hBr
  set r := min (min ρ rR) (min r₄ (min (r₄ * ρ / (M + 1)) (ρ ^ 2 / (2 * (M + 1))))) with hrd
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hrR' : r ≤ rR := (min_le_left _ _).trans (min_le_right _ _)
  have hr₄' : r ≤ r₄ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₄'' : M / ρ * r ≤ r₄ := by
    have h1 : r ≤ r₄ * ρ / (M + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc M / ρ * r ≤ M / ρ * (r₄ * ρ / (M + 1)) := mul_le_mul_of_nonneg_left h1 hMρ
      _ = r₄ * (M / (M + 1)) := by field_simp
      _ ≤ r₄ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM1).2 (by linarith)) hr₄.le
      _ = r₄ := mul_one _
  obtain ⟨hρC, hBf⟩ := hCB S Q hSL hSame hϱ hM' hβd hn k hj1 hjn hj c_u
  have hrC : M / ρ * r < Q.P.C_d * cubeEps S Q := by
    have h1 : r ≤ ρ ^ 2 / (2 * (M + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : M / ρ * r ≤ ρ / 2 := by
      calc M / ρ * r ≤ M / ρ * (ρ ^ 2 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h1 hMρ
        _ = ρ / 2 * (M / (M + 1)) := by field_simp
        _ ≤ ρ / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM1).2 (by linarith)) (by positivity)
        _ = ρ / 2 := mul_one _
    linarith only [h2, hρC, hρ]
  have hZc := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcolZ, hRMZ, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM' hj1 hj hZc
  have hBρ : ‖B‖ < ρ := hBr.trans_le hrρ
  obtain ⟨-, -, -, hdef⟩ := hBf B hBρ
  have hBd : ‖dataL hG _ B‖ = ‖B‖ := norm_dataL hG _ B
  have hBC : ‖B‖ < Q.P.C_d * cubeEps S Q := hBρ.trans hρC
  have hsm : ‖calB (k := k) c_u B‖ ≤ M / ρ * ‖B‖ :=
    calB_small c_u (fun B' hB' => (hBf B' hB').1) (fun B' hB' => (hBf B' hB').2.1) B hBρ
  have hsm' : M / ρ * ‖B‖ ≤ M / ρ * r := mul_le_mul_of_nonneg_left hBr.le hMρ
  have hreal := hReal S Q hSL hSame hϱ hM' hβd hn k hj1 hjn hj c_u B hBl (hBr.trans_le hrR')
  have hdata := calB_data (k := k) c_u B hcolZ hRMZ hdef
  obtain ⟨w, hwG, hW⟩ := hTCO S Q hSL hSame hϱ hM' hj1 hj hZc c_u c (dataL hG _ B) (calB (k := k) c_u B)
    (fun cb => hBl cb) hreal (by rw [hBd]; exact hBr.le.trans hr₄') (hsm.trans (hsm'.trans hr₄''))
    (by rw [hBd]; exact hBC) ((hsm.trans hsm').trans_lt hrC) hdata
  refine ⟨w, hwG, fun b hb => ?_⟩
  have h := congrFun hW ⟨b, hb⟩
  have hv : supportedConfigValue (zoneT S Q (cube0 S n k) j hj) ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' cube0 S n k)
      (restrictSupport (zoneT S Q (cube0 S n k) j hj) ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' cube0 S n k)
        (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj))))
        b.1 b.2 = zoneE c_u (dataL hG _ B) b.1 b.2 := by
    unfold supportedConfigValue
    exact dite_eq_left_of_eq_true (eq_true hb)
  exact h.trans (congrArg (fun M => w b.2 * M * (w (b.2 + unit (SequenceAverages.N0 S) b.1))⁻¹) hv)

open Classical in
/-- **The terms of the torus and of the cube agree through the data map** (see the module documentation). -/
theorem term_compare (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a κ r₀ : ℝ, 0 < a ∧ 0 < κ ∧ 0 < r₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c_u : ZoneChart S Q univ j hj) (c : ZoneChart S Q (cube0 S n k) j hj)
      {α₀ α₁ E₀ κ' : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ') {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      X ⊆ cube2 S n k → ∀ z ∈ S.TL j ∩ X,
    ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < min r₀ (κ * min α₀ α₁) →
      nearTerm c T.E X z (projL hG (calB (k := k) c_u B)) = nearTerm c_u T.E X z B := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆f, c₁₅f, ha₆f, hc₁₅f, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨ρ, M, hρ, hM, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rG, hrG, hCTG⟩ := cube_torus_gauge G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  -- the constants
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = min 1 (c₁₅f / c₁₅) := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqd]; exact lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := by rw [hqd]; exact min_le_left _ _
  have hqc : c₁₅ * q ≤ c₁₅f := by
    have : q ≤ c₁₅f / c₁₅ := by rw [hqd]; exact min_le_right _ _
    rw [le_div_iff₀ hc₁₅] at this; linarith only [this]
  have hM1 : 0 < M + 1 := by linarith only [hM]
  have hMρ : 0 ≤ M / ρ := by positivity
  refine ⟨min a₆ a₆f, 2 * c₂₀ * q * min 1 (ρ / (M + 1)),
    min ρ rG, lt_min ha₆ ha₆f, mul_pos (by positivity) (lt_min one_pos (by positivity)), lt_min hρ hrG, ?_⟩
  intro S Q hSL hSame hϱ hM' hβd n hn k j hj1 hjn hj c_u c α₀ α₁ E₀ κ' hα₀ hα₁ hα₀a hα₁a T X hXl hX2 z hz
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans (min_le_left _ _)
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans (min_le_left _ _)
  have hα₀f : α₀ ≤ a₆f := hα₀a.trans (min_le_right _ _)
  have hα₁f : α₁ ≤ a₆f := hα₁a.trans (min_le_right _ _)
  set mn := min α₀ α₁ with hmn
  have hmn0 : 0 < mn := lt_min hα₀ hα₁
  have hmn6 : mn ≤ a₆ := (min_le_left _ _).trans hα₀6
  have hnk : n ≤ S.k := by omega
  have hU := isCubeUnion_univ S S.mM (j - 1)
  have hZc := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  have hfar : ∀ p ∈ X, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w :=
    fun p hp w hw => cube2_far S hnk k p (hX2 hp) w hw
  -- the terms of the two charts are holomorphic
  have hTu := ((hND S Q hSL hSame hϱ hM' hβd (n := j) hj hj1 le_rfl hU c_u).2.2 hXl
    (fun _ _ w hw => absurd (mem_univ w) hw) hα₀ hα₁ hα₀6 hα₁6 T z hz)
  have hTc := ((hND S Q hSL hSame hϱ hM' hβd (n := n) hnk hj1 hjn hZc c).2.2 hXl hfar hα₀ hα₁ hα₀6 hα₁6 T z hz)
  obtain ⟨-, -, hAu, -⟩ := hTu
  obtain ⟨-, -, hAc, -⟩ := hTc
  -- the field bound of the torus chart on `X`, at the radius `α' = q·min{α₀, α₁}`
  have hα' : 0 < q * mn := by positivity
  have hα'6 : q * mn ≤ a₆ := (mul_le_of_le_one_left hmn0.le hq1).trans hmn6
  obtain ⟨hlt', hx, -⟩ := (hND S Q hSL hSame hϱ hM' hβd (n := j) hj hj1 le_rfl hU c_u).1 (X' := X)
    (fun _ _ w hw => absurd (mem_univ w) hw) (α₀ := q * mn) (α₁ := q * mn) (Sb := 0) hα' hα' hα'6 hα'6
    (fun _ => 0) (fun _ _ => ⟨analyticAt_const, by simp⟩)
  rw [min_self] at hlt' hx
  obtain ⟨hρC, hBf⟩ := hCB S Q hSL hSame hϱ hM' hβd hn k hj1 hjn hj c_u
  obtain ⟨hcolZ, hRMZ, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM' hj1 hj hZc
  -- the radius and its consequences
  set r := min (min ρ rG) (2 * c₂₀ * q * min 1 (ρ / (M + 1)) * mn) with hrd
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hrG' : r ≤ rG := (min_le_left _ _).trans (min_le_right _ _)
  have hrκ : r ≤ 2 * c₂₀ * q * min 1 (ρ / (M + 1)) * mn := min_le_right _ _
  have hr2 : r ≤ 2 * c₂₀ * (q * mn) := by
    have hm1 : min 1 (ρ / (M + 1)) ≤ 1 := min_le_left _ _
    calc r ≤ 2 * c₂₀ * q * min 1 (ρ / (M + 1)) * mn := hrκ
      _ ≤ 2 * c₂₀ * q * 1 * mn := by gcongr
      _ = 2 * c₂₀ * (q * mn) := by ring
  have hr2' : r ≤ 2 * c₂₀ * mn :=
    hr2.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hmn0.le hq1) (by positivity))
  have hrc : M / ρ * r ≤ 2 * c₂₀ * mn * (M / (M + 1)) := by
    have h1 : min 1 (ρ / (M + 1)) ≤ ρ / (M + 1) := min_le_right _ _
    calc M / ρ * r ≤ M / ρ * (2 * c₂₀ * q * (ρ / (M + 1)) * mn) :=
          mul_le_mul_of_nonneg_left (hrκ.trans (by gcongr)) hMρ
      _ = 2 * c₂₀ * mn * q * (M / (M + 1)) := by field_simp
      _ ≤ 2 * c₂₀ * mn * 1 * (M / (M + 1)) := by gcongr
      _ = 2 * c₂₀ * mn * (M / (M + 1)) := by ring
  have hrc' : ∀ t : ℝ, 0 ≤ t → t < r → M / ρ * t < 2 * c₂₀ * mn := fun t ht htr => by
    have hM' : M / (M + 1) < 1 := (div_lt_one hM1).2 (by linarith)
    have h1 : M / ρ * t ≤ M / ρ * r := mul_le_mul_of_nonneg_left htr.le hMρ
    have h2 : 2 * c₂₀ * mn * (M / (M + 1)) < 2 * c₂₀ * mn := by
      have : 0 < 2 * c₂₀ * mn := by positivity
      nlinarith only [this, hM']
    linarith only [h1, hrc, h2]
  -- the identity at the real data
  have hRe : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < r →
      nearTerm c T.E X z (projL hG (calB (k := k) c_u B)) = nearTerm c_u T.E X z B := by
    intro B hBl hBr
    have hBρ : ‖B‖ < ρ := hBr.trans_le hrρ
    obtain ⟨-, -, hmem, -⟩ := hBf B hBρ
    have hBC : ‖B‖ < Q.P.C_d * cubeEps S Q := hBρ.trans hρC
    obtain ⟨w, hwG, hYW⟩ := hCTG S Q hSL hSame hϱ hM' hβd hn k hj1 hjn hj c_u c B hBl (hBr.trans_le hrG')
    -- the pair of the torus configuration on `X`
    have hp₁ : restrictPair S X (zoneE c_u (dataL hG _ B)) (current (aC S) hG (zoneE c_u (dataL hG _ B))) ∈
        T.dom.set X := by
      have hxB := hx B (hBr.trans_le hr2)
      have hxB' : xNormF S X j Q.βd (liftForm hG (zoneHK c_u B)) ≤ c₁₅f * mn :=
        hxB.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hqc hmn0.le)
      have h := (hFT S Q hSL hSame hϱ hM' hj hα₀ hα₁ hα₀f hα₁f T X hXl z hz (zoneHK c_u B)
        (fieldBounds_of_xNormF S hxB')).1
      rw [zoneE_eq c_u hBC]
      exact h
    have hterm := term_gauge_of_bonds S T hXl hz (zoneE c_u (dataL hG _ B)) (zoneE c (calB (k := k) c_u B)) w hwG
      hComplex hYW (interior_of_far S Q hM' (hj1.trans hjn) hfar) hp₁ (zoneE_pair_real c_u X hBC hBl)
    have hdl : dataL hG _ (projL hG (calB (k := k) c_u B)) = calB (k := k) c_u B := by
      rw [dataL_eq_liftL, liftL_projL hG hmem]
    unfold nearTerm
    rw [hdl]
    exact hterm
  -- the identity on the ball
  intro B hB
  have hB' : ‖B‖ < r := hB.trans_le (le_of_eq (by rw [hrd]))
  have key := real_points_lieC G hGc hG (D := ball 0 r)
    (V := {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG | (∀ c, (B c : Mat) ∈ G.lie) ∧ ‖B‖ < r})
    isOpen_ball (convex_ball 0 r) (fun B hB => mem_ball_zero_iff.2 hB.2) (fun B hB => hB.1)
    (fun B₀ hB₀ => ⟨r - ‖B₀‖, by linarith only [hB₀.2], fun B hB hBn => ⟨hB, by
      have := norm_le_insert' B B₀
      linarith only [this, hBn]⟩⟩)
    ⟨0, fun c => G.zero_mem_lie, by rw [norm_zero]; exact lt_of_le_of_lt (norm_nonneg B) hB'⟩
    (F := fun B => nearTerm c T.E X z (projL hG (calB (k := k) c_u B)) - nearTerm c_u T.E X z B)
    (fun B hB => by
      rw [mem_ball_zero_iff] at hB
      have hBρ : ‖B‖ < ρ := hB.trans_le hrρ
      obtain ⟨hAnB, -, hmem, -⟩ := hBf B hBρ
      have hsm : ‖calB (k := k) c_u B‖ ≤ M / ρ * ‖B‖ :=
        calB_small c_u (fun B' hB' => (hBf B' hB').1) (fun B' hB' => (hBf B' hB').2.1) B hBρ
      have hpn : ‖projL hG (calB (k := k) c_u B)‖ < 2 * c₂₀ * mn := by
        rw [← norm_liftL hG, liftL_projL hG hmem]
        exact hsm.trans_lt (hrc' ‖B‖ (norm_nonneg _) hB)
      have h1 : AnalyticAt ℂ (fun B' => projL hG (calB (k := k) c_u B')) B :=
        AnalyticAt.comp (g := ⇑(projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG)) (f := calB (k := k) c_u)
          ((projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).analyticAt (calB (k := k) c_u B)) hAnB
      have h2 : AnalyticAt ℂ (fun B' => nearTerm c T.E X z (projL hG (calB (k := k) c_u B'))) B :=
        AnalyticAt.comp (g := nearTerm c T.E X z) (f := fun B' => projL hG (calB (k := k) c_u B')) (hAc _ hpn).1 h1
      exact (h2.sub (hAu B (hB.trans_le hr2')).1).differentiableAt.differentiableWithinAt)
    (fun B hB => by rw [sub_eq_zero]; exact hRe B hB.1 hB.2)
  exact sub_eq_zero.1 (key B (mem_ball_zero_iff.2 hB'))

end RetainedSmallField
end CoreLean

end
