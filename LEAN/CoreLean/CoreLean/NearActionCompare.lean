module

public import CoreLean.NearTermCompare2
public import CoreLean.NearActionInv

@[expose] public section

/-! # The action terms of the torus and of the cube agree through the data map

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison", thirdly and fourthly: "those with
`z ∈ 𝒵_□` are compared as in the second case, with `G_z` in the place of the term, the action of `U_j(e^{iB})` on `X_z`
being that of `W_j(𝓑(B))`."

For `z ∈ 𝒵_□` the corners of the plaquettes at the sites where `h_z ≠ 0` lie in `X'_z` (`corner_mem_actSet`), hence in
`□₀` (`actSet_far`); for small real `B` the configurations of the two charts agree there up to a gauge transformation
(`cube_torus_gauge`), so their plaquettes agree up to conjugation (`plaq_eq_of_bonds`) and the action terms are equal
(`actionW_eq_of_plaq`, `actionW_gauge`). Both sides are `G_z` composed with the fields of the charts, holomorphic on a
ball of a radius depending on `L` and `G` only (`actF_analyticAt`, `zoneHK_analyticAt`, `calB_facts`), so they agree there
(`real_points_lieC`): `action_compare`.
* `corner_mem_cube0`, `action_compare`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The corners of the plaquettes of the support of `h_z`, `z ∈ 𝒵_□`, lie in `□₀`.** -/
lemma corner_mem_cube0 (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hR : 2 ≤ ngR S n j) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ zBox S n k j) {x : Site (SequenceAverages.N0 S)}
    (hx : hBase S.L j z x ≠ 0) {d : Site (SequenceAverages.N0 S)} (hd : ∀ κ, Blocks.cd (d κ) ≤ 2) :
    S.ef (x + d) ∈ cube0 S n k := by
  by_contra hn'
  have h := actSet_far S hnk k hjn hR hz _ (corner_mem_actSet S hx hd) _ hn'
  rw [dist_self] at h
  have := gridSide_pos S S.mM n
  linarith

open Classical in
/-- **The action terms of the torus and of the cube agree through the data map** (see the module documentation). -/
theorem action_compare (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₁ : ℝ, 0 < r₁ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c_u : ZoneChart S Q univ j hj) (c : ZoneChart S Q (cube0 S n k) j hj), 2 ≤ ngR S n j →
    ∀ z ∈ zBox S n k j, ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < r₁ →
      actionW (hBase S.L j z) (zoneE c (dataL hG _ (projL hG (calB (k := k) c_u B)))) =
        actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B)) := by
  classical
  obtain ⟨ρ, M, hρ, hM, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rG, hrG, hCTG⟩ := cube_torus_gauge G hG hGc hconn R₀ P₀ hP₀
  have hM1 : 0 < M + 1 := by linarith only [hM]
  have hMρ : 0 ≤ M / ρ := by positivity
  refine ⟨min (min ρ rG) (ρ ^ 2 / (2 * (M + 1))), lt_min (lt_min hρ hrG) (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM' hβd n hn k j hj1 hjn hj c_u c hR z hz
  set r := min (min ρ rG) (ρ ^ 2 / (2 * (M + 1))) with hrd
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hrG' : r ≤ rG := (min_le_left _ _).trans (min_le_right _ _)
  have hnk : n ≤ S.k := by omega
  obtain ⟨hρC, hBf⟩ := hCB S Q hSL hSame hϱ hM' hβd hn k hj1 hjn hj c_u
  have hrC : ∀ t : ℝ, 0 ≤ t → t < r → M / ρ * t < Q.P.C_d * cubeEps S Q := fun t ht htr => by
    have h1 : r ≤ ρ ^ 2 / (2 * (M + 1)) := min_le_right _ _
    have h2 : M / ρ * t ≤ ρ / 2 := by
      calc M / ρ * t ≤ M / ρ * (ρ ^ 2 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (htr.le.trans h1) hMρ
        _ = ρ / 2 * (M / (M + 1)) := by field_simp
        _ ≤ ρ / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM1).2 (by linarith)) (by positivity)
        _ = ρ / 2 := mul_one _
    linarith only [h2, hρC, hρ]
  -- the corners of the plaquettes
  have hcorner : ∀ x, hBase S.L j z x ≠ 0 → ∀ μ ν : Fin 4,
      S.ef x ∈ cube0 S n k ∧ S.ef (x + unit _ μ) ∈ cube0 S n k ∧ S.ef (x + unit _ ν) ∈ cube0 S n k ∧
        S.ef (x + unit _ μ + unit _ ν) ∈ cube0 S n k := fun x hx μ ν => by
    have h0 : S.ef (x + 0) ∈ cube0 S n k := corner_mem_cube0 S hnk k hjn hR hz hx fun κ => by simp [Blocks.cd]
    rw [add_zero] at h0
    refine ⟨h0, corner_mem_cube0 S hnk k hjn hR hz hx fun κ => (cd_unit_le S μ κ).trans (by norm_num),
      corner_mem_cube0 S hnk k hjn hR hz hx fun κ => (cd_unit_le S ν κ).trans (by norm_num), ?_⟩
    rw [add_assoc]
    exact corner_mem_cube0 S hnk k hjn hR hz hx (cd_unit_add_le S μ ν)
  -- the identity at the real data
  have hRe : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < r →
      actionW (hBase S.L j z) (zoneE c (dataL hG _ (projL hG (calB (k := k) c_u B)))) =
        actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B)) := by
    intro B hBl hBr
    obtain ⟨-, -, hmem, -⟩ := hBf B (hBr.trans_le hrρ)
    obtain ⟨w, -, hYW⟩ := hCTG S Q hSL hSame hϱ hM' hβd hn k hj1 hjn hj c_u c B hBl (hBr.trans_le hrG')
    have hdl : dataL hG _ (projL hG (calB (k := k) c_u B)) = calB (k := k) c_u B := by
      rw [dataL_eq_liftL, liftL_projL hG hmem]
    rw [hdl]
    refine (actionW_eq_of_plaq _ ((zoneE c_u (dataL hG _ B)).gauge w) (zoneE c (calB (k := k) c_u B))
      fun x hx μ ν => ?_).trans (actionW_gauge _ _ w)
    obtain ⟨c1, c2, c3, c4⟩ := hcorner x hx μ ν
    have c4' : S.ef (x + unit _ ν + unit _ μ) ∈ cube0 S n k := by rw [add_right_comm]; exact c4
    exact plaq_eq_of_bonds _ _ μ ν x (hYW (μ, x) ⟨c1, c2⟩) (hYW (ν, x + unit _ μ) ⟨c2, c4⟩)
      (hYW (μ, x + unit _ ν) ⟨c3, c4'⟩) (hYW (ν, x) ⟨c1, c3⟩)
  -- the identity on the ball
  intro B hB
  have key := real_points_lieC G hGc hG (D := ball 0 r)
    (V := {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG | (∀ c, (B c : Mat) ∈ G.lie) ∧ ‖B‖ < r})
    isOpen_ball (convex_ball 0 r) (fun B hB => mem_ball_zero_iff.2 hB.2) (fun B hB => hB.1)
    (fun B₀ hB₀ => ⟨r - ‖B₀‖, by linarith only [hB₀.2], fun B hB hBn => ⟨hB, by
      have := norm_le_insert' B B₀
      linarith only [this, hBn]⟩⟩)
    ⟨0, fun c => G.zero_mem_lie, by rw [norm_zero]; exact lt_of_le_of_lt (norm_nonneg B) hB⟩
    (F := fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ (projL hG (calB (k := k) c_u B)))) -
      actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B)))
    (fun B hB => by
      rw [mem_ball_zero_iff] at hB
      have hBρ : ‖B‖ < ρ := hB.trans_le hrρ
      have hBC : ‖B‖ < Q.P.C_d * cubeEps S Q := hBρ.trans hρC
      -- the torus term is `G_z ∘ 𝓗_𝔤` near `B`
      have hu : AnalyticAt ℂ (fun B' => actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B'))) B := by
        have hev : (fun B' => actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B'))) =ᶠ[nhds B]
            fun B' => actF S j z (zoneHK c_u B') := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hBC)] with B' hB'
          rw [zoneE_eq c_u (mem_ball_zero_iff.1 hB')]
          rfl
        exact (AnalyticAt.comp (g := actF S j z) (f := zoneHK c_u) (actF_analyticAt S j z _)
          (zoneHK_analyticAt c_u hBC)).congr hev.symm
      -- the cube term is `G_z ∘ 𝓗^□_𝔤 ∘ P ∘ 𝓑` near `B`
      have hcb : AnalyticAt ℂ (fun B' => actionW (hBase S.L j z)
          (zoneE c (dataL hG _ (projL hG (calB (k := k) c_u B'))))) B := by
        have hev : (fun B' => actionW (hBase S.L j z) (zoneE c (dataL hG _ (projL hG (calB (k := k) c_u B'))))) =ᶠ[nhds B]
            fun B' => actF S j z (zoneHK c (projL hG (calB (k := k) c_u B'))) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB)] with B' hB'
          rw [mem_ball_zero_iff] at hB'
          have hB'ρ : ‖B'‖ < ρ := hB'.trans_le hrρ
          obtain ⟨-, -, hmem', -⟩ := hBf B' hB'ρ
          have hsm := calB_small c_u (fun B'' hB'' => (hBf B'' hB'').1) (fun B'' hB'' => (hBf B'' hB'').2.1) B' hB'ρ
          have hpn : ‖projL hG (calB (k := k) c_u B')‖ < Q.P.C_d * cubeEps S Q := by
            rw [← norm_liftL hG, liftL_projL hG hmem']
            exact hsm.trans_lt (hrC ‖B'‖ (norm_nonneg _) hB')
          rw [zoneE_eq c hpn]
          rfl
        obtain ⟨hAnB, -, hmem, -⟩ := hBf B hBρ
        have hsm := calB_small c_u (fun B'' hB'' => (hBf B'' hB'').1) (fun B'' hB'' => (hBf B'' hB'').2.1) B hBρ
        have hpn : ‖projL hG (calB (k := k) c_u B)‖ < Q.P.C_d * cubeEps S Q := by
          rw [← norm_liftL hG, liftL_projL hG hmem]
          exact hsm.trans_lt (hrC ‖B‖ (norm_nonneg _) hB)
        have h1 : AnalyticAt ℂ (fun B' => projL hG (calB (k := k) c_u B')) B :=
          AnalyticAt.comp (g := ⇑(projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG)) (f := calB (k := k) c_u)
            ((projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).analyticAt (calB (k := k) c_u B)) hAnB
        have h2 : AnalyticAt ℂ (fun B' => zoneHK c (projL hG (calB (k := k) c_u B'))) B :=
          AnalyticAt.comp (g := zoneHK c) (f := fun B' => projL hG (calB (k := k) c_u B')) (zoneHK_analyticAt c hpn) h1
        exact (AnalyticAt.comp (g := actF S j z) (f := fun B' => zoneHK c (projL hG (calB (k := k) c_u B')))
          (actF_analyticAt S j z _) h2).congr hev.symm
      exact (hcb.sub hu).differentiableAt.differentiableWithinAt)
    (fun B hB => by rw [sub_eq_zero]; exact hRe B hB.1 hB.2)
  exact sub_eq_zero.1 (key B (mem_ball_zero_iff.2 hB))

end RetainedSmallField
end CoreLean

end
