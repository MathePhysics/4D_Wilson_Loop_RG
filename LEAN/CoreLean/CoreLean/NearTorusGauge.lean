module

public import CoreLean.NearDataMap
public import CoreLean.NearChartOrbit
public import CoreLean.RetainedTwoMovesGauge
public import CoreLean.P3B4
public import CoreLean.SchwarzCauchy
public import CoreLean.ActionPhi

@[expose] public section

/-! # The gauge transformation of the torus chart is near the identity

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": the configuration `U_j(e^{iB})` is
`e^{ia₀𝓗(B)}` transformed to the axial gauge by `u(B)`; on the layer `j` the data of `e^{ia₀𝓗(B)}` are those of
`U_j(e^{iB})`, `e^{iB}`, transformed by `u(B)⁻¹`, and the derivative of `u(B)` at `0` is needed with a bound.

For the minimal sequence of `𝕋` every determining point has the scale `j` (`Ω_i = 𝕋` for `i ⩽ j`, `= ∅` for `i > j`,
`torus_det_scale`); the trivial configuration is regular with the constant `0` (`zoneOne_regular`); and the field of the
chart satisfies `a_j‖𝓗(B)‖ ⩽ c₁₅a` for `‖B‖ < 2c₂₀a` (`prop:near-derivatives`(v), `field_bound_univ`). So the bound of
two moves (`retained_two_moves_principal_gauge_bound`, with the moves `0` and `𝓗(B)`) gives `‖u(B)(x) − id‖ ⩽ ½` on a
polydisc of a radius depending on `L` and `G` only (`torus_gauge_bound`); `u(B)(x)` is holomorphic there, and by Cauchy's
estimate `‖Du(·)(x)(0)‖ ⩽ 1/(2ρ_u)` (`torus_gauge_deriv`).
* `zoneOne_regular`, `torus_det_scale`, `torus_gauge_bound`, `torus_gauge_deriv`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The trivial configuration is regular with the constant `0`.** -/
lemma zoneOne_regular {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) :
    SupportedRegularField (zoneT S Q Z j hj) hG (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneOne S Q Z j hj) 0 := by
  refine ⟨fun _ => G.carrier.one_mem, ?_⟩
  rw [zoneOne_value S Q Z hj]
  intro i _
  refine ⟨fun μ ν x _ => ?_, fun μ x _ _ _ => ?_⟩
  · rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  · rw [current_oneC, Pi.zero_apply, Pi.zero_apply, norm_zero, zero_div]

/-- **The determining points of the minimal sequence of `𝕋` have the scale `j`.** -/
lemma torus_det_scale {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)
    (p : BPt (zoneT S Q univ j hj)) : p.val.1 ≤ j := by
  by_contra hlt
  have h : p.val.2 ∈ (zoneT S Q univ j hj).Ω p.val.1 := p.property.2.1.1
  have h' : p.val.2 ∈ (if p.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc univ p.val.1 else ∅) := h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h'
  exact h'

open Classical in
/-- **`‖u(B)(x) − id‖ ⩽ ½`** on a polydisc of a radius depending on `L` and `G` only (see the module documentation). -/
theorem torus_gauge_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ρu : ℝ, 0 < ρu ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c_u : ZoneChart S Q univ j hj),
      ρu < Q.P.C_d * cubeEps S Q ∧
      ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ρu →
        ∀ x, ‖((zoneGauge c_u (dataL hG _ B) x : Matˣ) : Mat) - 1‖ ≤ 1 / 2 := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨r, C, hr, hC, hTwo⟩ := retained_two_moves_principal_gauge_bound G hGc (hS R₀) hh
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = min (r / 2) (1 / (2 * C)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min (by positivity) (by positivity)
  have hηr : η ≤ r / 2 := by rw [hηd]; exact min_le_left _ _
  have hηC : C * η ≤ 1 / 2 := by
    have : η ≤ 1 / (2 * C) := by rw [hηd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = min a₆ (η / c₁₅) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [had]; exact lt_min ha₆ (by positivity)
  have ha₆' : a ≤ a₆ := by rw [had]; exact min_le_left _ _
  have hca : c₁₅ * a ≤ η := by
    have : a ≤ η / c₁₅ := by rw [had]; exact min_le_right _ _
    rw [le_div_iff₀ hc₁₅] at this
    linarith only [this]
  refine ⟨2 * c₂₀ * a, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c_u
  have hU := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨hlt, hx, -⟩ := (hND S Q hSL hSame hϱ hM hβd (n := j) hj hj1 le_rfl hU c_u).1 (X' := univ)
    (fun _ _ w hw => absurd (mem_univ w) hw) (α₀ := a) (α₁ := a) (Sb := 0) ha ha ha₆' ha₆'
    (fun _ => 0) (fun _ _ => ⟨analyticAt_const, by simp⟩)
  rw [min_self] at hlt hx
  refine ⟨hlt, fun B hB x => ?_⟩
  have hBC : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans hlt
  have hfield : ∀ μ y, sp S.L S.k j * ‖zoneH c_u (dataL hG _ B) μ y‖ ≤ η := fun μ y =>
    ((field_bound_univ c_u hBC Q.βd μ y).trans (hx B hB)).trans hca
  obtain ⟨hcolU, hRMU, hThU, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hU
  set U₀ := supportedConfigValue (zoneT S Q univ j hj) (SeqDom.ef (zoneT S Q univ j hj) ⁻¹' univ)
    (zoneOne S Q univ j hj) with hU₀
  have hUG : LatticeKappa.IsGField G U₀ := by
    intro ρ' z
    rw [hU₀]
    erw [congrFun (congrFun (zoneOne_value S Q univ hj) ρ') z]
    exact G.carrier.one_mem
  have hRM' : 2 * ((zoneT S Q univ j hj).L : ℝ) ≤
      (((zoneT S Q univ j hj).R * (zoneT S Q univ j hj).L ^ (zoneT S Q univ j hj).mM : ℕ) : ℝ) := by
    exact_mod_cast hRMU
  have hPla : ∀ p : BPt (zoneT S Q univ j hj), 1 ≤ p.val.1 →
      DeterminingBlockPlaquetteChart (zoneT S Q univ j hj) p U₀ 0 := fun p hp =>
    WalkFamilies.blockCharts_of_supported hG hcolU hRM' le_rfl (zoneOne_regular S Q univ hj) p hp
  let p := determiningBlockOfFine (zoneT S Q univ j hj) x
  have hxp : (zoneT S Q univ j hj).ef x ∈ (zoneT S Q univ j hj).Δy p.val :=
    mem_determiningBlockOfFine (zoneT S Q univ j hj) x
  have hap : sp S.L S.k p.val.1 ≤ sp S.L S.k j := sp_mono (S := S) (torus_det_scale S Q hj p)
  have hK : ∀ i z, (zoneT S Q univ j hj).ef z ∈ (zoneT S Q univ j hj).Δy p.val →
      (zoneT S Q univ j hj).ef (z + unit _ i) ∈ (zoneT S Q univ j hj).Δy p.val →
      let a' := sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k p.val.1
      a' * ‖(0 : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) i z‖ ≤ r / 2 ∧
        a' * ‖zoneH c_u (dataL hG _ B) i z‖ ≤ r / 2 ∧
        a' * ‖(zoneH c_u (dataL hG _ B) - 0) i z‖ ≤ η := by
    intro i z _ _ a'
    have hb : a' * ‖zoneH c_u (dataL hG _ B) i z‖ ≤ η :=
      (mul_le_mul_of_nonneg_right hap (norm_nonneg _)).trans (hfield i z)
    refine ⟨?_, hb.trans hηr, by simpa only [sub_zero] using hb⟩
    simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity
  have hTh' : hS (zoneT S Q univ j hj) = hS R₀ := hThU
  obtain ⟨hw, -⟩ := hTwo (zoneT S Q univ j hj) hTh' U₀ 0 le_rfl (by rw [mul_zero]; positivity) hUG hPla p 0
    (zoneH c_u (dataL hG _ B)) η hη.le hK x hxp
  have hw1 : principalAdmissibleTransformation (zoneT S Q univ j hj) .mean U₀
      (AverageHolo.moveC U₀ (aC (zoneT S Q univ j hj) • (0 : Form1 N _))) = fun _ => 1 := by
    rw [smul_zero, AverageHolo.moveC_zero, principalAdmissibleTransformation_self]
  have hwB : zoneGauge c_u (dataL hG _ B) x =
      retainedTwoMovesGauge (S := zoneT S Q univ j hj)
        (principalAdmissibleTransformation (zoneT S Q univ j hj) .mean U₀
          (AverageHolo.moveC U₀ (aC (zoneT S Q univ j hj) • (0 : Form1 N _))))
        (principalAdmissibleTransformation (zoneT S Q univ j hj) .mean U₀
          (AverageHolo.moveC U₀ (aC (zoneT S Q univ j hj) • zoneH c_u (dataL hG _ B)))) x := by
    rw [hw1]
    simp only [retainedTwoMovesGauge, inv_one, mul_one]
    rfl
  rw [hwB]
  exact hw.trans hηC

open Classical in
/-- **`u(B)(x)` is holomorphic, and its derivative at `0` is at most `1/(2ρ_u)`** (Cauchy's estimate with the bound of
`torus_gauge_bound`). -/
theorem torus_gauge_deriv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ρu Cu : ℝ, 0 < ρu ∧ 0 ≤ Cu ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c_u : ZoneChart S Q univ j hj),
      ρu < Q.P.C_d * cubeEps S Q ∧
      (∀ x (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), ‖B‖ < ρu →
        AnalyticAt ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) B) ∧
      ∀ x (B₁ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
        ‖fderiv ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) 0 B₁‖ ≤ Cu * ‖B₁‖ := by
  classical
  obtain ⟨ρu, hρu, hTGB⟩ := torus_gauge_bound G hG hGc hconn R₀ P₀ hP₀
  refine ⟨ρu, 1 / 2 / ρu, hρu, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c_u
  obtain ⟨hρC, hbd⟩ := hTGB S Q hSL hSame hϱ hM hβd hj1 hj c_u
  have hAn : ∀ x (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), ‖B‖ < ρu →
      AnalyticAt ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) B := by
    intro x B hB
    have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB.trans hρC
    obtain ⟨-, -, hAll⟩ := c_u.move
    have h := ((hAll (dataL hG _ B) hBd (fun cb => (B cb).2)).2.2.1 x).1
    exact AnalyticAt.comp (g := fun B'' : LBond (zoneT S Q univ j hj) → Mat =>
      ((principalAdmissibleTransformation (zoneT S Q univ j hj) .mean
        (supportedConfigValue (zoneT S Q univ j hj) (SeqDom.ef (zoneT S Q univ j hj) ⁻¹' univ) (zoneOne S Q univ j hj))
        (zoneE (S := S) c_u B'') x : Matˣ) : Mat)) (f := dataL hG _) h ((dataL hG _).analyticAt B)
  refine ⟨hρC, hAn, fun x B₁ => ?_⟩
  have hd : DifferentiableOn ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat) - 1) (ball 0 ρu) :=
    fun B hB => ((hAn x B (mem_ball_zero_iff.1 hB)).sub analyticAt_const).differentiableAt.differentiableWithinAt
  have h := SchwarzCauchy.cauchy_fderiv hd (K := 1 / 2) (fun y hy => hbd y (mem_ball_zero_iff.1 hy) x)
    (mem_ball_self hρu) B₁
  rw [fderiv_sub_const, sub_zero, norm_zero, sub_zero] at h
  calc ‖fderiv ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) 0 B₁‖ ≤ 1 / 2 * ‖B₁‖ / ρu := h
    _ = 1 / 2 / ρu * ‖B₁‖ := by ring

end RetainedSmallField
end CoreLean

end
