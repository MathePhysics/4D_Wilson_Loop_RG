module

public import CoreLean.ActionCoefficients
public import CoreLean.PolarisationIso
public import CoreLean.ZoneCritical
public import CoreLean.UnitLatticeIVLandau

@[expose] public section

/-! # The polarisation of the action is invariant under the isometries

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:action-coefficient`(ii): "real numbers `Π^a(b, b') = Π^a(b', b)` which are
invariant under the translations of `T^{(j)}`"; the proof, as for `prop:polarisation`(ii).

For an isometry `r` (a signed permutation `P` and a point `t` of `T^{(j)}`) and real data `B` near `0` with the
transported data `B'`, `B'(rc) = ε_cB(c)`, the configurations satisfy `E(B') = (rE(B))^w` with `w` with values in `G`
(`zone_iso_orbit`, with `zone_seqIso`, `zone_cone_iso`), so that `Φ(B') = A(rE(B)) = A(E(B)) = Φ(B)` (`action_gauge`,
`SignedPerm.action_config`). By `lem:real-points`(i) the identity holds for all `B` near `0`, and differentiating,
`Π^a(RB₁, RB₂) = Π^a(B₁, B₂)` (`actForm_iso`); the coefficients satisfy `Π^a(rc, rc') = ε_cε_{c'}Π^a(c, c')`
(`coeff_iso`). The translations are the isometries with `P = id`, for which `ε_c = 1`.
* `actForm_iso`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages SequenceOperators LatticePaths
  PairConcrete RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Π^a(RB₁, RB₂) = Π^a(B₁, B₂)`** for the isometries `r` (see the module documentation). -/
theorem actForm_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) (P : SignedPerm)
      {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
      (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      actForm S Q hj c (isoData P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) B₁)
          (isoData P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) B₂) =
        actForm S Q hj c B₁ B₂ := by
  classical
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_iso_orbit G hG hGc hconn R₀ P₀ hP₀
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c P t ht B₁ B₂
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  obtain ⟨εs, hεs, hSeq⟩ := zone_seqIso G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c
  obtain ⟨εk, hεk, hCone⟩ := zone_cone_iso G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c
  set R := isoData (hG := hG) P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) with hRd
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min (min r₃ (Q.P.C_d * cubeEps S Q)) (min εs εk) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min (lt_min hr₃ hr) (lt_min hεs hεk)
  have hρ3 : ρ ≤ r₃ := by rw [hρd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ Q.P.C_d * cubeEps S Q := by rw [hρd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρs : ρ ≤ εs := by rw [hρd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρk : ρ ≤ εk := by rw [hρd]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- `Φ` is holomorphic on the ball of radius `ρ`
  have hdiff : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ρ →
      DifferentiableAt ℂ (actPhi S Q hj c) B := fun B hB =>
    (actPhi_analyticAt' c B (hB.trans_le hρr)).differentiableAt
  -- `Φ(RB) = Φ(B)` on the ball
  have hball : ∀ Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ρ,
      actPhi S Q hj c (R Z) - actPhi S Q hj c Z = 0 := by
    refine real_points_lieC G hGc hG (W := ℂ) (F := fun Z => actPhi S Q hj c (R Z) - actPhi S Q hj c Z)
      isOpen_ball (convex_ball _ _)
      (V := {Z | Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ρ ∧ ∀ cb, (Z cb : Mat) ∈ G.lie})
      (fun Z hZ => hZ.1) (fun Z hZ => hZ.2) ?_ ⟨0, mem_ball_self hρ, fun _ => G.zero_mem_lie⟩ ?_ ?_
    · intro Z₀ hZ₀
      have h0 := mem_ball_zero_iff.1 hZ₀.1
      refine ⟨ρ - ‖Z₀‖, by linarith only [h0], fun Z hZr hZn => ⟨?_, hZr⟩⟩
      rw [mem_ball_zero_iff]
      have := norm_le_insert' Z Z₀
      linarith only [this, hZn]
    · intro Z hZ
      rw [mem_ball_zero_iff] at hZ
      have hRZ : ‖R Z‖ < ρ := (norm_isoData_le _ _ _ Z).trans_lt hZ
      exact ((hdiff (R Z) hRZ).comp Z R.differentiableAt).sub (hdiff Z hZ) |>.differentiableWithinAt
    · rintro Z ⟨hZ, hZr⟩
      rw [mem_ball_zero_iff] at hZ
      have hRZn : ‖R Z‖ < ρ := (norm_isoData_le _ _ _ Z).trans_lt hZ
      have hRZr : ∀ cb, (R Z cb : Mat) ∈ G.lie := fun cb' => by
        obtain ⟨cb, rfl⟩ := (P.lbEquiv (zoneT S Q univ j hj) (zone_isoData S Q hj P ht)).surjective cb'
        rw [P.lbEquiv_apply, hRd, isoData_lbImg]
        unfold lbSign
        split_ifs
        · simp only [neg_smul, one_smul, Submodule.coe_neg]; exact G.neg_mem_lie (hZr cb)
        · simp only [one_smul]; exact hZr cb
      have hrel : ∀ y κ, (dataL hG _ (R Z)) (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht)
          (zoneBond S Q hj y κ)) = if P.neg κ then -(dataL hG _ Z) (zoneBond S Q hj y κ) else
            (dataL hG _ Z) (zoneBond S Q hj y κ) := fun y κ => by
        show ((R Z (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneBond S Q hj y κ)) :
          G.lieCSubmodule hG) : Mat) = _
        rw [hRd, isoData_lbImg]
        show (((if P.neg κ then (-1 : ℂ) else 1) • Z (zoneBond S Q hj y κ) : G.lieCSubmodule hG) : Mat) = _
        split_ifs
        · simp only [neg_smul, one_smul, Submodule.coe_neg]; rfl
        · simp only [one_smul]; rfl
      have hZn : ‖dataL hG _ Z‖ = ‖Z‖ := norm_dataL hG _ Z
      have hRZn' : ‖dataL hG _ (R Z)‖ = ‖R Z‖ := norm_dataL hG _ (R Z)
      obtain ⟨w, hwG, hw⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj c (dataL hG _ Z) (dataL hG _ (R Z)) hZr hRZr
        (by rw [hZn]; exact (hZ.trans_le hρ3).le) (by rw [hRZn']; exact (hRZn.trans_le hρ3).le)
        (by rw [hZn]; exact hZ.trans_le hρr) (by rw [hRZn']; exact hRZn.trans_le hρr) P ht
        (hSeq Z (hZ.trans_le hρs) P ht) (fun cb => (hCone Z (hZ.trans_le hρk) P _).1 cb) hrel
      have hcfg : zoneEc c (dataL hG _ (R Z)) =
          (P.config (n := SequenceAverages.N0 (zoneT S Q univ j hj)) t (zoneEc c (dataL hG _ Z))).gauge w := by
        have h := congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) hw
        rw [← restrictSupport_gauge, supportedConfigValue_univ, supportedConfigValue_univ] at h
        exact h
      rw [sub_eq_zero]
      show action (zoneEc c (dataL hG _ (R Z))) = action (zoneEc c (dataL hG _ Z))
      rw [hcfg, action_gauge, SignedPerm.action_config]
  have hev : (actPhi S Q hj c ∘ R) =ᶠ[𝓝 0] actPhi S Q hj c := by
    filter_upwards [ball_mem_nhds (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) hρ] with Z hZ
    exact sub_eq_zero.1 (hball Z hZ)
  have hcomp : iteratedFDeriv ℂ 2 ((actPhi S Q hj c) ∘ R) 0 =
      (iteratedFDeriv ℂ 2 (actPhi S Q hj c) (R 0)).compContinuousLinearMap fun _ => (R : _ →L[ℂ] _) := by
    simp only [← iteratedFDerivWithin_univ]
    have h := R.iteratedFDerivWithin_comp_right (actPhi S Q hj c) uniqueDiffOn_univ (mem_univ (R 0)) 2
    rwa [preimage_univ] at h
  have hR0 : R 0 = 0 := map_zero R
  unfold actForm
  have e1 := congrArg (fun f => f ![B₁, B₂]) hcomp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hR0] at e1
  have hv : (fun i => (R : _ →L[ℂ] _) (![B₁, B₂] i)) = ![R B₁, R B₂] := by
    funext i; fin_cases i <;> rfl
  rw [hv] at e1
  rw [← e1, (hev.iteratedFDeriv ℂ 2).eq_of_nhds]

end RetainedSmallField
end CoreLean

end
