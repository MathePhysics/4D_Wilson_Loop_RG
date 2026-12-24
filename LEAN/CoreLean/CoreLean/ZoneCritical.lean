module

public import CoreLean.ZoneCone
public import CoreLean.CurrentIso
public import CoreLean.SFProjBridge

@[expose] public section

/-! # The critical configurations of the polarisation under the isometries

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): "`rU_j(e^{iB})` has the data `e^{irB}`; it is
minimal for them … so it is in the orbit of `U_j(e^{irB})`". The orbit of a minimal configuration consists of the
regular critical configurations in its data fibre (`RetainedSupportedMinimalOrbitAt`), so we transport criticality:
at a configuration `W` with the transports of the averaging operators (`SeqIso`), `Q(rW)(r_*A) = r_*(Q(W)A)`
(`Qseq_config_cone`), the current is transported (`current_config`), and the pairing is invariant
(`pairForm1_isoForm`); every real form is the transport of a real form at a gauge field (`isoForm_preimage_lie`), and
the transport `isoLB` of the functions on the bonds of the layers is injective (`isoLB_eq_zero`). So a critical
configuration with values in `G` has a critical transport (`criticalField_config`). At the configurations of the
polarisation for small data the transports hold (`zone_seqIso`, from `zone_cone_iso`).
* `isoForm_preimage_lie`, `isoLB_eq_zero`, `criticalField_config`, `zone_seqIso_unif` (the radius `min{C_dε_*, ε₀}` with `ε₀` of `L`, `G`, `P₀`), `zone_seqIso`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (P : SignedPerm)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **Every real form is the transport of a real form** at a gauge field. -/
lemma isoForm_preimage_lie {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (C' : Form1 N n) (hC' : ∀ μ x, C' μ x ∈ G.lie) :
    ∃ C, RetainedUnit.isoForm P t U C = C' ∧ ∀ μ x, C μ x ∈ G.lie := by
  have hCC : RetainedUnit.isoForm P t U ((P.isoFormCLE t U).symm C') = C' := by
    rw [← isoFormCLE_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨(P.isoFormCLE t U).symm C', hCC, fun μ x => ?_⟩
  have e := P.isoForm_at_bondImg t U ((P.isoFormCLE t U).symm C') (μ, x)
  rw [hCC] at e
  simp only at e
  split_ifs at e with hf
  · have h : (P.isoFormCLE t U).symm C' μ x = Ad (U μ x)⁻¹⁻¹ (-C' (P.bondImg t (μ, x)).1 (P.bondImg t (μ, x)).2) := by
      rw [e, neg_neg, Ad_inv_Ad]
    rw [h]
    exact GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (G.carrier.inv_mem (hU _ _))) (G.neg_mem_lie (hC' _ _))
  · rw [← e]; exact hC' _ _

omit [NeZero N] in
/-- The transport of the functions on the bonds of the layers vanishes only at `0`. -/
lemma isoLB_eq_zero (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) {ν : LBond S → Mat} (h : P.isoLB S hd W ν = 0) : ν = 0 := by
  funext c
  have e := congrFun h (P.lbEquiv S hd c)
  rw [P.isoLB_img] at e
  unfold lbVal at e
  split_ifs at e
  · set M := (Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W c.1.1) c.1.2.2
      (crd S c.1.1 c.1.2.1)
    have e1 : Ad M⁻¹ (ν c) = 0 := by rw [Pi.zero_apply] at e; exact neg_eq_zero.1 e
    calc ν c = Ad (M * M⁻¹) (ν c) := by rw [mul_inv_cancel, Ad_one]
      _ = Ad M (Ad M⁻¹ (ν c)) := Ad_mul _ _ _
      _ = 0 := by rw [e1]; simp [Ad]
  · exact e

/-- **The transport of a critical configuration with values in `G` is critical.** -/
theorem criticalField_config (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hW : ∀ μ x, W μ x ∈ G.carrier) (hs : P.SeqIso S hd W) (h : CriticalField S hG W) :
    CriticalField S hG (P.config t W) := by
  intro A hA hQ
  obtain ⟨A', rfl, hA'⟩ := P.isoForm_preimage_lie t W hW A hA
  have hQ' : P.isoLB S hd W (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) W A') = 0 := by
    rw [← P.Qseq_config_cone S hd W hs A']; exact hQ
  have h0 := h A' hA' (P.isoLB_eq_zero S hd W hQ')
  rw [P.current_config hG (PairConcrete.aC_ne S) t W fun μ x => hGc (hW μ x), P.pairForm1_isoForm]
  exact h0

end SignedPerm

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The transports of the averaging operators hold at the configurations of the polarisation for small data**, with
the radius `min{C_dε_*, ε₀}` of `zone_cone_iso_unif`, `ε₀` chosen before the setting and the chart. -/
theorem zone_seqIso_unif (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj),
    ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < min (Q.P.C_d * cubeEps S Q) ε₀ →
      ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
        (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j),
      P.SeqIso (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneE (S := S) c (dataL hG _ B)) := by
  obtain ⟨ε₀, hε₀, h⟩ := zone_cone_iso_unif G hG hGc hconn R₀ P₀ hP₀
  refine ⟨ε₀, hε₀, fun S Q hSL hSame hϱ hM hβd j hj1 hj c B hB P t ht => ?_⟩
  have hTm : 2 ≤ (zoneT S Q univ j hj).mM := by
    show 2 ≤ Q.P.m₁; rw [hSame.1]; exact hP₀.1
  have hn := SFBounds.hn_of_mM (zoneT S Q univ j hj) hTm
  refine P.seqIso_of_cones (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) _ (fun l => by have := hn l; omega)
    (h S Q hSL hSame hϱ hM hβd hj1 hj c B hB P _).1 fun y => ?_
  obtain ⟨hb, hTo⟩ := SFBounds.ptOfBP_spec (zoneT S Q univ j hj) y
  rw [← hTo]
  exact (h S Q hSL hSame hϱ hM hβd hj1 hj c B hB P _).2 _ hb

/-- **The transports of the averaging operators hold at the configurations of the polarisation for small data.** -/
theorem zone_seqIso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    (c : ZoneChart S Q univ j hj) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ε →
      ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
        (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j),
      P.SeqIso (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneE (S := S) c (dataL hG _ B)) := by
  obtain ⟨ε, hε, h⟩ := zone_cone_iso G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c
  have hTm : 2 ≤ (zoneT S Q univ j hj).mM := by
    show 2 ≤ Q.P.m₁; rw [hSame.1]; exact hP₀.1
  refine ⟨ε, hε, fun B hB P t ht => ?_⟩
  have hn := SFBounds.hn_of_mM (zoneT S Q univ j hj) hTm
  refine P.seqIso_of_cones (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) _ (fun l => by have := hn l; omega)
    (h B hB P _).1 fun y => ?_
  obtain ⟨hb, hTo⟩ := SFBounds.ptOfBP_spec (zoneT S Q univ j hj) y
  rw [← hTo]
  exact (h B hB P _).2 _ hb

end RetainedSmallField
end CoreLean

end
