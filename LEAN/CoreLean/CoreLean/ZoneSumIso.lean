module

public import CoreLean.ZoneSelf
public import CoreLean.FieldPairMem
public import CoreLean.ZoneFull

@[expose] public section

/-! # The sum of the terms is invariant under the isometries

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii):
"`Σ_z 𝐄(U_j(e^{irB}), z) = Σ_z 𝐄(rU_j(e^{iB}), z) = Σ_z 𝐄(U_j(e^{iB}), z)`, the sums over `z ∈ T^{(j)}`."

For real data `B` near `0` and the transported data `B'`, `B'(rc) = ±B(c)`, with `E(B) = e^{ia₀𝓗(B)}`:
* the pairs of `E(B)`, `E(B')` and `rE(B)` on every set `X` lie in `𝔘^c_j(X; α₀, α₁)` (`field_pair_mem`): `E(B)` is
  `e^{ia₀𝐀}` with `𝐀 = 𝓗_𝔤(B)` (`zoneE_eq`), small with `B` (`zoneHK_zero`, analyticity), and `rE(B) = e^{ia₀r_*𝐀}`
  (`config_expMul`, `config_oneC`) with `‖r_*𝐀‖ ⩽ ‖𝐀‖` (`isoForm_oneC_norm_le`);
* `E(B)` is minimal for its data `V'(B) = e^{iB̂}`, `B̂ ∈ 𝔤` small (`zone_self_minimal`, `zoneData_near`,
  `zoneData_log`), as a configuration of the sequence `Ω₁ = ⋯ = Ω_j = 𝕋` (`minimalField_full_of_zone`), so that
  `Σ_z 𝐄(rE(B), z) = Σ_z 𝐄(E(B), z)` by Definition `def:regular-terms`(iv) (`OldFamily.sum_covariant`);
* `E(B') = (rE(B))^w` with `w` with values in `G` (`zone_iso_orbit`), so that the terms at `E(B')` and at `rE(B)`
  agree by Definition `def:regular-terms`(ii) (`currentPair_gauge`, `OldFamily.gauge_inv`).
* `zone_sum_iso`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The sum of the terms at the configuration of the polarisation is invariant under the isometries** (see the
module documentation). -/
theorem zone_sum_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ → ∀ F : OldFamily Q j α₀ α₁ E₀ κ,
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
      (B B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), (∀ cb, (B cb : Mat) ∈ G.lie) → (∀ cb, (B' cb : Mat) ∈ G.lie) →
      ‖B‖ < ε → ‖B'‖ < ε →
      (∀ y κ, (B' (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) (zoneBond S Q hj y κ)) : Mat) =
        if P.neg κ then -(B (zoneBond S Q hj y κ) : Mat) else (B (zoneBond S Q hj y κ) : Mat)) →
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (zoneE (S := S) c (dataL hG _ B')) z =
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (zoneE (S := S) c (dataL hG _ B)) z := by
  classical
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFPM⟩ := field_pair_mem_dom G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_iso_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rL, hrL, -, hLog⟩ := zoneData_log (N := N) (G := G) hGc
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, ha₆, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a F
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    have hP₀' := hP₀
    obtain ⟨-, -, -, h, -⟩ := hP₀'
    rw [e]; exact h.le
  -- the constants
  obtain ⟨εc, hεc, hcov⟩ := F.sum_covariant hj
  obtain ⟨εs, hεs, hSeq⟩ := zone_seqIso G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c
  obtain ⟨εk, hεk, hCone⟩ := zone_cone_iso G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min rL (εc / 2) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min hrL (by positivity)
  have hρL : ρ ≤ rL := by rw [hρd]; exact min_le_left _ _
  have hρc : Real.pi / 2 * ρ ≤ εc := by
    have : ρ ≤ εc / 2 := by rw [hρd]; exact min_le_right _ _
    have hpi := Real.pi_le_four
    nlinarith only [this, hpi, hρ, hεc]
  obtain ⟨δD, hδD, hNear⟩ := zoneData_near S Q hj c hr hρ
  have hK0 : 0 ≤ xNormK S j := le_max_of_le_left (Lattices.sp_pos (k := S.k) S.Lpos j).le
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = c₁₅ * min α₀ α₁ / (xNormK S j + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact div_pos (mul_pos hc₁₅ (lt_min hα₀ hα₁)) (by linarith only [hK0])
  obtain ⟨δH, hδH, hH⟩ := Metric.continuousAt_iff.1
    (zoneHK_analyticAt c (B := 0) (by rw [norm_zero]; exact hr)).continuousAt η hη
  refine ⟨min (min (min r₃ (Q.P.C_d * cubeEps S Q)) (min εs εk)) (min δD δH),
    lt_min (lt_min (lt_min hr₃ hr) (lt_min hεs hεk)) (lt_min hδD hδH), ?_⟩
  intro P t ht B B' hBl hB'l hBn hB'n hrel
  have hn : ∀ {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG},
      ‖B‖ < min (min (min r₃ (Q.P.C_d * cubeEps S Q)) (min εs εk)) (min δD δH) →
      ‖B‖ < r₃ ∧ ‖B‖ < Q.P.C_d * cubeEps S Q ∧ ‖B‖ < εs ∧ ‖B‖ < εk ∧ ‖B‖ < δD ∧ ‖B‖ < δH := fun h =>
    ⟨h.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      h.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      h.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      h.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      h.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hn hBn
  obtain ⟨h₁', h₂', -, -, -, h₆'⟩ := hn hB'n
  -- the memberships
  have hsmall : ∀ {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG}, ‖B‖ < δH → xNormK S j * ‖zoneHK c B‖ ≤ c₁₅ * min α₀ α₁ :=
    fun {B} hB => by
      have h := hH (show dist B 0 < δH by rw [dist_zero_right]; exact hB)
      rw [zoneHK_zero c, dist_zero_right] at h
      have e : c₁₅ * min α₀ α₁ = (xNormK S j + 1) * η := by
        rw [hηd]; field_simp
      rw [e]
      nlinarith only [h, hK0, norm_nonneg (zoneHK c B)]
  have hβ0 : 0 ≤ Q.βd := Q.βd_pos.le
  have hβ1 : Q.βd ≤ 1 := Q.βd_lt_one.le
  have hmemE : ∀ {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG}, ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B‖ < δH →
      ∀ X, IsLocDomain S j X → currentPair S hG X (zoneE (S := S) c (dataL hG _ B)) ∈ F.dom.set X := fun {B} hBr hBH X hX => by
    rw [zoneE_eq c hBr]
    refine hFPM S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a F.dom X (zoneHK c B) (fieldBounds_of_xNormF S ?_) |>.2 hX
    refine (xNormF_le_norm S X j hβ0 hβ1 _).trans ?_
    exact (mul_le_mul_of_nonneg_left (norm_liftForm_le S hG (zoneHK c B)) hK0).trans (hsmall hBH)
  have hmemR : ∀ X, IsLocDomain S j X → currentPair S hG X (P.config (n := SequenceAverages.N0 S) t (zoneE (S := S) c (dataL hG _ B))) ∈
      F.dom.set X := by
    intro X hX
    set A := zoneHK c B with hA
    have hAC : ∀ μ x, liftForm hG A μ x ∈ G.lieC := fun μ x => (A μ x).2
    have hiso := P.isoForm_lieC (n := SequenceAverages.N0 S) hG t (RelativeAverage.oneC (N := N))
      (fun _ _ => G.complexified.one_mem) (liftForm hG A) hAC
    let A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG := fun μ x =>
      ⟨RetainedUnit.isoForm (m := SequenceAverages.N0 S) P t RelativeAverage.oneC (liftForm hG A) μ x, hiso μ x⟩
    have hA' : liftForm hG A' = RetainedUnit.isoForm (m := SequenceAverages.N0 S) P t RelativeAverage.oneC
      (liftForm hG A) := rfl
    have hconf : P.config (n := SequenceAverages.N0 S) t (zoneE (S := S) c (dataL hG _ B)) =
        expMul (aC S) (liftForm hG A') (fun _ _ => 1) := by
      rw [zoneE_eq c h₂, hA', ← one_smul ℂ (liftForm hG A)]
      rw [show (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) = RelativeAverage.oneC from rfl,
        P.config_expMul (n := SequenceAverages.N0 S) (aC S) 1 t RelativeAverage.oneC (liftForm hG A),
        P.config_oneC (n := SequenceAverages.N0 S) t, one_smul, one_smul]
    rw [hconf]
    refine hFPM S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a F.dom X A' (fieldBounds_of_xNormF S ?_) |>.2 hX
    refine (xNormF_le_norm S X j hβ0 hβ1 _).trans ?_
    rw [hA']
    refine (mul_le_mul_of_nonneg_left ((P.isoForm_oneC_norm_le (n := SequenceAverages.N0 S) t _).trans (norm_liftForm_le S hG A)) hK0).trans ?_
    exact hsmall h₆
  -- `E(B)` is minimal for `e^{iB̂}`
  set Bm : LBond (zoneT S Q univ j hj) → Mat := dataL hG _ B with hBm
  have hBmn : ‖Bm‖ = ‖B‖ := norm_dataL hG _ B
  have hBml : ∀ cb, Bm cb ∈ G.lie := hBl
  obtain ⟨hmin, huG⟩ := zone_self_minimal S Q hj hComplex c (hBmn ▸ h₂) hBml
  have hDG : ∀ cb, zoneData S Q hj c Bm cb ∈ G.carrier := fun cb => by
    simp only [zoneData, gaugeLayerData, retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (huG _))
      (RelativeAverage.exp_mem_of_lie G (hBml cb))) (G.carrier.inv_mem (G.carrier.inv_mem (huG _)))
  have hlog := fun cb => hLog _ (hDG cb) ρ (hNear Bm (hBmn ▸ h₅) cb).le hρL
  let Bh : LBond (zoneT S Q univ j hj) → Mat := fun cb => (1 / Complex.I) • LogM ((zoneData S Q hj c Bm cb : Matˣ) : Mat)
  have hfull := minimalField_full_of_zone S Q hj haV0 hmin
  have hdata : (fun c' => zoneData S Q hj c Bm ((zoneFullBond S Q hj).symm c')) =
      fun c' => expU (Complex.I • Bh ((zoneFullBond S Q hj).symm c')) := funext fun c' => ((hlog _).2.2).symm
  rw [hdata] at hfull
  have hcov' := hcov ⟨P, t, ht⟩ (fun c' => Bh ((zoneFullBond S Q hj).symm c')) (fun c' => (hlog _).1)
    (fun c' => (hlog _).2.1.trans hρc) _ hfull (fun X hX => hmemE h₂ h₆ X hX) (fun X hX => hmemR X hX)
  -- `E(B') = (rE(B))^w`
  obtain ⟨w, hwG, hw⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj c Bm (dataL hG _ B') hBml hB'l
    (by rw [hBmn]; exact h₁.le) (by rw [norm_dataL]; exact h₁'.le) (by rw [hBmn]; exact h₂)
    (by rw [norm_dataL]; exact h₂') P ht (hSeq B h₃ P ht) (fun cb => (hCone B h₄ P _).1 cb) hrel
  have hcfg : (zoneE (S := S) c (dataL hG _ B') : Config N (SequenceAverages.N0 S)) =
      (P.config (n := SequenceAverages.N0 S) t (zoneE (S := S) c Bm)).gauge w := by
    have h := congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) hw
    rw [← restrictSupport_gauge, supportedConfigValue_univ, supportedConfigValue_univ] at h
    exact h
  rw [← hcov']
  refine finsum_congr fun z => finsum_congr fun hz => ?_
  unfold regularSumAt
  refine finsum_congr fun X => finsum_congr fun hX => ?_
  show F.E X (currentPair S hG X (zoneE (S := S) c (dataL hG _ B'))) z =
    F.E X (currentPair S hG X (P.config (n := SequenceAverages.N0 S) t (zoneE (S := S) c Bm))) z
  rw [hcfg, ← currentPair_gauge S hG X _ w fun x => hComplex (hwG x)]
  have hEG : ∀ μ x, (zoneE (S := S) c Bm : Config N (SequenceAverages.N0 S)) μ x ∈ G.carrier := fun μ x => by
    rw [hBm, zoneE_eq c h₂]
    exact expMul_mem_carrier' (fun _ _ => G.carrier.one_mem) (fun μ x => zoneHK_mem_lie c h₂ hBl μ x) μ x
  obtain ⟨r1, r2⟩ := currentPair_real hG X (S := S) (U := P.config (n := SequenceAverages.N0 S) t (zoneE (S := S) c Bm))
    (config_isGField P t hEG)
  exact F.gauge_inv X hX.1 z ⟨hz, hX.2⟩ _ (hmemR X hX.1) r1 r2 w hwG

end RetainedSmallField
end CoreLean

end
