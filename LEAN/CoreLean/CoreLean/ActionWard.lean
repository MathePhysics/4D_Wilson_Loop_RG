module

public import CoreLean.ActionPhi
public import CoreLean.NearDerivIIIOrbit
public import CoreLean.NearDerivatives
public import CoreLean.PolarisationChart
public import CoreLean.ZoneFull

@[expose] public section

/-! # The least action is invariant under the gauge transformations of the data

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:action-coefficient`(i): "The function `Φ(V) ≔ A(U_j(V))` of the data
near the trivial data is invariant under the gauge transformations of `T^{(j)}`: for real data and a gauge
transformation `ĝ` of `T^{(0)}` with values in `G` near `id`, `U ↦ U^ĝ` maps the set in which `U_j(V)` is minimal onto
the corresponding set for the transformed data and preserves the action (Lemma `lem:problem-covariance`), so that the
least actions agree, and the identity extends to complex data by Lemma `lem:real-points`(i), as in the proof of
Proposition `prop:polarisation`(iii). Lemma `lem:ward`(ii), the centre of `𝔤` being trivial, gives `Π^a(dλ, B₁) = 0`."

For real data `B₁`, `B₂` related by a gauge transformation with values in `G`, the configurations `e^{ia₀𝓗(B₂)}` and
`e^{ia₀𝓗(B₁)}` lie in one orbit of the gauge transformations with values in `G` (`zone_real_orbit` with `Z = 𝕋`, whose
support is the whole lattice), so `Φ(B₂) = Φ(B₁)` (`action_gauge`; `act_real_invariance`).
The complex invariance (`complex_inv_core`) and `ward_of_invariance` then give the data of `lem:ward` for `Φ`
(`action_ward_data`).
* `act_real_invariance`, `action_ward_data`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The least action at real gauge-related data.** -/
theorem act_real_invariance (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj)
      (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) → ‖B₁‖ ≤ r₃ → ‖B₂‖ ≤ r₃ →
      ‖B₁‖ < Q.P.C_d * cubeEps S Q → ‖B₂‖ < Q.P.C_d * cubeEps S Q →
    ∀ g : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
      gaugeLayerData (zoneT S Q univ j hj) (retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B₁)) g =
        retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B₂) →
      actPhi S Q hj c B₂ = actPhi S Q hj c B₁ := by
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_real_orbit G hG hGc hconn R₀ P₀ hP₀
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM j hj1 hj c B₁ B₂ hB₁ hB₂ hB₁r hB₂r hB₁c hB₂c g hg hrel
  obtain ⟨w, -, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj (isCubeUnion_univ S S.mM (j - 1)) c (dataL hG _ B₁)
    (dataL hG _ B₂) hB₁ hB₂ (by rw [norm_dataL]; exact hB₁r) (by rw [norm_dataL]; exact hB₂r)
    (by rw [norm_dataL]; exact hB₁c) (by rw [norm_dataL]; exact hB₂c) g hg hrel
  have hE : (zoneE (S := S) c (dataL hG _ B₂) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) =
      (zoneE (S := S) c (dataL hG _ B₁) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge w := by
    have h := congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) hW
    erw [← restrictSupport_gauge, supportedConfigValue_univ, supportedConfigValue_univ] at h
    exact h
  show action (zoneE (S := S) c (dataL hG _ B₂) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) =
    action (zoneE (S := S) c (dataL hG _ B₁) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))
  rw [hE]
  exact action_gauge (n := SequenceAverages.N0 (zoneT S Q univ j hj)) _ w

lemma actPhi_analyticAt' {S : SeqDom} {hG : G.LieInput}
    {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} [NeZero (SequenceAverages.N0 (zoneT S Q univ j hj))]
    (c : ZoneChart S Q univ j hj)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) :
    AnalyticAt ℂ (actPhi S Q hj c) B := by
  rw [actPhi_eq]
  refine (analyticAt_action_expMul _ RelativeAverage.oneC _).comp ?_
  refine AnalyticAt.comp ?_ ((coeL S Q hj).analyticAt B)
  have hc : coeL S Q hj B = dataL hG _ B := rfl
  rw [hc]
  exact zoneH_analyticAt (c := c) (B := dataL hG _ B) (by rw [norm_dataL]; exact hB)
    (fun cb => (B cb).2)

/-- **The data of `lem:ward` for `Φ`** (see the module documentation). -/
theorem action_ward_data (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj),
      ∃ W : Ward.WardData Mat (LBond (zoneT S Q univ j hj)) (Site (SequenceAverages.N0 (zoneT S Q univ j hj))),
        W.mn = bondMinus _ ∧ W.pl = bondPlus _ ∧ W.gc = G.lieCSubmodule hG ∧
        ∀ (n : ℕ) (v : Fin n → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
          W.D n (fun i => dataL hG _ (v i)) = iteratedFDeriv ℂ n (actPhi S Q hj c) 0 v := by
  obtain ⟨r₃, hr₃, hRI⟩ := act_real_invariance G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨sG, hsG, hsG1, hTR⟩ := TvB_real G hG hGc
  intro S Q hSL hSame hϱ hM j hj1 hj c
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  set r := Q.P.C_d * cubeEps S Q with hrd
  set s := min sG (min (r₃ / 6) (r / 12)) with hsd
  have hs0 : 0 < s := lt_min hsG (lt_min (by positivity) (by positivity))
  have hs1536 : 1536 * s ≤ 1 := by have := min_le_left sG (min (r₃ / 6) (r / 12)); linarith
  have hs6 : 6 * s ≤ r₃ := by
    have := (min_le_right sG (min (r₃ / 6) (r / 12))).trans (min_le_left _ _); linarith
  have hsρ : 6 * s < r := by
    have := (min_le_right sG (min (r₃ / 6) (r / 12))).trans (min_le_right _ _); linarith
  have hAn : ∀ B, ‖B‖ < r → AnalyticAt ℂ (actPhi S Q hj c) B := fun B hB => actPhi_analyticAt' c B hB
  -- the real invariance at the data of the polydisc
  have hRs : ∀ lam' : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Mat, (∀ x, lam' x ∈ G.lie) → ‖lam'‖ < s →
      ∀ B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B' cb : Mat) ∈ G.lie) → ‖B'‖ < s →
        actPhi S Q hj c (projL hG (TvB _ lam' (dataL hG _ B'))) = actPhi S Q hj c B' := by
    intro lam' hl' hls' B' hB' hBs'
    have hl'C : ∀ x, lam' x ∈ G.lieC := fun x => G.lie_subset_lieC (hl' x)
    have hB'C : ∀ cb, dataL hG _ B' cb ∈ G.lieC := fun cb => G.lie_subset_lieC (hB' cb)
    have hB's : ‖dataL hG _ B'‖ ≤ s := (norm_dataL hG _ B').le.trans hBs'.le
    have hTm := TvB_mem hG _ hl'C hB'C hs0.le hls'.le hB's hs1536
    have hTv : liftL hG (projL hG (TvB _ lam' (dataL hG _ B'))) = TvB _ lam' (dataL hG _ B') :=
      liftL_projL hG fun cb => (hTm cb).1
    have hTnorm := norm_projL_TvB hG _ hl'C hB'C hs0.le hls'.le hB's hs1536
    refine hRI S Q hSL hSame hϱ hM hj1 hj c B' _ hB' (fun cb => ?_) (by linarith only [hBs', hs6, hs0])
      (by linarith only [hTnorm, hs6]) (by linarith only [hBs', hsρ, hs0]) (by linarith only [hTnorm, hsρ])
      (fun x => expU (Complex.I • lam' x)) (fun x => by
        have := (hl' x).2 1
        simpa using this) ?_
    · show (lieCProj hG (TvB _ lam' (dataL hG _ B') cb) : Mat) ∈ G.lie
      rw [lieCProj_coe hG (hTm cb).1]
      exact hTR _ lam' (dataL hG _ B') hl' hB' s hs0.le (min_le_left _ _) hls'.le hB's cb
    · funext cb
      rw [zoneV0_one]
      simp only [gaugeLayerData, retainedBackgroundMovedData, Pi.one_apply, mul_one]
      refine Units.ext ?_
      have h1 : ((projL hG (TvB _ lam' (dataL hG _ B')) cb : G.lieCSubmodule hG) : Mat) =
          TvB _ lam' (dataL hG _ B') cb := congrFun hTv cb
      rw [show dataL hG _ (projL hG (TvB _ lam' (dataL hG _ B'))) cb = TvB _ lam' (dataL hG _ B') cb from h1]
      simp only [Units.val_mul, expU_val, RetainedWard.expU_inv_val]
      rw [(hTm cb).2.2]
      rfl
  refine ward_of_invariance G hGc hG (zoneT S Q univ j hj) (actPhi S Q hj c) (ρ₀ := r) (s := s / 2) hr
    (by positivity) hAn ?_
  intro lam B hl hB W hW
  have hinv := complex_inv_core hG _ hGc (actPhi S Q hj c) hs0 hs1536 hsρ hAn hRs lam (by linarith) B (by linarith)
  have hWp : projL hG (TvB _ (liftL hG lam) (dataL hG _ B)) = W := by
    rw [show TvB _ (liftL hG lam) (dataL hG _ B) = liftL hG W from funext fun cb => (hW cb).symm, projL_liftL]
  rw [hWp] at hinv
  exact hinv

end RetainedSmallField
end CoreLean

end
