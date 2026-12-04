import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes
import CoreLean.PropagatorsCorAnalyticWide
import CoreLean.RetainedLandauOperatorsMovedPlaquettes

/-! Uniform analytic and gauge data for the fluctuation conclusion. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks SFBounds
  PairConcrete CompressedInverse BlockFormDirichlet BlockFormDirichlet.LayerBump
  WalkBridge MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
-- Align the scalar analytic, vector average, and moved real thresholds.
/-- The uniform chart data needed by the fluctuation result, on the
original global wide-class hypothesis for the real gauge field. -/
theorem retainedFluctuation_chart_data_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {a_sf : ℝ} (ha_sf : 0 < a_sf) :
    ∃ m : ℕ, ∃ a : ℝ, 0 < a ∧
    ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X : Forms[S]) (α₁ : ℝ), 0 ≤ α₁ →
      (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
    let D := S.ef ⁻¹' ΩD
    let V (A : Forms[S]) := AverageHolo.moveC U (truncD S D A)
    (∀ A : Forms[S], AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) X) ∧
    (∀ f : Scalars[S], AnalyticAt ℂ (fun p => RsD S hG (fun _ => True) logM (V p) 1 D f) X) ∧
    (∀ i x, V X i x ∈ G.complexified) ∧
    (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S (V X) y x ∈ G.complexified) ∧
    (∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k (V X) c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) ∧
    (LatticeKappa.IsGField G (V X) →
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        (Wf S (V X) y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      (∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) →
        ∀ c, Qseq S (fun _ => True) logM (V X) A c ∈ G.lie) ∧
      (∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM (V X) c) 0) ∧
      (∀ A B : Forms[S], (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
        ∀ c, C2 S (fun _ => True) logM (V X) A B c ∈ G.lie)) := by
  obtain ⟨m, aR, haR, _, hR⟩ :=
    retained_propagators_analyticAt_of_wide_regular G hGc hG hconn L hL ha_sf
  obtain ⟨aQ, haQ, hQ⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  obtain ⟨aW, haW, hW⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn L hL
  obtain ⟨aG, haG, hGeo⟩ := retained_landau_moved_real_geometry G hGc hG L hL
  let a := min aR (min aQ (min aW aG))
  refine ⟨m, a, lt_min haR (lt_min haQ (lt_min haW haG)), ?_⟩
  intro S hSL hm hR₁ hT hn ΩD hGrid hWide U α₀ hα₀ hU hReg X α₁ hα₁ hXlie hX hSmall D V
  have hRegD : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) :=
    fun j hj c s hCube _ => hReg j hj c s hCube (fun _ _ => Set.mem_univ _)
  have hWdom := retainedFluctuation_wideDom_of_isWide hWide
  obtain ⟨hsR, hsQ, hsW, hsG⟩ :
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aR ∧ (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aQ ∧
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aW ∧ (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aG := by
    simpa only [a, le_min_iff] using hSmall
  have hK := hW S hSL hR₁ hn hWdom U α₀ hα₀ hU hRegD X hXlie α₁ hα₁ hX hsW
  obtain ⟨hGood, hQan⟩ := hQ S hSL hR₁ hn hWdom U α₀ hα₀ hU hRegD X α₁ hα₁ hX hsQ
  have hRan := (hR S hSL hm hR₁ hT ΩD hGrid hWdom U α₀ hα₀ hU hRegD X hXlie α₁ hα₁ hX hsR).2.2.2.1
  refine ⟨hQan, hRan, hK.1, fun y hy x _ => ((hK.2 y hy).2.2 x).1, hGood, fun hVg => ?_⟩
  obtain ⟨hWR, hQR, hC₂⟩ := hGeo S hSL hR₁ hn hWdom U α₀ hα₀ hU hRegD X α₁ hα₁ hX hsG hVg
  exact ⟨fun y hy x _ => G.unitary _ (hWR y hy x), hQR, fun c => (hC₂ c (hGood c)).1,
    fun A B hA hB c => (hC₂ c (hGood c)).2 A B hA hB⟩

end

end CoreLean.WalkLocal
