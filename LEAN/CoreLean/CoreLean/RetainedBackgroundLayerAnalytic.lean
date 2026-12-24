module

public import CoreLean.RetainedBackgroundGauge
public import CoreLean.RetainedComplexCurrentRow
public import CoreLean.PropagatorsCorWideAverages

@[expose] public section

/-! The iterated physical averages of the complex background. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge WalkLocal PairConcrete SFBounds RelativeAverage BlockHolonomies
  BlockFormDirichlet.LayerBump SFBox Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The actual iterated layer averages of a small background
perturbation are holomorphic on the physical row cones. -/
theorem retained_background_moved_layer_analytic_on_rows (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom), S.L = L →
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    4 * S.L ≤ S.R * S.L ^ S.mM → ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ r →
      (∀ c : LBond S, 0 < c.scale → PlaqBoundHS U (rowBox S c)
        (ε * (a0 S / sp S.L S.k (c.scale - 1))^2)) →
    ∀ A : Forms[S], landauFieldNorm U (fun _ => 1) A ≤ r →
    ∀ c : LBond S, AnalyticAt ℂ
      (fun X : Forms[S] => (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) A := by
  obtain ⟨δ, hδ, hCone⟩ := Qseq_analyticAt_and_good_of_box_logs_uniform G hGc L hL
  let K := 19 * Real.sqrt N * (L : ℝ)^2
  let d := min (δ / 4) (1 / 256)
  let r := d / (K + L + 1)
  have hK : 0 ≤ K := by unfold K; positivity
  have hr : 0 < r := div_pos (lt_min (by positivity) (by norm_num)) (by positivity)
  refine ⟨r, hr, ?_⟩
  intro S hSL hn hRM U hU ε hε hεr hP A hA c
  let V (X : Forms[S]) := AverageHolo.moveC U (aC S • X)
  have hLink (i) (x) : AnalyticAt ℂ (fun X : Forms[S] => (V X i x : Mat)) A :=
    (RelativeAverage.moveC_analyticAt U (aC S • A) i x).comp
      (analyticAt_id.fun_const_smul (c := aC S))
  change AnalyticAt ℂ (fun X : Forms[S] => (averaged S (V X) c.scale c.val.2.2 (crd S c.scale c.val.2.1) : Mat)) A
  apply SFAnalytic.Mpow_analyticAt_active V hLink (fun l _ => hn l) c.scale c.property.1
  by_cases h₀ : c.scale = 0
  · rw [h₀]
    trivial
  have hj := Nat.pos_of_ne_zero h₀
  let s := K * ε
  let t := (L : ℝ) * r
  have hs : 0 ≤ s := mul_nonneg hK hε
  have ht : 0 ≤ t := by unfold t; positivity
  have hst : s + t ≤ d := by
    have he : r * (K + L + 1) ≤ d := (le_div_iff₀ (by positivity : 0 < K + L + 1)).1 le_rfl
    unfold s t
    linarith only [he, mul_le_mul_of_nonneg_left hεr hK, hr.le]
  have hSmall : s + t ≤ 1 / 256 := hst.trans (min_le_right _ _)
  have hBaseSmall : 12 * Real.sqrt N * (S.L : ℝ)^2 * ε ≤ 1 / 4 := by
    rw [hSL]
    have h : 19 * Real.sqrt N * (L : ℝ)^2 * ε ≤ 1 / 256 := (le_add_of_nonneg_right ht).trans hSmall
    nlinarith only [h, show 0 ≤ Real.sqrt N * (L : ℝ)^2 * ε by positivity]
  obtain ⟨u, hu, hLog⟩ := rowBox_gauge_logs_on_box S U hU hε hBaseSmall c hj (hP c hj)
  have hBase (e) (he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2) :
      ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
        ‖X‖ ≤ s * ((S.L : ℝ)^c.scale)⁻¹ := by
    have h := (Finset.mem_filter.mp he).2
    obtain ⟨X, hX, hXn⟩ := hLog ⟨e.1,e.2,true⟩ (Xc_subset_rowBox S c h.1) (Xc_subset_rowBox S c h.2)
    exact ⟨X,hX,by simpa only [s,K,hSL] using hXn⟩
  have hValue (i x) : vectorBlockSpacing S x * ‖A i x‖ ≤ r := by
    have h := (landauValue_sample_le (fun _ => 1) (-1) A i x).trans ((le_max_left _ _).trans hA)
    simpa only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] using h
  have hMove (e) (he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2) :
      ‖(aC S • A) e.2 e.1‖ ≤ t * ((S.L : ℝ)^c.scale)⁻¹ := by
    simpa only [t,hSL] using complexCurrent_moved_row_size S hRM c hj A hr.le hValue e he
  have hLogV (e) (he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2) :
      ∃ X : Mat, ((V A).gauge u) e.2 e.1 = expU (Complex.I • X) ∧
        ‖X‖ < δ * ((S.L : ℝ)^c.scale)⁻¹ := by
    obtain ⟨X,hX,hXn⟩ := complexCurrent_moved_row_logs S U c u hu (aC S • A)
      hs ht hSmall hBase hMove e he
    have hn : 2 * (s + t) < δ := by linarith only [hst.trans (min_le_left _ _),hδ]
    have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    exact ⟨X,hX,hXn.trans_lt (mul_lt_mul_of_pos_right hn (inv_pos.mpr (pow_pos hLp _)))⟩
  exact (hCone S hSL hn c V A u hu (fun e _ => hLink e.2 e.1) hLogV).1

/-- The global plaquette bound supplies the local row charts of the moved averages. -/
theorem retained_background_moved_layer_analytic (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom), S.L = L →
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    4 * S.L ≤ S.R * S.L ^ S.mM → ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (ε * (a0 S / sp S.L S.k j)^2)) →
    ∀ A : Forms[S], landauFieldNorm U (fun _ => 1) A ≤ r →
    ∀ c : LBond S, AnalyticAt ℂ
      (fun X : Forms[S] => (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) A := by
  obtain ⟨r, hr, hRows⟩ := retained_background_moved_layer_analytic_on_rows G hGc L hL
  refine ⟨r, hr, ?_⟩
  intro S hSL hn hRM U hU ε hε he hP
  apply hRows S hSL hn hRM U hU ε hε he
  intro c _ i k x hp
  have hAt (z : Site (SequenceAverages.N0 S)) (hz : z ∈ rowBox S c) : z ∈ S.toDomSeq.Ω (c.scale - 1) :=
    S.mem_toDomSeq_Ω.mpr (rowBox_mem_prev S hRM c hz)
  exact hP (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1) i k x
    ⟨hAt _ hp.1, hAt _ hp.2.1, hAt _ hp.2.2.1, hAt _ hp.2.2.2⟩

omit [NeZero N] in
/-- Holomorphy of the actual data in the principal admissible gauge
follows by endpoint covariance of the iterated averages. -/
theorem retained_background_gauged_layer_analytic {S : SeqDom} (U : Cfg[S]) (A : Forms[S])
    (c : LBond S)
    (hM : AnalyticAt ℂ (fun X : Forms[S] => (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) A)
    (hW : ∀ x, AnalyticAt ℂ (fun X : Forms[S] =>
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • X)) x : Mat)) A) :
    AnalyticAt ℂ (fun X : Forms[S] =>
      let Z := AverageHolo.moveC U (aC S • X)
      let w := principalAdmissibleTransformation S .mean U Z
      (layerData S (Z.gauge w) c : Mat)) A := by
  let Z (X : Forms[S]) := AverageHolo.moveC U (aC S • X)
  let w (X : Forms[S]) := principalAdmissibleTransformation S .mean U (Z X)
  let x := crd S 0 c.val.2.1
  let y := crd S 0 (S.bend c.scale c.val.2.1 c.val.2.2)
  have hEq (X : Forms[S]) : (layerData S ((Z X).gauge (w X)) c : Mat) =
      (w X x : Mat) * (layerData S (Z X) c : Mat) * ((w X y)⁻¹ : Matˣ).val := by
    rw [layerData_gauge]
    rfl
  simpa only [Z, w, hEq] using ((hW x).fun_mul hM).fun_mul (inv_analyticAt (hW y))

/-- The equality of the moved layer averages and prescribed data
extends from the real data to the complex Lie data. -/
theorem retained_background_layer_eq_of_real {S : SeqDom} (hGc : IsClosed G.mats)
    (U : Cfg[S]) (V₀ : LBond S → Matˣ) (φ : (LBond S → Mat) → Forms[S]) {r : ℝ} (hr : 0 < r)
    (hφ : ∀ B : LBond S → Mat, ‖B‖ < r → AnalyticAt ℂ φ B)
    (hM : ∀ B : LBond S → Mat, ‖B‖ < r → ∀ c : LBond S, AnalyticAt ℂ
      (fun X : Forms[S] => (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) (φ B))
    (hW : ∀ B : LBond S → Mat, ‖B‖ < r → ∀ x, AnalyticAt ℂ (fun X : Forms[S] =>
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • X)) x : Mat)) (φ B))
    (hReal : ∀ B : LBond S → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let Z := AverageHolo.moveC U (aC S • φ B)
      layerData S (Z.gauge (principalAdmissibleTransformation S .mean U Z)) = retainedBackgroundMovedData V₀ B) :
    ∀ B : LBond S → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      let Z := AverageHolo.moveC U (aC S • φ B)
      layerData S (Z.gauge (principalAdmissibleTransformation S .mean U Z)) = retainedBackgroundMovedData V₀ B := by
  intro B hB hLie
  funext c
  apply Units.ext
  let F (X : LBond S → Mat) :=
    let Z := AverageHolo.moveC U (aC S • φ X)
    (layerData S (Z.gauge (principalAdmissibleTransformation S .mean U Z)) c : Mat)
  let H (X : LBond S → Mat) := (retainedBackgroundMovedData V₀ X c : Mat)
  have hF (X : LBond S → Mat) (hX : ‖X‖ < r) : AnalyticAt ℂ F X :=
    (retained_background_gauged_layer_analytic U (φ X) c (hM X hX c) (hW X hX)).comp_of_eq (hφ X hX) rfl
  have hH (X : LBond S → Mat) (_ : ‖X‖ < r) : AnalyticAt ℂ H X :=
    retained_background_moved_data_analyticAt V₀ X c
  exact retained_background_extend_real_identity hGc hr F H hF hH
    (fun X hX hL => congrArg (fun z : LBond S → Matˣ => (z c : Mat)) (hReal X hX hL))
    B hB hLie

end

end CoreLean.RetainedVariational
