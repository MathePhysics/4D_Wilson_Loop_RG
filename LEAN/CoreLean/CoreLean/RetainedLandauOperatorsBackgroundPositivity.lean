import CoreLean.RetainedFluctuationPropagatorPositivityPath
import CoreLean.RetainedFluctuationPropagatorRealCurrent
import CoreLean.RetainedFluctuationPropagatorRealChart
import CoreLean.RetainedLandauOperatorsMovedPlaquettes
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! Positivity transported from the real background along the admissible field chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete CompressedInverse SmallFieldBlocks SequenceSymmetry
  WalkBridge MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," ΩD "]" =>
  (⟨fun _ => True, logM, V, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- The retained fine space is fixed throughout the gauge path.
/-- A continuous invertible real gauge path preserves strict positivity
of the uncorrected supported Green operator and its precision. -/
theorem retained_landau_uncorrected_positive_along_gauge_path {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : unitInterval → Config N (SequenceAverages.N0 S))
    (hV : ∀ t, LatticeKappa.IsGField G (V t))
    (hW : ∀ t, ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S (V t) y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ t, ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c,
      Qseq S (fun _ => True) logM (V t) A c ∈ G.lie)
    (hUnits : ∀ t, RetainedPropagatorInvertible hG ΩD (V t)) :
    let X := retainedRealForms hG ΩD
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T (t : unitInterval) := DeltaAD S hG (fun _ => True) logM (V t) 1 D (aC_ne S)
    let F (t : unitInterval) := GsD S hG (fun _ => True) logM (V t) 1 D (aC_ne S)
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    Continuous (fun t => SFAnalytic.eclm (F t)) →
    (∀ A ∈ X, A ≠ 0 → 0 < (B (F 0 A) A).re) →
    ∀ t A, A ∈ X → A ≠ 0 → 0 < (B (F t A) A).re ∧ 0 < (B A (T t A)).re := by
  intro X D P T F B hCont hStart
  let Bx := retainedFluctuation_physical_real_pair hG ΩD
  have hP := piF1_idem hG D
  have hT (t : unitInterval) (A : Forms) (hA : A ∈ X) :
      ((P ∘ₗ T t ∘ₗ P) A) ∈ X :=
    retainedFluctuation_uncorrected_precision_real hG ΩD (V t) (hV t) (hW t) (hUnits t) (hQ t) A hA
  have hF (t : unitInterval) (A : Forms) (hA : A ∈ X) : F t A ∈ X :=
    retainedFluctuation_cinv_mem_real hG ΩD (V t) (T t) (hUnits t).2.2 (hT t) A hA
  let R (t : unitInterval) : Module.End ℝ X :=
    (((F t).restrictScalars ℝ).comp X.subtype).codRestrict X (fun x => hF t x.1 x.2)
  have hVal (t : unitInterval) (x : X) : (R t x).1 = F t x.1 := rfl
  have hSym (t : unitInterval) (x y : X) : Bx x (R t y) = Bx y (R t x) := by
    change (B x.1 (F t y.1)).re = (B y.1 (F t x.1)).re
    apply congrArg Complex.re
    have ht := hUnits t
    exact (GsD_symm S hG data[V t,ΩD] ht.1 ht.2.1 ht.2.2 x.1 y.1).symm.trans
      (pairForm1_symm _ _ _)
  have hSurj (t : unitInterval) : Function.Surjective (R t) := by
    apply LinearMap.injective_iff_surjective.1
    intro x y h
    have hL (z : X) : P (T t (F t z.1)) = z.1 := by
      exact (P_T_cinv hP (hUnits t).2.2 z.1).trans z.2.1
    have he : F t x.1 = F t y.1 := congrArg Subtype.val h
    exact Subtype.ext ((hL x).symm.trans ((congrArg (fun A => P (T t A)) he).trans (hL y)))
  have hStart' (x : X) (hx : x ≠ 0) : 0 < Bx x (R 0 x) := by
    change 0 < (B x.1 (F 0 x.1)).re
    rw [pairForm1_symm _ x.1]
    exact hStart x.1 x.2 (fun hz => hx (Subtype.ext hz))
  have hSep (x : X) (hx : ∀ y, Bx x y = 0) : x = 0 := by
    by_contra hn
    exact (hStart' x hn).ne' (hx (R 0 x))
  have hMap : Continuous fun p : unitInterval × X => R p.1 p.2 := by
    have hh : Continuous fun p : unitInterval × X => F p.1 p.2.1 :=
      (hCont.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
    exact hh.subtype_mk (fun p => hF p.1 p.2.1 p.2.2)
  let BxL := Bx.toContinuousBilinearMap
  have hQf : Continuous fun p : unitInterval × X => Bx p.2 (R p.1 p.2) := by
    have hL : Continuous fun p : unitInterval × X => BxL p.2 (R p.1 p.2) :=
      (BxL.continuous.comp continuous_snd).clm_apply hMap
    simpa only [BxL, LinearMap.toContinuousBilinearMap_apply] using hL
  have hPos := retainedFluctuation_bilinear_posdef_path Bx R hSep hQf hSym hSurj hStart'
  have hGreen (t : unitInterval) (A : Forms) (hA : A ∈ X) (hne : A ≠ 0) :
      0 < (B (F t A) A).re := by
    have h := hPos t ⟨A,hA⟩ (fun hz => hne (congrArg (fun z : X => z.1) hz))
    change 0 < (B A (F t A)).re at h
    rwa [pairForm1_symm _ A] at h
  intro t A hA hne
  let f := (P ∘ₗ T t ∘ₗ P) A
  have hf : f ∈ X := hT t A hA
  have hSolve : F t f = A := by
    change cinv P (T t) (P (T t (P A))) = A
    rw [cinv_P hP, cinv_T_P hP (hUnits t).2.2, hA.1]
  have hfn : f ≠ 0 := by
    intro hn
    rw [hn, map_zero] at hSolve
    exact hne hSolve.symm
  have hGpos := hGreen t f hf hfn
  rw [hSolve] at hGpos
  change 0 < (B A (piF1 hG D (T t (P A)))).re at hGpos
  rw [← CriticalSequence.piF1_symm hG D (aC S), hA.1] at hGpos
  exact ⟨hGreen t A hA hne, hGpos⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
-- Apply the same uniform wide estimates to each point of the real line in the chart.
/-- The uncorrected precision and Green operator are positive at a
sufficiently small real moved pair on the actual wide Dirichlet domain. -/
theorem retained_landau_uncorrected_positive_of_moved_wide (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM →
      21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      let D := S.ef ⁻¹' ΩD
      let V := AverageHolo.moveC U (truncD S D X)
      LatticeKappa.IsGField G V →
      let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
      let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
      ∀ A : Form1 N (SequenceAverages.N0 S), A ∈ retainedRealForms hG ΩD → A ≠ 0 →
        0 < (pairForm1 (aC S) (F A) A).re ∧ 0 < (pairForm1 (aC S) A (T A)).re := by
  obtain ⟨aX, haX, hRealX⟩ := retainedFluctuation_truncD_lie_of_gauge_move_uniform G hGc
  obtain ⟨aG, haG, hGeo⟩ := retained_landau_moved_real_geometry G hGc hG R.L R.three_le_L
  obtain ⟨mW, aW, r, B₀, haW, _, _, _, _, _, hProp⟩ :=
    retained_propagators_of_wide_regular R G hGc hG hconn
      (Cn := 1) (a_sf := 1) (δ_base := 1) (B_base := 0) le_rfl zero_lt_one zero_lt_one
  obtain ⟨Bβ, _, hMix⟩ := hProp 0 le_rfl zero_lt_one
  obtain ⟨B'₀, B'β, _, _, hWideProp⟩ := hMix 1 zero_lt_one le_rfl
  let a := min aX (min aG aW)
  refine ⟨mW, a, lt_min haX (lt_min haG haW), ?_⟩
  intro S hSL hm hR hTor hn ΩD hGrid hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSmall D V hV T F
  let Xₜ (t : unitInterval) := ((t : ℝ) : ℂ) • X
  let Vₜ (t : unitInterval) := AverageHolo.moveC U (truncD S D (Xₜ t))
  let Gₜ (t : unitInterval) := GsD S hG (fun _ => True) logM (Vₜ t) 1 D (aC_ne S)
  have hBoundX : α₁ ≤ aX :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ)^S.mM * α₀)).trans
      (hSmall.trans (min_le_left _ _))
  have hLie := hRealX S D hWide U X α₁ hα₁ hBoundX hU hV hX
  have hGauge := retainedFluctuation_real_chart_path G D U X hU hLie
  have hPathReg := retainedFluctuation_regCovFieldOn_chart_path D U X hX
  have hPathLie (t : unitInterval) (i : Fin 4) (x : Site (SequenceAverages.N0 S))
      (hx : x ∈ nearD S D) : Xₜ t i x ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem _ (hXc i x hx)
  have hPropₜ (t : unitInterval) := hWideProp S hSL hm hR hTor ΩD hGrid hWide U α₀ hα₀ hU hReg
    (Xₜ t) (hPathLie t) α₁ hα₁ (hPathReg t) (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hGeoₜ (t : unitInterval) := hGeo S hSL hR hn hWide U α₀ hα₀ hU hReg (Xₜ t) α₁ hα₁
    (hPathReg t) (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))) (hGauge t)
  have hCov (t : unitInterval) (y : Site (SequenceAverages.N0 S)) (hy : y ∈ detB S.toDomSeq)
      (x : Site (SequenceAverages.N0 S)) (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
      (Wf S (Vₜ t) y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ ((hGeoₜ t).1 y hy x)
  have hCont : Continuous fun t => SFAnalytic.eclm (Gₜ t) := by
    apply continuous_iff_continuousAt.2
    intro t
    let K (Y : Form1 N (SequenceAverages.N0 S)) :=
      GsD S hG (fun _ => True) logM (AverageHolo.moveC U (truncD S D Y)) 1 D (aC_ne S)
    let z := ((t : ℝ) : ℂ)
    have hAn : AnalyticAt ℂ (fun Y => SFAnalytic.eclm (K Y)) (z • X) :=
      SFAnalytic.eclm_analyticAt (hPropₜ t).analytic.2.2.2.2
    have hLine : AnalyticAt ℂ (fun w : ℂ => w • X) z := analyticAt_id.smul analyticAt_const
    have hAn' : AnalyticAt ℂ (fun w : ℂ => SFAnalytic.eclm (K (w • X))) z :=
      AnalyticAt.comp (f := fun w : ℂ => w • X) (x := z) hAn hLine
    let inclusion (s : unitInterval) := ((s : ℝ) : ℂ)
    have hInclusion : ContinuousAt inclusion t :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).continuousAt
    exact ContinuousAt.comp (f := inclusion) (x := t) hAn'.continuousAt hInclusion
  have hZero : Vₜ 0 = U := by
    funext i x
    simp [Vₜ, Xₜ, AverageHolo.moveC, truncD]
  have hOne : Vₜ 1 = V := by simp [Vₜ, Xₜ, V]
  have hStart (A : Form1 N (SequenceAverages.N0 S)) (hA : A ∈ retainedRealForms hG ΩD) (hne : A ≠ 0) :
      0 < (pairForm1 (aC S) (Gₜ 0 A) A).re := by
    change 0 < (pairForm1 (aC S) (GsD S hG (fun _ => True) logM (Vₜ 0) 1 D (aC_ne S) A) A).re
    rw [hZero]
    exact ((hPropₜ 0).positive.2.2.2.2.2 A hA.1 hA.2 hne).1
  have h := retained_landau_uncorrected_positive_along_gauge_path hG ΩD Vₜ hGauge hCov
    (fun t => (hGeoₜ t).2.1) (fun t => (hPropₜ t).invertible) hCont hStart 1
  simpa only [hOne] using h

end

end CoreLean.WalkLocal
