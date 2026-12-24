module

public import CoreLean.RetainedBackgroundLayerAnalytic
public import CoreLean.RetainedComplexCurrentProof

@[expose] public section

/-! The analytic and current charts at the same physical background. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  WalkLocal PairConcrete SFBounds LatticeKappa LatticePaths BlockHolonomies
  ConcretePairing MultiscaleAverages RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A
/-- Select the holomorphic gauge, layer average and current charts before
the background grid and field. -/
theorem retained_background_reference_analytic (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ cAdm rM rQ Rcur χ Ccur : ℝ,
      0 < cAdm ∧ 0 < rM ∧ 0 < rQ ∧ 0 < Rcur ∧ 0 < χ ∧ 0 ≤ Ccur ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ min rM (min rQ Rcur) →
      (S.L : ℝ)^2 * α ≤ cAdm → RegularField S hG U α →
      (∀ A : Forms[S], n[U,A] ≤ min (cAdm/4) (min rM rQ) →
        let Z := AverageHolo.moveC U (aC S • A)
        let w := principalAdmissibleTransformation S .mean U Z
        ((∀ x, AnalyticAt ℂ (fun X : Forms[S] => (principalAdmissibleTransformation S .mean U
          (AverageHolo.moveC U (aC S • X)) x : Mat)) A) ∧
          IsAdmissibleRepresentative S .mean U Z w ∧ (A = 0 → w = fun _ => 1) ∧
          ((∀ i x, A i x ∈ G.lieC) → ∀ x, w x ∈ G.complexified)) ∧
        (∀ c : LBond S, AnalyticAt ℂ
          (fun X : Forms[S] => (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) A) ∧
        ((∀ i x, A i x ∈ G.lie) → ∀ F : Forms[S], (∀ i x, F i x ∈ G.lie) → ∀ c,
          Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Z F c ∈ G.lie)) ∧
      ∃ Jhat : lieCForms S hG → Forms[S],
        (∀ A : lieCForms S hG, n[U,A.val] ≤ Rcur → AnalyticAt ℂ Jhat A ∧
          let V := AverageHolo.moveC U (aC S • A.val)
          ((∀ F : Forms[S], (∀ i x, F i x ∈ G.lieC) →
            Qseq S (fun _ => True) (fun W => LogM (W : Mat)) V F = 0 →
            pairForm1 (aC S) F (current (aC S) hG V) = 0) → Jhat A = current (aC S) hG V)) ∧
        (∀ w : Bp S → ℝ, landauWeightOfRate χ w → ∀ A B : lieCForms S hG,
          n[U,A.val] ≤ Rcur → n[U,B.val] ≤ Rcur →
          landauValueNorm w (-3) (Jhat A - Jhat B) ≤ Ccur * landauFieldNorm U w (A.val - B.val)) := by
  obtain ⟨cAdm,hcAdm,hAdm⟩ := retained_background_gauge_chart G hGc hG L hL
  obtain ⟨rM,hrM,hM⟩ := retained_background_moved_layer_analytic G hGc L hL
  obtain ⟨rQ,hrQ,hQ⟩ := complexCurrent_moved_average_analytic_and_real hG hGc L hL
  obtain ⟨Rcur,χ,Ccur,hRcur,hχ,hCcur,_,hJ⟩ := retained_complex_current hG hGc L hL
  refine ⟨cAdm,rM,rQ,Rcur,χ,Ccur,hcAdm,hrM,hrQ,hRcur,hχ,hCcur,?_⟩
  intro S hSL hRM hn U α hα hCap hαAdm hReg
  have hRM₂ : 2 * S.L ≤ S.R * S.L^S.mM := by omega
  have hP (j : ℕ) (hj : j ≤ S.k) : PlaqBoundHS U (S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2) := by
    intro i k x hx
    by_cases hik : i = k
    · subst k
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · exact (hReg.2 j hj).1 i k x hik hx
  refine ⟨?_,?_⟩
  · intro A hA Z w
    obtain ⟨ha,hp,hz,hc,_⟩ := hAdm S hSL hRM₂ U α hα hαAdm hReg A (hA.trans (min_le_left _ _))
    have hValue (i x) : vectorBlockSpacing S x * ‖A i x‖ ≤ rQ := by
      have h := (landauValue_sample_le (fun _ => 1) (-1) A i x).trans ((le_max_left _ _).trans hA)
      have hp : vectorBlockSpacing S x * ‖A i x‖ ≤ min (cAdm/4) (min rM rQ) := by
        simpa only [landauSiteWeight,neg_neg,Real.rpow_one,one_mul] using h
      exact hp.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨⟨ha,hp,hz,hc⟩,
      hM S hSL hn hRM U hReg.1 α hα (hCap.trans (min_le_left _ _)) hP A
        (hA.trans ((min_le_right _ _).trans (min_le_left _ _))),?_⟩
    intro hAL F hFL
    exact (hQ S hSL hRM U hReg.1 hα (hCap.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hP A hValue F).2 hAL hFL
  · obtain ⟨invJ,hJready⟩ := hJ S hSL hRM U hReg.1 hα
      (hCap.trans ((min_le_right _ _).trans (min_le_right _ _))) hP
    let Jhat (A : lieCForms S hG) := retainedComplexCurrent S hG U (invJ A) A.val
    refine ⟨Jhat,?_,?_⟩
    · intro A hA
      exact ⟨(hJready.1 A hA).2.1, (hJready.1 A hA).2.2⟩
    · intro w hw A B hA hB
      exact hJready.2 w hw B A hB hA

end

end CoreLean.RetainedVariational
