module

public import CoreLean.RetainedSupportedInnerBackground
public import CoreLean.RetainedSupportedComplexCurrentBounds

@[expose] public section

/-! The current in the complex interior estimates is the physical current. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete ConcretePairing RetainedGauge WalkLocal SFBounds
  BlockHolonomies LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Q[" V "]" => Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V

/-- The real kernel equation annihilates complex variations, using
the real Lie property of the actual moved averages. -/
theorem retained_supported_complex_kernel_current (hG : G.LieInput) (V : Cfg)
    (hCritical : CriticalField S hG V)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[V] A c ∈ G.lie)
    (K : Forms) (hK : ∀ i x, K i x ∈ G.lieC) (hKQ : Q[V] K = 0) :
    pairForm1 (aC S) K (current (aC S) hG V) = 0 := by
  choose A hA B hB hAB _ _ using fun i x => RelativeAverage.lieC_parts (hK i x)
  have hParts : K = A + Complex.I • B := by
    funext i x
    exact hAB i x
  have hZero := hKQ
  rw [hParts,map_add,map_smul] at hZero
  have hBQ : Q[V] B = 0 := by
    funext c
    have hEq : Q[V] A c + Complex.I • Q[V] B c = 0 := congrFun hZero c
    exact herm_decomp_unique (hQ A hA c).1 (hQ B hB c).1 Matrix.conjTranspose_zero hEq
  have hAQ : Q[V] A = 0 := by simpa only [hBQ,smul_zero,add_zero] using hZero
  let J := current (aC S) hG V
  let F := (pairForm1 (aC S)).flip J
  have hFA : F A = 0 := hCritical A hA hAQ
  have hFB : F B = 0 := hCritical B hB hBQ
  change F K = 0
  rw [hParts,map_add,map_smul,hFA,hFB,smul_zero,add_zero]

/-- The actual supported test current on the complex chart and real
preservation of the moved row average use the same local plaquettes. -/
theorem retained_supported_background_current_chart (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ R θ C : ℝ, 0 < R ∧ 0 < θ ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S)))
      (U : Config N (SequenceAverages.N0 S)),
      S.IsWide ΩD → LatticeKappa.IsGField G U → CriticalCurrentSupport S W U →
      retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W) →
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ ΩD → x ∈ W ∧
        ∀ i : Fin 4, x+unit _ i ∈ W ∧ x-unit _ i ∈ W) →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ R →
      (∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (ε*(a0 S/sp S.L S.k j)^2)) →
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Jhat (A : lieCForms S hG) := P (retainedComplexCurrent S hG U (retainedComplexTestInverse S U A.val) A.val)
    let good (A : lieCForms S hG) := landauFieldNorm U (fun _ => 1) A.val ≤ R
    (∀ A : lieCForms S hG, good A → AnalyticAt ℂ Jhat A) ∧
    (∀ A : lieCForms S hG, good A → (∀ i x, A.val i x ∈ G.lie) →
      let V := AverageHolo.moveC U (aC S•A.val)
      CriticalField S hG V → Jhat A = P (current (aC S) hG V)) ∧
    (∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ A A' : lieCForms S hG, good A → good A' →
      landauValueNorm w (-3) (Jhat A-Jhat A') ≤ C*landauFieldNorm U w (A.val-A'.val)) := by
  obtain ⟨rJ,θ,C,hrJ,hθ,hC,hCurr⟩ := retained_supported_complex_current_uniform hG hGc L hL
  obtain ⟨rQ,hrQ,hQ⟩ := complexCurrent_moved_average_analytic_and_real_of_row_plaquettes hG hGc L hL
  let R := min rJ rQ
  refine ⟨R,θ,C,lt_min hrJ hrQ,hθ,hC,?_⟩
  intro S hSL hRM ΩD W U hΩ hU hSupport hRows hStep ε hε hεR hP
  intro P Jhat good
  obtain ⟨hAn,hLip⟩ := hCurr S hSL hRM ΩD W U hΩ hU hSupport hRows hStep hε
    (hεR.trans (min_le_left _ _)) hP
  refine ⟨fun A hA => (hAn A (hA.trans (min_le_left _ _))).1,?_,?_⟩
  · intro A hA hAr V hV
    have hPR : ComplexCurrentRowPlaquettes S U ε := by
      apply complexCurrent_row_plaquettes_of_region S U hRM
      · intro c hc x hx
        exact (hStep x (rowBox_mem_dirichlet S hRM (retained_nested_wide_margin ΩD hΩ) c hc hx)).1
      · intro j hj i k x hx
        exact hP j hj i k x
          ⟨⟨hx.1.2,hx.1.1⟩,⟨hx.2.1.2,hx.2.1.1⟩,⟨hx.2.2.1.2,hx.2.2.1.1⟩,⟨hx.2.2.2.2,hx.2.2.2.1⟩⟩
    have hSample (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
        vectorBlockSpacing S x * ‖A.val i x‖ ≤ rQ := by
      have h := (landauValue_sample_le (fun _ => 1) (-1) A.val i x).trans
        ((le_max_left _ _).trans (hA.trans (min_le_right _ _)))
      simpa only [landauSiteWeight,neg_neg,Real.rpow_one,one_mul] using h
    apply (hAn A (hA.trans (min_le_left _ _))).2
    intro K hKP hKQ
    have hKL : ∀ i x, K i x ∈ G.lieC := by
      rw [← hKP]
      exact QLieC.piF1_mem hG _ _
    refine retained_supported_complex_kernel_current hG V hV (fun B hB => ?_) K hKL hKQ
    exact (hQ S hSL hRM U hU hε (hεR.trans (min_le_right _ _)) hPR A.val hSample B).2 hAr hB
  · intro w hw A A' hA hA'
    exact hLip w hw A' A (hA'.trans (min_le_left _ _)) (hA.trans (min_le_left _ _))

end

end CoreLean.RetainedVariational
