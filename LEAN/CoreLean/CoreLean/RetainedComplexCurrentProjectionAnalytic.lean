module

public import CoreLean.RetainedComplexCurrentAnalytic
public import CoreLean.RetainedComplexCurrentInverse

@[expose] public section

/-! Holomorphy of the inverse and transposes in the physical current formula. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing PairConcrete SFAnalytic RelativeAverage LatticePaths SFBounds
  WalkLocal SmallFieldBlocks BlockHolonomies BlockFormDirichlet LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer" => LBond S → Mat
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logUnit U

/-- The canonical inverse of the test map on the moved configuration. -/
def retainedComplexTestInverse (U : Cfg) (A : Form) : Module.End ℂ Layer :=
  Ring.inverse ((Q[AverageHolo.moveC U (aC S • A)]).comp (complexCurrentTestField S U))

/-- The current depends analytically on an analytic family of links. -/
theorem complexCurrent_analyticAt_of_links {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (U : E → Cfg) (p₀ : E)
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) :
    AnalyticAt ℂ (fun p => current (aC S) hG (U p)) p₀ := by
  have hF (i j : Fin 4) (x : Fine) :
      AnalyticAt ℂ (fun p => curv (aC S) hG (U p) i j x) p₀ := by
    have hp : AnalyticAt ℂ (fun p => (plaq (U p) i j x : Mat)) p₀ := hol_analyticAt U hU _
    have h := ((piL hG).toContinuousLinearMap.analyticAt _).comp (imW_analyticAt hp)
    exact h.fun_const_smul
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun x => ?_
  simp only [current, Ds2]
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  by_cases hij : j = i
  · simp only [ite_eq_right (not_not_intro hij)]
    exact analyticAt_const
  simp only [ite_eq_left hij, Dbw]
  let z := x - unit (SequenceAverages.N0 S) j
  have hb : AnalyticAt ℂ (fun p => (((U p).val ⟨x, j, false⟩ : Matˣ) : Mat)) p₀ := by
    change AnalyticAt ℂ (fun p => (((U p) j z)⁻¹ : Matˣ).val) p₀
    exact inv_analyticAt (hU j z)
  exact ((Ad_analyticAt hb (hF j i z)).sub (hF j i x)).fun_const_smul

/-- Pointwise analyticity of the layer average and invertibility of the
test map imply analyticity of the transposed current. -/
theorem retainedComplexCurrent_analyticAt (hG : G.LieInput) (U : Cfg) (A : Form)
    (hQ : ∀ F : Form, AnalyticAt ℂ (fun X : Form => Q[AverageHolo.moveC U (aC S • X)] F) A)
    (hUnit : IsUnit ((Q[AverageHolo.moveC U (aC S • A)]).comp (complexCurrentTestField S U))) :
    AnalyticAt ℂ (fun X : Form => retainedComplexCurrent S hG U (retainedComplexTestInverse S U X) X) A := by
  let V (X : Form) := AverageHolo.moveC U (aC S • X)
  let F := complexCurrentTestField S U
  let M (X : Form) := (Q[V X]).comp F
  let T (X : Form) := retainedComplexTestInverse S U X
  have hM (ξ : Layer) : AnalyticAt ℂ (fun X => M X ξ) A := hQ (F ξ)
  have hL : AnalyticAt ℂ (fun X => eclm (M X)) A := eclm_analyticAt hM
  have hLunit : IsUnit (eclm (M A)) := by
    obtain ⟨u, hu⟩ := hUnit
    change (u : Module.End ℂ Layer) = M A at hu
    let w : (Layer →L[ℂ] Layer)ˣ :=
      ⟨eclm (u : Module.End ℂ Layer), eclm ((u⁻¹ : (Module.End ℂ Layer)ˣ) : Module.End ℂ Layer),
        by rw [← eclm_mul, Units.mul_inv, eclm_one],
        by rw [← eclm_mul, Units.inv_mul, eclm_one]⟩
    exact ⟨w, congrArg eclm hu⟩
  have hTa : AnalyticAt ℂ (fun X => eclm (T X)) A := by
    have h := PropagatorsCor.analyticAt_inverse_comp hL hLunit
    simpa only [T, retainedComplexTestInverse, eclm_inverse, M] using h
  let J (X : Form) := current (aC S) hG (V X)
  have hJ : AnalyticAt ℂ J A := complexCurrent_analyticAt_of_links S hG V A fun i x =>
    (RelativeAverage.moveC_analyticAt U (aC S • A) i x).comp (analyticAt_id.fun_const_smul (c := aC S))
  let Ft := transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) F
  have hFJ : AnalyticAt ℂ (fun X => Ft (J X)) A :=
    (Ft.toContinuousLinearMap.analyticAt _).comp hJ
  let Tt (X : Form) := transpose (pairLB S N) (pairLB S N) (pairLB_nondegenerate S N) (T X)
  have hTt : AnalyticAt ℂ (fun X => Tt X (Ft (J X))) A :=
    transpose_analyticAt _ _ _ (apply_analyticAt hTa) hFJ
  let P (X : Form) := QseqStar S (fun _ => True) logUnit (V X)
  have hP : AnalyticAt ℂ (fun X => P X (Tt X (Ft (J X)))) A := by
    unfold P QseqStar
    exact transpose_analyticAt _ _ _ hQ hTt
  exact ((eclm (piF1 hG Set.univ)).analyticAt _).comp hP

private theorem retainedComplexTestInverse_lie (hG : G.LieInput)
    (M T : Module.End ℂ Layer) (hLeft : ∀ ν, T (M ν) = ν)
    (hMap : ∀ ν, (∀ c, ν c ∈ G.lieC) → ∀ c, M ν c ∈ G.lieC)
    (ξ : Layer) (hξ : ∀ c, ξ c ∈ G.lieC) (c : LBond S) : T ξ c ∈ G.lieC := by
  let V : Submodule ℂ Layer := Submodule.pi Set.univ (fun _ => G.lieCSubmodule hG)
  have hV (ν : V) : M ν.val ∈ V := by
    intro b _
    exact hMap ν.val (fun a => ν.property a (Set.mem_univ _)) b
  let M' : Module.End ℂ V := (M.comp V.subtype).codRestrict V hV
  have hInj : Function.Injective M' := by
    intro ν ξ h
    have he : M ν.val = M ξ.val := congrArg Subtype.val h
    exact Subtype.ext ((hLeft ν.val).symm.trans ((congrArg T he).trans (hLeft ξ.val)))
  have hSurj := LinearMap.injective_iff_surjective.mp hInj
  obtain ⟨ν, hν⟩ := hSurj (⟨ξ, fun b _ => hξ b⟩ : V)
  have he : M ν.val = ξ := congrArg Subtype.val hν
  rw [← he, hLeft]
  exact ν.property c (Set.mem_univ _)

/-- The first clause of the current-near-a-gauge-field lemma, with the
weighted inverse estimate for its actual transported test map. -/
theorem retained_complex_current_analytic_inverse_of_row_plaquettes (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r θ C : ℝ, 0 < r ∧ 0 < θ ∧ 0 ≤ C ∧ r ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      ComplexCurrentRowPlaquettes S U εp →
      ∀ (A : lieCForms S hG), landauFieldNorm U (fun _ => 1) A.val ≤ r →
      let V := AverageHolo.moveC U (aC S • A.val)
      let Q := Qseq S (fun _ => True) logUnit V
      let M := Q.comp (complexCurrentTestField S U)
      let T (X : lieCForms S hG) := retainedComplexTestInverse S U X.val
      let Jhat (X : lieCForms S hG) := retainedComplexCurrent S hG U (T X) X.val
      (∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lieC) →
        (∀ c, M ν c ∈ G.lieC) ∧ (∀ c, T A ν c ∈ G.lieC) ∧ M (T A ν) = ν ∧ T A (M ν) = ν) ∧
      (∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ξ,
        complexCurrentWeightedDataNorm S w (T A ξ) ≤ C * complexCurrentWeightedDataNorm S w ξ) ∧
      AnalyticAt ℂ Jhat A ∧
      ((∀ δ : Form1 N (SequenceAverages.N0 S), (∀ i x, δ i x ∈ G.lieC) → Q δ = 0 →
        pairForm1 (aC S) δ (current (aC S) hG V) = 0) → Jhat A = current (aC S) hG V) := by
  obtain ⟨ri, θ, C, hri, hθ, hC, hi⟩ := complexCurrent_weighted_test_inverse_of_row_plaquettes hG hGc L hL
  obtain ⟨ra, hra, ha⟩ := complexCurrent_moved_average_analytic_of_row_plaquettes hGc L hL
  obtain ⟨rl, hrl, hl⟩ := complexCurrent_moved_average_mem_lieC_of_row_plaquettes hG hGc L hL
  let d := blockFormPlaquetteThresholdFor hG hGc L hL
  let r := min (min ri (min ra rl)) d
  have hr : 0 < r := lt_min (lt_min hri (lt_min hra hrl)) (blockFormPlaquetteThresholdFor_pos hG hGc L hL)
  have hri' : r ≤ ri := (min_le_left _ _).trans (min_le_left _ _)
  have hra' : r ≤ ra := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrl' : r ≤ rl := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, θ, C, hr, hθ, hC, min_le_right _ _, ?_⟩
  intro S hSL hRM U hU εp hε hεr hP A hA V Q M T Jhat
  have hA' := complexCurrent_value_le_of_fieldNorm S U A.val hA
  have hA_lie (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : A.val i x ∈ G.lieC := A.property i x
  obtain ⟨T₀, hRight, hLeft, hNorm⟩ := hi S hSL hRM U hU hε (hεr.trans hri') hP A.val (hA.trans hri')
  let e : (Module.End ℂ (LBond S → Mat))ˣ := ⟨M, T₀,
    LinearMap.ext hRight, LinearMap.ext hLeft⟩
  have hTe : T A = T₀ := Ring.inverse_unit e
  have hUnit : IsUnit M := ⟨e, rfl⟩
  have hQlie (B : Form1 N (SequenceAverages.N0 S)) (hB : ∀ i x, B i x ∈ G.lieC) (c : LBond S) :
      Q B c ∈ G.lieC :=
    hl S hSL hRM U hU hε (hεr.trans hrl') hP A.val B hA_lie hB (fun i x => (hA' i x).trans hrl') c
  have hMlie (ν : LBond S → Mat) (hν : ∀ c, ν c ∈ G.lieC) (c : LBond S) :
      M ν c ∈ G.lieC := hQlie _ (complexCurrentTestField_mem S hG U hU ν hν) c
  have hTlie (ξ : LBond S → Mat) (hξ : ∀ c, ξ c ∈ G.lieC) (c : LBond S) :
      T A ξ c ∈ G.lieC := by
    rw [hTe]
    exact retainedComplexTestInverse_lie S hG M T₀ hLeft hMlie ξ hξ c
  have hAa (F : Form1 N (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun X => Qseq S (fun _ => True) logUnit (AverageHolo.moveC U (aC S • X)) F) A.val :=
    ha S hSL hRM U hU hε (hεr.trans hra') hP A.val (fun i x => (hA' i x).trans hra') F
  have hJ : AnalyticAt ℂ Jhat A :=
    (retainedComplexCurrent_analyticAt S hG U A.val hAa hUnit).comp ((lieCForms S hG).subtypeL.analyticAt _)
  refine ⟨fun ν hν => ⟨hMlie ν hν, hTlie ν hν, ?_, ?_⟩, ?_, hJ, ?_⟩
  · rw [hTe, hRight]
  · rw [hTe, hLeft]
  · intro w hw ξ
    rw [hTe]
    exact hNorm w hw ξ
  · intro hCrit
    exact retainedComplexCurrent_eq_of_kernel S hG U hU (T A) A.val
      (complexCurrent_moved_mem S hG U hU A.val hA_lie) hQlie hTlie
      (fun ξ _ => by change M (T A ξ) = ξ; rw [hTe, hRight]) hCrit

theorem retained_complex_current_analytic_inverse (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r θ C : ℝ, 0 < r ∧ 0 < θ ∧ 0 ≤ C ∧ r ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (A : lieCForms S hG), landauFieldNorm U (fun _ => 1) A.val ≤ r →
      let V := AverageHolo.moveC U (aC S • A.val)
      let Q := Qseq S (fun _ => True) logUnit V
      let M := Q.comp (complexCurrentTestField S U)
      let T (X : lieCForms S hG) := retainedComplexTestInverse S U X.val
      let Jhat (X : lieCForms S hG) := retainedComplexCurrent S hG U (T X) X.val
      (∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lieC) →
        (∀ c, M ν c ∈ G.lieC) ∧ (∀ c, T A ν c ∈ G.lieC) ∧ M (T A ν) = ν ∧ T A (M ν) = ν) ∧
      (∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ξ,
        complexCurrentWeightedDataNorm S w (T A ξ) ≤ C * complexCurrentWeightedDataNorm S w ξ) ∧
      AnalyticAt ℂ Jhat A ∧
      ((∀ δ : Form1 N (SequenceAverages.N0 S), (∀ i x, δ i x ∈ G.lieC) → Q δ = 0 →
        pairForm1 (aC S) δ (current (aC S) hG V) = 0) → Jhat A = current (aC S) hG V) := by
  obtain ⟨r,θ,C,hr,hθ,hC,hBlock,h⟩ := retained_complex_current_analytic_inverse_of_row_plaquettes hG hGc L hL
  refine ⟨r,θ,C,hr,hθ,hC,hBlock,?_⟩
  intro S hSL hRM U hU ε hε hεr hP
  exact h S hSL hRM U hU hε hεr (complexCurrent_row_plaquettes_of_global S U hRM hP)
end

end CoreLean.RetainedVariational
