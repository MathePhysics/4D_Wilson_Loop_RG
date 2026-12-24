module

public import CoreLean.RetainedComplexCurrentPointwise
public import CoreLean.RetainedCriticalCurrentSupportedGradient
public import CoreLean.RetainedComplexCurrentProof

@[expose] public section

/-! The complex-current estimates use only the plaquettes of the support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete WalkLocal SFBounds
  SmallFieldBlocks LatticePaths BlockHolonomies ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Q[" V "]" => Qseq S (fun _ => True) (fun U : Matˣ => LogM (U : Mat)) V

/-- Every plaquette used by a retained transported bump is in the
one-step collar of the inner domain. -/
theorem retained_supported_bump_plaquette (ΩD : Set Torus) (hΩ : S.IsWide ΩD) (W : Set Fine)
    (hW : ∀ x : Fine, S.ef x ∈ ΩD → x ∈ W ∧
      ∀ i : Fin 4, x+unit _ i ∈ W ∧ x-unit _ i ∈ W)
    (c : LBond S) (hc : c ∈ retainedLayerBonds S ΩD)
    (κ i : Fin 4) (x : Fine) (hx : (i,x) ∈ bumpTests S c κ) :
    PlaqIn W κ i x := by
  have hD : S.Ω 1 ⊆ ΩD := fun y hy => retained_nested_wide_margin ΩD hΩ y hy y
    (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])
  have hb (y : Fine) (hy : coefficient S c i y ≠ 0) : y ∈ bondsOf (S.ef ⁻¹' ΩD) i := by
    by_contra h
    exact hy (coefficient_zero_outside S ΩD hD c hc i y h)
  rcases (mem_bumpTests c κ i x).mp hx with h | h
  · obtain ⟨hx₀,hx₁⟩ := hb x h
    exact ⟨(hW x hx₀).1,((hW x hx₀).2 κ).1,(hW (x+unit _ i) hx₁).1,
      by
        rw [add_right_comm x]
        exact ((hW (x+unit _ i) hx₁).2 κ).1⟩
  · obtain ⟨hy₀,hy₁⟩ := hb (x+unit _ κ) h
    refine ⟨?_,(hW (x+unit _ κ) hy₀).1,?_,(hW (x+unit _ κ+unit _ i) hy₁).1⟩
    · simpa only [add_sub_cancel_right] using ((hW (x+unit _ κ) hy₀).2 κ).2
    · have he := ((hW (x+unit _ κ+unit _ i) hy₁).2 κ).2
      rw [add_right_comm x (unit _ κ) (unit _ i),add_sub_cancel_right] at he
      exact he

/-- The weighted flux of a supported test uses only its bump plaquettes
and the supported strip for each transported derivative. -/
theorem retained_supported_complex_current_flux (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (W : Set Fine) (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (hW : CriticalCurrentSupport S W U)
    (hWrows : retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W))
    (hWcollar : ∀ x : Fine, S.ef x ∈ ΩD → x ∈ W ∧
      ∀ i : Fin 4, x+unit _ i ∈ W ∧ x-unit _ i ∈ W)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hεs : Real.sqrt N*((S.L : ℝ)^2*ε) ≤ 1/512) (hδ : 0 ≤ δ)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (ε*(a0 S/sp S.L S.k j)^2))
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w) (A A' : Forms) (ν : Rows)
    (hν : RetainedDirichletLayerSupport ΩD ν) :
    let B := (S.L : ℝ)^2*Real.exp ((δ/8)*(8*S.L+7))
    B*landauFieldNorm U (fun _ => 1) A ≤ 1/4096 →
    B*landauFieldNorm U (fun _ => 1) A' ≤ 1/4096 →
    let V := AverageHolo.moveC U (aC S•A)
    let V' := AverageHolo.moveC U (aC S•A')
    ‖complexCurrent_test_pair S hG U V' ν‖ ≤ 128000*currentDataNorm ν ∧
    ‖complexCurrent_test_pair S hG U V' ν-complexCurrent_test_pair S hG U V ν‖ ≤
      12800000*B*landauFieldNorm U w (A'-A)*complexCurrentWeightedDataNorm S (fun y => (w y)⁻¹) ν := by
  have hSmall : 18*Real.sqrt N*(S.L : ℝ)^2*ε ≤ 1 := by
    calc
      _ = 18*(Real.sqrt N*((S.L : ℝ)^2*ε)) := by ring
      _ ≤ 18*(1/512) := mul_le_mul_of_nonneg_left hεs (by norm_num)
      _ ≤ _ := by norm_num
  refine complexCurrent_test_pair_bounds_of_local S hG hRM U hU hε hεs hδ hw A A' ν
    (retainedLayerBonds S ΩD) hν ?_ ?_
  · intro c hc κ i x hx
    have hW' := retained_supported_bump_plaquette ΩD hΩ W hWcollar c hc κ i x hx
    have hPrev := bump_plaquette_in_previous hRM c κ i x ((mem_bumpTests c κ i x).mp hx)
    exact complexCurrent_bump_base_plaquette_of_bound S U hε c κ i x
      (hP _ ((Nat.sub_le _ _).trans c.property.1) κ i x
        ⟨⟨hW'.1,hPrev.1⟩,⟨hW'.2.1,hPrev.2.1⟩,⟨hW'.2.2.1,hPrev.2.2.1⟩,⟨hW'.2.2.2,hPrev.2.2.2⟩⟩)
  · intro c hc i κ x
    exact supportedGradient_bound S hRM U hU hW hε hSmall hP c (hWrows hc) i κ x (ν c)

/-- The physical current on the inner domain is represented by a
holomorphic function with the same weighted Lipschitz estimate as its
supported transported tests. -/
theorem retained_supported_complex_current_uniform (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r θ C : ℝ, 0 < r ∧ 0 < θ ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)),
      S.IsWide ΩD → LatticeKappa.IsGField G U → CriticalCurrentSupport S W U →
      retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W) →
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ ΩD → x ∈ W ∧
        ∀ i : Fin 4, x+unit _ i ∈ W ∧ x-unit _ i ∈ W) →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (ε*(a0 S/sp S.L S.k j)^2)) →
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Jhat (A : lieCForms S hG) := P (retainedComplexCurrent S hG U (retainedComplexTestInverse S U A.val) A.val)
    let good (A : lieCForms S hG) := landauFieldNorm U (fun _ => 1) A.val ≤ r
    (∀ A : lieCForms S hG, good A →
      let V := AverageHolo.moveC U (aC S•A.val)
      AnalyticAt ℂ Jhat A ∧
      ((∀ B : Form1 N (SequenceAverages.N0 S), P B = B →
        Qseq S (fun _ => True) (fun U : Matˣ => LogM (U : Mat)) V B = 0 →
        pairForm1 (aC S) B (current (aC S) hG V) = 0) → Jhat A = P (current (aC S) hG V))) ∧
    (∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ A A' : lieCForms S hG, good A → good A' →
      landauValueNorm w (-3) (Jhat A'-Jhat A) ≤ C*landauFieldNorm U w (A'.val-A.val)) := by
  obtain ⟨ri, _, _, hri, _, _, hriBlock, hPart⟩ := retained_complex_current_analytic_inverse_of_row_plaquettes hG hGc L hL
  obtain ⟨rI, θ, CI, hrI, hθ, hCI, hInverse⟩ := complexCurrent_weighted_test_inverse_of_row_plaquettes hG hGc L hL
  obtain ⟨rLie,hrLie,hLie⟩ := complexCurrent_moved_average_mem_lieC_of_row_plaquettes hG hGc L hL
  let δ := 8 * θ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  obtain ⟨rQ, Cq, hrQ, hCq, hRow⟩ := complexCurrent_weighted_average_control_of_row_plaquettes hGc L hL hδ
  let B := (L : ℝ)^2 * Real.exp ((δ / 8) * (8 * L + 7))
  let K := (L : ℝ)^3 * Real.exp (δ * L)
  let E := Real.sqrt N * (L : ℝ)^2
  let rB := 1 / (4096 * (B + 1))
  let rE := 1 / (512 * (E + 1))
  let r := min (min (min ri rLie) (min rI rQ)) (min rB rE)
  let C := (N : ℝ) * (128000 * CI * (24 * K + 24 * 1280 * K^2 * (CI * (72 * K))) * Cq +
    12800000 * B * (CI * (72 * K)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : 0 < r := lt_min (lt_min (lt_min hri hrLie) (lt_min hrI hrQ))
    (lt_min (by dsimp [rB]; positivity) (by dsimp [rE]; positivity))
  have hri' : r ≤ ri := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrl : r ≤ rLie := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrI' : r ≤ rI := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrQ' : r ≤ rQ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδθ : δ / 8 = θ := by dsimp [δ]; ring
  have ⟨hrSmall, hrPlaq⟩ := complexCurrent_lipschitz_smallness hr.le hB hE
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,θ,C,hr,hθ,by dsimp [C]; positivity,?_⟩
  intro S hSL hRM ΩD W U hΩ hU hSupport hWrows hWcollar ε hε hεr hP
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  have hPR : ComplexCurrentRowPlaquettes S U ε := by
    apply complexCurrent_row_plaquettes_of_region S U hRM
    · intro c hc x hx
      exact (hWcollar x (rowBox_mem_dirichlet S hRM (retained_nested_wide_margin ΩD hΩ) c hc hx)).1
    · intro j hj μ ν x hx
      exact hP j hj μ ν x ⟨⟨hx.1.2,hx.1.1⟩,⟨hx.2.1.2,hx.2.1.1⟩,
        ⟨hx.2.2.1.2,hx.2.2.1.1⟩,⟨hx.2.2.2.2,hx.2.2.2.1⟩⟩
  intro P Jhat good
  have hT (A : lieCForms S hG) (hA : good A) :
      let V := AverageHolo.moveC U (aC S•A.val)
      let M := (Qseq S (fun _ => True) (fun U : Matˣ => LogM (U : Mat)) V).comp (complexCurrentTestField S U)
      let T := retainedComplexTestInverse S U A.val
      (∀ ξ, M (T ξ) = ξ) ∧ (∀ ξ, T (M ξ) = ξ) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ξ,
        complexCurrentWeightedDataNorm S w (T ξ) ≤ CI*complexCurrentWeightedDataNorm S w ξ := by
    intro V M T
    obtain ⟨T₀,hRight,hLeft,hNorm⟩ := hInverse S hSL hRM U hU hε (hεr.trans hrI') hPR A.val
      (hA.trans hrI')
    let e : (Module.End ℂ (LBond S → Mat))ˣ := ⟨M,T₀,LinearMap.ext hRight,LinearMap.ext hLeft⟩
    have he : T = T₀ := Ring.inverse_unit e
    rw [he]
    exact ⟨hRight,hLeft,hNorm⟩
  have hQlie (A : lieCForms S hG) (hA : good A) (B : Form1 N (SequenceAverages.N0 S))
      (hB : ∀ i x, B i x ∈ G.lieC) :
      ∀ c, Qseq S (fun _ => True) (fun U : Matˣ => LogM (U : Mat))
        (AverageHolo.moveC U (aC S•A.val)) B c ∈ G.lieC :=
    hLie S hSL hRM U hU hε (hεr.trans hrl) hPR A.val B A.property hB
      (complexCurrent_value_le_of_fieldNorm S U A.val (hA.trans hrl))
  constructor
  · intro A hA
    obtain ⟨_,_,hHol,_⟩ := hPart S hSL hRM U hU hε (hεr.trans hri') hPR A (hA.trans hri')
    let Pc : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
      LinearMap.toContinuousLinearMap P
    refine ⟨(Pc.analyticAt _).comp hHol,?_⟩
    intro hCrit
    exact retained_complex_current_eq_on_domain hG ΩD hΩ hRM₂ U hU _ A.val
      (hT A hA).1 (hT A hA).2.1 (hQlie A hA) hCrit
  · intro w hw A A' hA hA'
    change landauFieldNorm U (fun _ => 1) A.val ≤ r at hA
    change landauFieldNorm U (fun _ => 1) A'.val ≤ r at hA'
    have hwδ : RetainedAverageWeight S δ w := by
      unfold RetainedAverageWeight
      rw [hδθ]
      exact hw
    have epsSmall : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512 := by
      rw [hSL, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hεr hE).trans hrPlaq
    have hBsmall (X : Form1 N (SequenceAverages.N0 S)) (hX : landauFieldNorm U (fun _ => 1) X ≤ r) :
        (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7)) * landauFieldNorm U (fun _ => 1) X ≤ 1 / 4096 := by
      rw [hSL]
      exact (mul_le_mul_of_nonneg_left hX hB).trans hrSmall
    let V := AverageHolo.moveC U (aC S • A.val)
    let V' := AverageHolo.moveC U (aC S • A'.val)
    obtain ⟨hR,hL,hI⟩ := hT A hA
    obtain ⟨hR',hL',hI'⟩ := hT A' hA'
    obtain ⟨hq, hqDiff⟩ :=
      hRow S hSL hRM U hU hε (hεr.trans hrQ') hPR A.val A'.val (hA.trans hrQ') (hA'.trans hrQ')
    have hFlux (ν : LBond S → Mat) (hν : RetainedDirichletLayerSupport ΩD ν) :=
      retained_supported_complex_current_flux hG ΩD hΩ hRM W U hU hSupport hWrows hWcollar hε epsSmall hδ hP
      hwδ A.val A'.val ν hν (hBsmall _ hA) (hBsmall _ hA')
    have hWeight (u : Bp S → ℝ) (hu : RetainedAverageWeight S δ u) : landauWeightOfRate θ u := by
      unfold RetainedAverageWeight at hu
      rw [hδθ] at hu
      exact hu
    have h := complexCurrent_weighted_pointwise_on_domain S hG hRM ΩD hΩ U hU A.val A'.val hδ hCI hCq
      (B := (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7))) (by positivity) hwδ
      (by simpa only [LinearMap.comp_apply] using hR)
      (by simpa only [LinearMap.comp_apply] using hR')
      (by simpa only [LinearMap.comp_apply] using hL)
      (by simpa only [LinearMap.comp_apply] using hL')
      (fun u hu ξ => hI u (hWeight u hu) ξ)
      (fun u hu ξ => hI' u (hWeight u hu) ξ)
      (fun b F => by simpa only [mul_assoc] using hq b F)
      (fun b F => by simpa only [mul_assoc] using hqDiff w hwδ b F)
      (hQlie A hA) (hQlie A' hA') hFlux
    simpa only [Jhat, P, ← map_sub, C, B, K, retainedAverageWeightLoss, hSL] using h

end

end CoreLean.RetainedVariational

