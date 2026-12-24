module

public import CoreLean.RetainedBackgroundQuantitative
public import CoreLean.RetainedBackgroundComplexChart
public import CoreLean.RetainedBackgroundMinimiser
public import CoreLean.RetainedBackgroundMovedDataRegular

@[expose] public section

/-! Assemble the four manuscript clauses on the common physical chart. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  WalkLocal PairConcrete SFBounds Filter Topology BlockFormDirichlet ConcretePairing
  RetainedAxialRepresentative LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Layer" => retainedLayerBonds S Ω
local notation "Lie[" hG "]" => lieCForms S hG
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A

private theorem background_layer_data_real (hG : G.LieInput) {U : Cfg}
    {α₀ a₄ B_H C₆ s B₅ CJ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (V₀ : LBond S → Matˣ) (B : Rows)
    (hEq : retainedBackgroundConstraint V₀ B =
      constraintField S .mean (retainedBackgroundMovedData V₀ B) (layerData S U))
    (hNear : RetainedNearbyCriticalConclusion hG S U (retainedBackgroundMovedData V₀ B) s B₅ CJ
      (fun z => retainedCriticalSolution d (fun c => z c.val))
      (fun z => retainedCriticalSolutionOne d (fun c => z c.val))) :
    let A := retainedBackgroundSolution d V₀ B
    let Z := AverageHolo.moveC U (aC S • A)
    layerData S (Z.gauge (principalAdmissibleTransformation S .mean U Z)) = retainedBackgroundMovedData V₀ B := by
  have hA : retainedBackgroundSolution d V₀ B =
      retainedCriticalSolution d (fun c =>
        constraintField S .mean (retainedBackgroundMovedData V₀ B) (layerData S U) c.val) := by
    unfold retainedBackgroundSolution
    rw [hEq]
  dsimp only
  rw [hA]
  exact hNear.2.2.2.2.2.2.1.2
/-- The physical background field at the common p27, p25 and nearby
critical charts, with the original p6 orbit for each real move. -/
theorem retained_background_field_at (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {U : Cfg}
    {α₀ a₄ B_H C₆ a₅ B₅ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hCrit : RetainedCriticalConfigurationsConclusion d a₅ B₅) (hCurrent₀ : CriticalField S hG U)
    (hAn : RetainedCriticalSolutionsAnalytic d) (V₀ : LBond S → Matˣ)
    {ε aV0 C_d' Ccf r r₁ r₀ η α αMax ρ R χ θ β δ Ccur C₇ rGreen BGreen CJ : ℝ}
    (hε : 0 ≤ ε) (hr : 0 < r) (hr₀ : r ≤ r₁) (hr₁ : r₁ ≤ r₀)
    (hProj : Real.sqrt N * r ≤ r₁) (hProj₁ : Real.sqrt N * r₁ ≤ r₀) (hεr : ε ≤ r / 2)
    (hCcf : 0 ≤ Ccf) (hBd : 0 ≤ d.B) (hCcur : 0 ≤ Ccur) (hC₇ : 0 ≤ C₇) (hBGreen : 0 ≤ BGreen)
    (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hδχ : δ ≤ χ) (hδg : δ ≤ rGreen / 8)
    (hD₀ : d.B * (Ccf * r₀) ≤ a₄) (hD₁ : Ccf * r₀ ≤ a₅) (hη : Ccf * r₁ ≤ η)
    (hα : 0 ≤ α) (hαMax : α ≤ αMax) (hρ : 0 < ρ) (hR : 0 < R)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N))
    (hSmall : (S.L : ℝ)^2 * (C₇ * (Ccf * r₁)) ≤ ρ) (hCurrentSmall : C₇ * (Ccf * r₁) < R)
    (hU : RegularField S hG U α) (hU' : RegularField S hG U aV0)
    (hGreen : RetainedGlobalGreenClaims hG Ω U rGreen BGreen)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM' : 27 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hChart : RetainedBackgroundConstraintAt V₀ r₀ Ccf)
    (Ψ : (Layer → Mat) → Forms)
    (hTriple : ∀ ν : Layer → Mat, (∀ c, ν c ∈ G.lieC) → retainedLinearisingLayerNorm Ω (fun _ => 1) ν ≤ η →
      Ψ ν = retainedCriticalSolution d ν ∧ AnalyticAt ℂ Ψ ν ∧
      retainedTripleResponseNorm U (fun _ => 1) β (Ψ ν) ≤
        C₇ * retainedLinearisingLayerNorm Ω (fun _ => 1) ν ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ Δν : Layer → Mat, (∀ c, Δν c ∈ G.lieC) →
        retainedTripleResponseNorm U w β (fderiv ℂ Ψ ν Δν) ≤ C₇ * retainedLinearisingLayerNorm Ω w Δν)
    (hNearby : ∀ B : Rows, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      let V := retainedBackgroundMovedData V₀ B
      let b := retainedBackgroundConstraint V₀ B
      let s := α₀ + nearbyCriticalLayerNorm S b
      b = constraintField S .mean V (layerData S U) ∧ (∀ c, b c ∈ G.lie) ∧
      RetainedNearbyCriticalConclusion hG S U V s B₅ CJ
        (fun z => retainedCriticalSolution d (fun c => z c.val))
        (fun z => retainedCriticalSolutionOne d (fun c => z c.val)))
    (hBudget : ∀ B : Rows, ‖B‖ ≤ ε →
      (1 + CJ) * (1 + 10 * B₅) * (α₀ + nearbyCriticalLayerNorm S (retainedBackgroundConstraint V₀ B)) ≤ aV0)
    (hMovedReg : ∀ B : Rows, ‖B‖ ≤ ε → (∀ c, B c ∈ G.lie) →
      RegularData S (retainedBackgroundMovedData V₀ B) (C_d' * ε))
    (hOrbitGauge : RetainedMinimalOrbitGaugeAt hG S aV0)
    (hOrbit : ∀ B : Rows, ‖B‖ ≤ ε → (∀ c, B c ∈ G.lie) →
      let V := retainedBackgroundMovedData V₀ B
      ∃ U' : Cfg, MinimalField S hG aV0 V U' ∧
        ∀ W : Cfg, W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
          ∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧
            W = U'.gauge u)
    (hGaugeChart : ∀ A : Forms, n[U,A] ≤ C₇ * (Ccf * r₁) →
      let Z := AverageHolo.moveC U (aC S • A)
      let w := principalAdmissibleTransformation S .mean U Z
      (∀ x, AnalyticAt ℂ (fun X : Forms => (principalAdmissibleTransformation S .mean U
        (AverageHolo.moveC U (aC S • X)) x : Mat)) A) ∧
      IsAdmissibleRepresentative S .mean U Z w ∧
      (A = 0 → w = fun _ => 1) ∧
      ((∀ i x, A i x ∈ G.lieC) → ∀ x, w x ∈ G.complexified))
    (hAvg : ∀ A : Forms, n[U,A] ≤ C₇ * (Ccf * r₁) → ∀ c : LBond S, AnalyticAt ℂ
      (fun X : Forms => (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) A)
    (hQ : ∀ A : Forms, n[U,A] ≤ C₇ * (Ccf * r₁) → (∀ i x, A i x ∈ G.lie) →
      ∀ F : Forms, (∀ i x, F i x ∈ G.lie) → ∀ c,
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (AverageHolo.moveC U (aC S • A)) F c ∈ G.lie)
    (Jhat : Lie[hG] → Forms)
    (hJ : ∀ A : Lie[hG], n[U,A.val] ≤ R →
      AnalyticAt ℂ Jhat A ∧
      let V := AverageHolo.moveC U (aC S • A.val)
      ((∀ F : Forms, (∀ i x, F i x ∈ G.lieC) →
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) V F = 0 →
        pairForm1 (aC S) F (current (aC S) hG V) = 0) → Jhat A = current (aC S) hG V))
    (hJlip : ∀ w : Bp S → ℝ, landauWeightOfRate χ w → ∀ A B : Lie[hG],
      n[U,A.val] ≤ R → n[U,B.val] ≤ R →
      landauValueNorm w (-3) (Jhat A - Jhat B) ≤ Ccur * landauFieldNorm U w (A.val - B.val)) :
    let C := retainedBackgroundNormConstants N S.L αMax ρ BGreen Ccur Ccf C₇ δ
    RetainedBackgroundFieldAt d V₀ ε aV0 1 C_d' Ccf C.1 C.2 δ β := by
  intro C
  let φ := retainedBackgroundSolution d V₀
  let b (B : Rows) := retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)
  have hr₁p := hr.trans_le hr₀
  have hr₀p := hr₁p.trans_le hr₁
  have hLieReal (B : Rows) (hBn : ‖B‖ < r₀) (hBL : ∀ c, B c ∈ G.lie) :
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie := (hNearby B hBn hBL).2.1
  have hLieC := retained_background_constraint_lieC hG hGc V₀ hr₀p hChart hLieReal
  have hPhase := retained_background_fluctuation_identities hG hGc d V₀ hr₁p hr₁
    hProj₁ hCcf hBd hD₀ hD₁ hChart hLieReal hAn hCrit
  have hTriple' (B : Rows) (hBn : ‖B‖ < r₁) (hBL : ∀ c, B c ∈ G.lieC) :
      φ B = Ψ (b B) ∧ AnalyticAt ℂ Ψ (b B) ∧
      retainedTripleResponseNorm U (fun _ => 1) β (Ψ (b B)) ≤ C₇ * retainedLinearisingLayerNorm Ω (fun _ => 1) (b B) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Layer → Mat, (∀ c, ν c ∈ G.lieC) →
        retainedTripleResponseNorm U w β (fderiv ℂ Ψ (b B) ν) ≤ C₇ * retainedLinearisingLayerNorm Ω w ν := by
    have hb := retained_background_constraint_layer_norm V₀ hCcf hChart B (hBn.le.trans hr₁)
    obtain ⟨he,hA,hV,hD⟩ := hTriple (b B) (fun c => hLieC B (hBn.trans_le hr₁) hBL c.val)
      (hb.trans ((mul_le_mul_of_nonneg_left hBn.le hCcf).trans hη))
    exact ⟨he.symm,hA,hV,hD⟩
  have hBound (B : Rows) (hBn : ‖B‖ < r₁) (hBL : ∀ c, B c ∈ G.lieC) :
      n[U,φ B] ≤ C₇ * (Ccf * r₁) := by
    obtain ⟨hEq,_,hV,_⟩ := hTriple' B hBn hBL
    rw [hEq]
    exact ((retainedTripleResponseNorm_field_le U (fun _ => 1) (fun _ => zero_lt_one) β _).trans hV).trans
      (mul_le_mul_of_nonneg_left ((retained_background_constraint_layer_norm V₀ hCcf hChart B
        (hBn.le.trans hr₁)).trans (mul_le_mul_of_nonneg_left hBn.le hCcf)) hC₇)
  let P := retainedBackgroundRowProjection (S := S) hG
  let φext (B : Rows) := φ (P B)
  have hPN (B : Rows) (hB : ‖B‖ < r) : ‖P B‖ < r₁ := by
    have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    exact ((retained_background_row_projection_norm hG B).trans_lt
      (mul_lt_mul_of_pos_left hB hN)).trans_le hProj
  have hPmem := retained_background_row_projection_mem (S := S) hG
  have hPfix := retained_background_row_projection_fix (S := S) hG
  have hExt : ∀ B : Rows, ‖B‖ < r → AnalyticAt ℂ φext B :=
    retained_background_analytic_projected hG φ hProj (fun B hn hL => (hPhase B hn hL).1)
  have hExtNorm (B : Rows) (hn : ‖B‖ < r) : n[U,φext B] ≤ C₇ * (Ccf * r₁) := hBound (P B) (hPN B hn) (hPmem B)
  have hExtLie (B : Rows) (hn : ‖B‖ < r) : ∀ i x, φext B i x ∈ G.lieC :=
    (hPhase (P B) (hPN B hn) (hPmem B)).2.2.2
  have hExtSmall (B : Rows) (hn : ‖B‖ < r) :
      n[U,(retainedBackgroundLieCompress hG (φext B)).val] ≤ R := by
    rw [retainedBackgroundLieCompress_eq hG _ (hExtLie B hn)]
    exact (hExtNorm B hn).trans hCurrentSmall.le
  have hExtCritical (B : Rows) (hn : ‖B‖ < r) (hBL : ∀ c, B c ∈ G.lie) :
      (∀ i x, φext B i x ∈ G.lie) ∧ CriticalField S hG (AverageHolo.moveC U (aC S • φext B)) := by
    have hr' := hn.trans_le (hr₀.trans hr₁)
    have hb := retained_background_constraint_layer_norm V₀ hCcf hChart B hr'.le
    have hh := hCrit.1 (b B) (fun c => hLieReal B hr' hBL c.val)
      (hb.trans ((mul_le_mul_of_nonneg_left hr'.le hCcf).trans hD₁))
    dsimp only [φext]
    rw [hPfix B (fun c => G.lie_subset_lieC (hBL c))]
    exact ⟨hh.2.1, hh.2.2.2.2.1⟩
  have hAid := retained_background_current_identity hG hGc U φext Jhat hr hExt hExtSmall hJ hExtCritical
    (fun B hn hBL => hQ (φext B) (hExtNorm B hn) (hExtCritical B hn hBL).1)
  have hId (B : Rows) (hB : ‖B‖ < r) (hBL : ∀ c, B c ∈ G.lieC) :
      Jhat (retainedBackgroundLieCompress hG (φ B)) = current (aC S) hG (AverageHolo.moveC U (aC S • φ B)) := by
    have h := hAid B hB hBL
    change Jhat (retainedBackgroundLieCompress hG (φ (P B))) =
      current (aC S) hG (AverageHolo.moveC U (aC S • φ (P B))) at h
    rw [hPfix B hBL] at h
    exact h
  have hφ₀ : φ 0 = 0 := by
    have hZero : (fun c : Layer => retainedBackgroundConstraint V₀ 0 c.val) = 0 := by rw [hChart.1]; rfl
    change retainedCriticalSolution d (fun c => retainedBackgroundConstraint V₀ 0 c.val) = 0
    rw [hZero]
    exact (hCrit.2.2 hCurrent₀).2.2
  have hChart' : RetainedBackgroundConstraintAt V₀ r Ccf :=
    ⟨hChart.1, fun B hB => hChart.2.1 B (hB.trans (hr₀.trans hr₁)), hChart.2.2⟩
  have hBounds := retained_background_quantitative_fluctuation hG hGc hconn U hα hαMax hρ hr hR
    hδ hδθ hδχ hδg hCcur hCcf hC₇ hBGreen hαs hρs hU hGreen hRM hRM' V₀ hChart' φ hφ₀ Ψ
    (fun B hn hL => ⟨(hPhase B (hn.trans_le hr₀) hL).1,(hPhase B (hn.trans_le hr₀) hL).2.2⟩)
    (fun B hn hL => hLieC B (hn.trans_le (hr₀.trans hr₁)) hL)
    (fun B hn hL => hTriple' B (hn.trans_le hr₀) hL)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₀ hCcf) hC₇)
      (sq_nonneg _)).trans hSmall)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₀ hCcf) hC₇).trans_lt hCurrentSmall)
    Jhat (fun A hA => (hJ A hA).1) hId hJlip
  have hEqData := retained_background_layer_eq_of_real hGc U V₀ φext hr hExt
    (fun B hn => hAvg (φext B) (hExtNorm B hn))
    (fun B hn => (hGaugeChart (φext B) (hExtNorm B hn)).1) (fun B hn hBL => by
      have hP₀ := hPfix B (fun c => G.lie_subset_lieC (hBL c))
      obtain ⟨hEq,_,hNear⟩ := hNearby B (hn.trans_le (hr₀.trans hr₁)) hBL
      have h : φext B = retainedBackgroundSolution d V₀ B := by
        change φ (P B) = φ B
        rw [hP₀]
      dsimp only
      rw [h]
      exact background_layer_data_real hG d V₀ B hEq hNear)
  refine ⟨?_,hφ₀,?_⟩
  · refine ⟨hChart.1, ?_, hChart.2.2⟩
    intro B hB
    have hn : ‖B‖ ≤ ε := by simpa only [one_mul] using hB
    exact hChart.2.1 B (hn.trans (hεr.trans ((half_le_self hr.le).trans (hr₀.trans hr₁))))
  intro B hBL hB
  have hBn : ‖B‖ ≤ ε := by simpa only [one_mul] using hB
  have hBr : ‖B‖ < r := (hBn.trans hεr).trans_lt (half_lt_self hr)
  have hB₁ := hBr.trans_le hr₀
  obtain ⟨hφ,hSame,hLandau,hLie⟩ := hPhase B hB₁ hBL
  obtain ⟨hW,hAdm,hZero,hComplex⟩ := hGaugeChart (φ B) (hBound B hB₁ hBL)
  obtain ⟨hVal,hDeriv⟩ := hBounds B (hBn.trans hεr) hBL
  have hData := hEqData B hBr hBL
  change layerData S ((AverageHolo.moveC U (aC S • φ (P B))).gauge
    (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • φ (P B))))) =
      retainedBackgroundMovedData V₀ B at hData
  rw [hPfix B hBL] at hData
  refine ⟨hφ,hSame,hLandau,hVal,fun x => (hW x).comp_of_eq hφ rfl,?_,hComplex hLie,hAdm.1,hData,?_,hDeriv⟩
  · intro hB₀
    exact hZero (hB₀ ▸ hφ₀)
  · intro hBL'
    obtain ⟨hEq,_,hNear⟩ := hNearby B (hB₁.trans_le hr₁) hBL'
    obtain ⟨hGroup,hAdm,hAx,hMin,hCrit',hUn⟩ := retained_background_real_minimiser hG d V₀ B hU' hOrbitGauge
      (hBudget B hBn) hEq hNear (hOrbit B hBn hBL')
    exact ⟨hGroup,hAdm,hMovedReg B hBn hBL',hMin,hCrit',hUn⟩

end

end CoreLean.RetainedVariational
