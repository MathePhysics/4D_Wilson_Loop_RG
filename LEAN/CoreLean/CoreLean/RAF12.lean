import CoreLean.RetainedNearbyCriticalCommonGrid
import CoreLean.RetainedNearbyCriticalDataChart
import CoreLean.RetainedPlaquetteFields
import CoreLean.RetainedCriticalConfigurations
import CoreLean.RAF11
import CoreLean.RetainedNearbyCriticalUniform

/-! # `prop:action-fluctuation`, RAF12: `lem:nearby-critical` with the functional at its chart

`RetainedNearbyCriticalPairFAt`, `RetainedNearbyCriticalAtScaleF`, `RetainedNearbyCommonChartsAtLeastF`: the predicates
of RetainedNearbyCriticalUniformStatement with the functional `RetainedFunctionalAtBackground`, the properties of
`𝖵_π`, the invertibility of the propagators and the Landau current clauses at the chart `d`. `retained_background_common_starting_chart_F`, `retained_nearby_common_charts_at_least_F`: the
proofs of RetainedNearbyCriticalUniform with the chart of `retained_critical_configurations_with_functional` (RAF11).
`nearbyAtScale_of_F`: the `F` form implies the plain one.
* `RetainedNearbyCriticalPairFAt`, `RetainedNearbyCriticalAtScaleF`, `RetainedNearbyCommonChartsAtLeastF`,
  `retained_background_common_starting_chart_F`, `retained_nearby_common_charts_at_least_F`, `nearbyAtScale_of_F`. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal MultiscaleAverages PairConcrete
  BlockFormDirichlet CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

private theorem nearby_parameters_cast {L L' : ℕ} (e : L = L')
    (P : RetainedPropagatorCorollaryParameters L) :
    (e ▸ P).size.m₁ = P.size.m₁ ∧ (e ▸ P).size.R_sf = P.size.R_sf := by
  cases e
  exact ⟨rfl, rfl⟩

/-- `RetainedNearbyCriticalPairAt` with the functional and `𝖵_π` at the chart. -/
def RetainedNearbyCriticalPairFAt (hG : G.LieInput) (S : SeqDom) (U : Cfg[S])
    (α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ) : Prop :=
  ∃ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆,
      RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧
      RetainedCriticalSliceMinimumAt d ∧ RetainedCriticalComparisonAt d a₅ ∧
      RetainedFunctionalAtBackground hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U)
        (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D ∧
      RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
        (fun A : lieForms (n := SequenceAverages.N0 S) hG =>
          retainedPotentialPi hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) d.D A.val) ∧
      RetainedPropagatorInvertible hG (Set.univ : Set (Tor (ellT S.L S.mT))) U ∧
      RetainedLandauCurrentClauses hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) ∧
      IsUnit (ckern (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
        (dirichletG1Operator hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U))) ∧
      IsUnit (kerLin (ι := retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT)))) (V := lieCE hG)
        (retainedLayerGreenKernel hG U (dirichletG1 hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U))
          (ΩD := (Set.univ : Set (Tor (ellT S.L S.mT)))))) ∧
      (∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
        ∀ c, Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c ∈ G.lie) ∧
      RetainedCriticalSolutionsAnalytic d ∧
      (∃ B₁ δ₁ : ℝ, RetainedFluctuationClaims hG (Set.univ : Set (Tor (ellT S.L S.mT))) U 0 (current (aC S) hG U) B₁ δ₁) ∧
      (∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A = A →
        ∀ c : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))),
          Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c.val ∈ G.lieC) ∧
      RetainedFixedOneAnalytic d ∧
      ∀ V : LBond S → Matˣ, (∀ c, V c ∈ G.carrier) →
      RetainedNearbyConstraintDefined S V (layerData S U) →
      let b := principalConstraintField S V (layerData S U)
      let s := Cpf * α + nearbyCriticalLayerNorm S b
      nearbyCriticalLayerNorm S b ≤ a₅ →
      (S.L : ℝ) * B₅ * s < c₄ →
      (1 + 10 * B₅) * s ≤ cb →
      512 * (B₅ + Real.sqrt N * Cpf) * s ≤ 1 →
      b = constraintField S .mean V (layerData S U) ∧
      (∀ c, b c ∈ G.lie) ∧
      RetainedNearbyCriticalConclusion hG S U V s B₅ CJ
        (fun b => retainedCriticalSolution d (fun c => b c.val))
        (fun b => retainedCriticalSolutionOne d (fun c => b c.val))

/-- The nearby critical chart at fixed constants on the common block scale. -/
def RetainedNearbyCriticalAtScaleF (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    max ρs (4 * (S.L : ℝ)) ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) →
    10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → RegularField S hG U α →
    (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * α ≤ cBox →
    (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * α ≤ a₅ →
    (S.L : ℝ)^2 * α ≤ c₄ →
    S.toDomSeq.RegWide G S.mM U (Cpf * α) Set.univ true ∧
    RetainedNearbyCriticalPairFAt hG S U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ

/-- The common charts with a supplied lower bound on the block exponent. -/
def RetainedNearbyCommonChartsAtLeastF (hG : G.LieInput) (L mMin : ℕ) : Prop :=
  ∃ (m₁ R₁ : ℕ) (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ c₅ B₂ : ℝ),
    mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ 0 < ρs ∧ 0 < cBox ∧ 1 ≤ Cpf ∧
    0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
    0 < c₅ ∧ 0 ≤ B₂ ∧ RetainedBoxGaugeTheorem hG L m₁ R₁ ∧
    RetainedNearbyLandauAtScale hG L m₁ R₁ ρs cBox Cpf c₅ B₂ ∧
    RetainedNearbyCriticalAtScaleF hG L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ


/-- The common grid and the analytic critical chart at the same physical reference. -/
theorem retained_background_common_starting_chart_F (T : SeqDom) (hG : G.LieInput) (mMin : ℕ)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ (m₁ R₁ : ℕ) (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₅ B₂ rGreen BGreen : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * T.L ≤ R₁ ∧ 0 < ρs ∧ 0 < cBox ∧ 1 ≤ Cpf ∧
      0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
      0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < rGreen ∧ 0 ≤ BGreen ∧ RetainedBoxGaugeTheorem hG T.L m₁ R₁ ∧
      RetainedNearbyLandauAtScale hG T.L m₁ R₁ ρs cBox Cpf c₅ B₂ ∧
    ∀ (S : SeqDom), S.L = T.L → S.mM = m₁ →
      ρs ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → RegularField S hG U α →
      (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * α ≤ cBox →
      (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * α ≤ a₅ →
      ∃ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆,
        RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧
        RetainedCriticalSliceMinimumAt d ∧ RetainedCriticalComparisonAt d a₅ ∧
        d.B = B_H ∧ RetainedCriticalSolutionsAnalytic d ∧
        RetainedGlobalGreenClaims hG (Set.univ : Set (Tor (ellT S.L S.mT))) U rGreen BGreen ∧
        S.toDomSeq.RegWide G S.mM U (Cpf * α) Set.univ true ∧
        RetainedFunctionalAtBackground hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U)
          (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D ∧
        RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
          (fun A : lieForms (n := SequenceAverages.N0 S) hG =>
            retainedPotentialPi hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) d.D A.val) ∧
        RetainedPropagatorInvertible hG (Set.univ : Set (Tor (ellT S.L S.mT))) U ∧
        RetainedLandauCurrentClauses hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) ∧
        IsUnit (ckern (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
          (dirichletG1Operator hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U))) ∧
        IsUnit (kerLin (ι := retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT)))) (V := lieCE hG)
          (retainedLayerGreenKernel hG U (dirichletG1 hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U))
            (ΩD := (Set.univ : Set (Tor (ellT S.L S.mT)))))) ∧
        (∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
          ∀ c, Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c ∈ G.lie) ∧
        RetainedCriticalSolutionsAnalytic d ∧
        (∃ B₁ δ₁ : ℝ, RetainedFluctuationClaims hG (Set.univ : Set (Tor (ellT S.L S.mT))) U 0 (current (aC S) hG U) B₁ δ₁) ∧
        (∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A = A →
          ∀ c : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))),
            Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c.val ∈ G.lieC) ∧
        RetainedFixedOneAnalytic d := by
  let L := T.L
  have hL : 3 ≤ L := T.three_le_L
  have hLpos : 0 < L := T.Lpos
  have hLreal : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨M_C, R_C, ρC, _, hR_C, a₄, B_H, C₆, a₅, B₅, θ, C₅, rGreen, BGreen, ha₄, hBH, hC₆, ha₅, hB₅, _, _, hrGreen, hBGreen, hCritical⟩ :=
    retained_critical_configurations_with_functional T hG hGc hconn
  obtain ⟨M_L, R_L, ρL, _, c₅, B₂, hc₅, hB₂, hLandau⟩ :=
    retained_landau_gauge T G hG hGc hconn
  let R₁ := max R_C R_L
  have hR₁ : 21 * T.L ≤ R₁ := hR_C.trans (le_max_left _ _)
  obtain ⟨P, _⟩ := retained_propagator_corollary_at_reference T G hGc hG hconn (c₄ := 1) zero_lt_one
  obtain ⟨mBox, hBox⟩ := retained_landau_box_at_least T G hG hGc hconn
  obtain ⟨mCrit, hmCrit⟩ := pow_unbounded_of_one_lt ((max M_C M_L : ℕ) : ℝ) hLreal
  let m := max (max 2 mMin) (max mBox mCrit)
  obtain ⟨Q, hmQ, hRQ⟩ := retained_nearby_common_parameters hLreal P m R₁ hR₁
  let m₁ := Q.size.m₁
  have hm₁ : 2 ≤ m₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hmQ
  have hmMin : mMin ≤ m₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hmQ
  have hmBox : mBox ≤ m₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hmQ
  have hmCrit₁ : mCrit ≤ m₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hmQ
  have hM₁ : max M_C M_L ≤ L ^ m₁ := by
    have h : ((max M_C M_L : ℕ) : ℝ) ≤ (L : ℝ) ^ m₁ :=
      hmCrit.le.trans (pow_le_pow_right₀ hLreal.le hmCrit₁)
    exact_mod_cast h
  have hMargin : 2 ≤ R₁ * L ^ m₁ := by
    have h : 2 ≤ R₁ := by omega
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos hLpos _))
  obtain ⟨cBox, BBox, hcBox, hBBox, hGauge'⟩ := hBox m₁ R₁ hmBox hR₁ hL T.L_odd hMargin
  have hGauge : RetainedBaseBoxGaugeAt hG L m₁ R₁ cBox BBox := hGauge'
  let Cpf := retainedPlaquetteCoefficient L R₁ BBox
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  let ρ := 6 * (L : ℝ) * R₁ * (L : ℝ)^m₁
  let ρs := max ρ (max ρC ρL)
  have hρ : 0 < ρ := by
    have hLp : (0 : ℝ) < L := by exact_mod_cast hLpos
    have hRp : (0 : ℝ) < R₁ := by exact_mod_cast (show 0 < R₁ by omega)
    dsimp only [ρ]
    positivity
  have hWideAt (S : SeqDom) (hSL : S.L = T.L) (hM : S.mM = m₁)
      (hSep : ρs ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ)) (U : Cfg[S]) (α : ℝ) (hα : 0 ≤ α)
      (hReg : RegularField S hG U α)
      (hUBox : (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * α ≤ cBox) :
      R₁ ≤ S.R ∧ S.toDomSeq.RegWide G S.mM U (Cpf * α) Set.univ true ∧
      ∀ n, (S.truncate n).toDomSeq.RegWide G S.mM U (Cpf * α) Set.univ true := by
    let Qs : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ Q
    obtain ⟨hMs, hRs'⟩ := nearby_parameters_cast hSL.symm Q
    have hRs : Qs.size.R_sf = R₁ := hRs'.trans hRQ
    have hMs' : S.mM = Qs.size.m₁ := hM.trans hMs.symm
    have hGaugeS : RetainedBaseBoxGaugeAt hG S.L Qs.size.m₁ Qs.size.R_sf cBox BBox := by
      rw [hMs, hRs, hSL]
      exact hGauge
    have hSepBox : 6 * (S.L : ℝ) * Qs.size.R_sf * (S.L : ℝ)^S.mM ≤
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      rw [hM, hRs]
      simpa only [hSL] using (le_max_left ρ (max ρC ρL)).trans hSep
    have hBoxCut :
        (20 * (S.L : ℝ) + 3 * Qs.size.R_sf) * (S.L : ℝ)^S.mM * (S.L : ℝ)^3 * α ≤ cBox := by
      simpa only [hM, hRs] using hUBox
    obtain ⟨hRtor, hWide⟩ := retained_plaquette_fields_torus_truncations hG hGc hconn S Qs
      1 1 1 1 1 1 cBox BBox zero_lt_one hBBox hGaugeS hMs' hSepBox U hα hReg hBoxCut
    have hBase := retained_base_pair_setting_of_box_bounds (S := S) hG hGc hconn
      Qs 1 1 1 1 1 1 zero_lt_one hBBox hGaugeS
    have hFull := (retained_plaquette_fields_torus_of_base hG S Qs 1 1 1 1 1 1 cBox BBox
      hMs' hBase hSepBox U hα hReg hBoxCut).2
    exact ⟨by rwa [hRs] at hRtor, by simpa only [hRs, hSL] using hFull,
      fun n => by simpa only [hRs, hSL] using hWide n⟩
  have hLandau' : RetainedNearbyLandauAtScale hG L m₁ R₁ ρs cBox Cpf c₅ B₂ := by
    intro S hSL hM hSep hWalk U W α δ hα hδ hReg hRegW hBoxCut hAx hData hSmall
    obtain ⟨hRtor, _, hWide⟩ := hWideAt S hSL hM hSep U α hα.le hReg hBoxCut
    have hML : M_L ≤ S.L ^ S.mM := by
      rw [hSL, hM]
      exact (le_max_right M_C M_L).trans hM₁
    have hSepL : ρL ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      rw [hM]
      exact ((le_max_right ρC ρL).trans (le_max_right ρ (max ρC ρL))).trans hSep
    have hαa : α ≤ Cpf * α := le_mul_of_one_le_left hα.le hCpf
    have hRegWide n : (S.truncate n).toDomSeq.RegWide G S.mM U (Cpf * α) Set.univ := by
      intro j hj x m hx hT
      obtain ⟨z, A, hz, hA, hD, _⟩ := hWide n j hj x m hx hT
      exact ⟨z, A, hz, hA, hD, fun h => by cases h⟩
    have hArg : ((S.L : ℝ)^S.mM + 1) * (Cpf * α) + δ ≤ c₅ := by
      simpa only [hM, Nat.cast_pow, ← mul_assoc] using hSmall
    exact hLandau S hSL hML ((le_max_right R_C R_L).trans hRtor) hSepL hWalk
      Set.univ (Or.inl rfl) (fun _ _ => Or.inl rfl)
      U W (Cpf * α) δ (hα.trans_le hαa) hδ
      (retained_regularField_mono hG S U hαa hReg) (retained_regularField_mono hG S W hαa hRegW)
      (fun n _ => hRegWide n) hAx hData hArg
  refine ⟨m₁, R₁, ρs, cBox, Cpf, a₄, B_H, C₆, a₅, B₅, c₅, B₂, rGreen, BGreen, hmMin, hm₁, hR₁,
    hρ.trans_le (le_max_left _ _), hcBox, hCpf, ha₄, hBH, hC₆, ha₅, hB₅, hc₅, hB₂, hrGreen, hBGreen,
    hBox m₁ R₁ hmBox hR₁, hLandau', ?_⟩
  intro S hSL hM hSep hWalk U α hα hReg hBoxCut hSmall
  obtain ⟨hRtor, hWide', _⟩ := hWideAt S hSL hM hSep U α hα hReg hBoxCut
  have hαa : α ≤ Cpf * α := le_mul_of_one_le_left hα hCpf
  have hReg' := retained_regularField_mono hG S U hαa hReg
  have hMC : M_C ≤ S.L ^ S.mM := by
    rw [hSL, hM]
    exact (le_max_left M_C M_L).trans hM₁
  have hSepC : ρC ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hM]
    exact ((le_max_left ρC ρL).trans (le_max_right ρ (max ρC ρL))).trans hSep
  have hArg : (((S.L ^ S.mM : ℕ) : ℝ) + 1) * (Cpf * α) ≤ a₅ := by
    simpa only [hM, ← mul_assoc] using hSmall
  obtain ⟨d, hSol, _, _, _, hMin, hComparison, hDB, hAnalytic, hGreen, hFunc, hPotπ, hInvU, hCurU, hF₁U, hL₁U, hQRU, hFlU, hQcU, hFAU⟩ :=
    hCritical S hSL hMC ((le_max_left R_C R_L).trans hRtor) hSepC hWalk U
      (Cpf * α) (hα.trans hαa) hReg' hWide' hArg
  exact ⟨d, hSol, hMin, hComparison, hDB, hAnalytic, hGreen, hWide', hFunc, hPotπ, hInvU, hCurU, hF₁U, hL₁U, hQRU, hAnalytic, hFlU, hQcU, hFAU⟩

/-- The critical configuration for nearby real data, at the same physical
solution maps and common box scale as the critical-configuration theorem. -/
theorem retained_nearby_common_charts_at_least_F (T : SeqDom) (hG : G.LieInput) (mMin : ℕ)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    RetainedNearbyCommonChartsAtLeastF hG T.L mMin := by
  obtain ⟨m₁, R₁, ρs, cBox, Cpf, a₄, B_H, C₆, aCrit, B₅, c₅, B₂, _, _, hmMin, hm₁, hR₁, hρs, hcBox, hCpf,
    ha₄, hBH, hC₆, haCrit, hB₅, hc₅, hB₂, _, _, hBox, hLandau, hStart⟩ :=
    retained_background_common_starting_chart_F T hG mMin hGc hconn
  obtain ⟨cMove, cb, CJ, hcMove, hcb, hCJ, hAssemble⟩ :=
    retained_nearby_critical_of_critical_solution_data G hGc hG hconn T.L T.three_le_L
  have hh : 1 ≤ hS T := by unfold hS; have := T.three_le_L; omega
  obtain ⟨cRef, rData, hcRef, hrData, hData⟩ :=
    retained_nearby_critical_data_chart hG hGc (hS T) hh
  let a₅ := min aCrit rData
  let c₄ := min cMove cRef
  refine ⟨m₁, R₁, ρs, cBox, Cpf, a₄, B_H, C₆, a₅, B₅, c₄, cb, CJ, c₅, B₂, hmMin, hm₁, hR₁, hρs,
    hcBox, hCpf, ha₄, hBH, hC₆, lt_min haCrit hrData, hB₅, lt_min hcMove hcRef, hcb, hCJ,
    hc₅, hB₂, hBox, hLandau, ?_⟩
  intro S hSL hM hSep hWalk U α hα hReg hBox hαSmall hα₄
  have hαCrit := hαSmall.trans (min_le_left aCrit rData)
  obtain ⟨d, hCrit, hMin, hComparison, _, hAnalyticU, _, hRW, hFunc, hPotπ, hInvU, hCurU, hF₁U, hL₁U, hQRU, -, hFlU, hQcU, hFAU⟩ := hStart S hSL hM ((le_max_left _ _).trans hSep) hWalk U α hα hReg hBox hαCrit
  have hRadius : a₅ ≤ aCrit := min_le_left _ _
  have hCrit' : RetainedCriticalConfigurationsConclusion d a₅ B₅ := by
    obtain ⟨hForward, hConverse, hZero⟩ := hCrit
    exact ⟨fun B hLie hSmall => hForward B hLie (hSmall.trans hRadius),
      fun A hLie hLandau hSmall => hConverse A hLie hLandau (hSmall.trans hRadius), hZero⟩
  have hMove := hAssemble S hSL m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ hCpf hB₅ U α d hCrit'
  have hCompare' : RetainedCriticalComparisonAt d a₅ :=
    ⟨fun A hA hLandau hSize => hComparison.preimage A hA hLandau (hSize.trans hRadius), hComparison.zero_axial⟩
  refine ⟨hRW, d, hCrit', hMin, hCompare', hFunc, hPotπ, hInvU, hCurU, hF₁U, hL₁U, hQRU, hAnalyticU, hFlU, hQcU, hFAU, ?_⟩
  intro V hV hDefined b s hb hSm hCB hBudget
  have hR4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have h : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) := (le_max_right _ _).trans hSep
    rw [← hM] at h
    exact_mod_cast h
  have hR2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hhs : hS S = hS T := by simp only [hS, hSL]
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hαRef : α ≤ cRef :=
    (le_mul_of_one_le_left hα (one_le_pow₀ hL)).trans (hα₄.trans (min_le_right _ _))
  obtain ⟨hbEq, hExp, hbReal⟩ :=
    hData S hhs (nearby_level_size S (hM.symm ▸ hm₁) hWalk) hR2 U α hα hαRef hReg V hV hDefined
      (hb.trans (min_le_right aCrit rData))
  have hbReal' : ∀ c, b c ∈ G.lie := by
    intro c
    dsimp only [b]
    rw [hbEq]
    exact hbReal c
  refine ⟨hbEq, hbReal', ?_⟩
  have hs : s = Cpf * α + nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U)) := by
    dsimp only [s, b]
    rw [hbEq]
  have hbCrit : nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U)) ≤ a₅ := by rwa [← hbEq]
  have hBox' : (20 * (S.L : ℝ) + 3 * R₁) * ((S.L ^ m₁ : ℕ) : ℝ) * (S.L : ℝ)^3 * α ≤ cBox := by
    simpa only [Nat.cast_pow] using hBox
  rw [hs]
  apply hMove V hM hSep hα hReg hBox' hαSmall (hα₄.trans (min_le_left _ _)) hV hExp hbReal hbCrit
  · rw [← hs]
    exact hSm.trans_le (min_le_left _ _)
  · simpa only [← hs] using hCB
  · simpa only [← hs] using hBudget

/-- The `F` form of the nearby clause implies the plain one. -/
theorem nearbyAtScale_of_F {hG : G.LieInput} {L m₁ R₁ : ℕ} {ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (h : RetainedNearbyCriticalAtScaleF hG L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ) :
    RetainedNearbyCriticalAtScale hG L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ := by
  intro S hSL hSm hρ hT U α hα hU h1 h2 h3
  obtain ⟨-, d, hc, hs, hcmp, -, -, -, -, -, -, -, -, -, -, -, hV⟩ := h S hSL hSm hρ hT U α hα hU h1 h2 h3
  exact ⟨d, hc, hs, hcmp, hV⟩

end

end CoreLean.RetainedVariational
