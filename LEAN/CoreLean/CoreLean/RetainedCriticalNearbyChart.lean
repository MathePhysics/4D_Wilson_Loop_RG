module

public import CoreLean.RetainedCriticalNearbyLandau
public import CoreLean.RetainedAdmissibleReal

@[expose] public section

/-! The uniform nearby representative chart used in the critical
configuration proof, with the full-sequence admissibility condition. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge RetainedVariational RetainedAxialRepresentative BlockFormDirichlet
  MultiscaleAverages RetainedAdmissiblePair SFBounds Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))
local notation "𝑣[" S ", " A "]" => landauValueNorm (S := S) (fun _ => 1) (-1) A

/-- The small real representative, its nearby inverse, and uniqueness on
the full admissible gauge chart. -/
structure RetainedCriticalNearbyChartAt (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (t : ℝ) : Prop where
  representative : ∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) → 𝑣[S, A] < t →
    let V := AverageHolo.moveC U (aC S • A)
    let u := principalAdmissibleTransformation S .mean U V
    (∀ x, u x ∈ G.carrier) ∧ IsAdmissibleRepresentative S .mean U V u ∧
    ∀ v : Fine[S] → GLN, (∀ x, v x ∈ G.carrier) →
      RetainedGauge.Admissible S .mean U v → InAxialGauge S .mean U (V.gauge v) →
      constraintChartMove S U A = V.gauge v
  inverse : ∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) → 𝑣[S, A] < t →
    let W := constraintChartMove S U A
    let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A))
    let v (V : Cfg[S]) := axialRepresentative S .mean U V
    let X (V : Cfg[S]) := axialChartCoordinate S U V u
    let F := 𝓝[DataFibre S G (layerData S W)] W
    Tendsto X F (𝓝 A) ∧
    ∀ᶠ V in F, (∀ i x, X V i x ∈ G.lie) ∧
      V.gauge (v V) = (AverageHolo.moveC U (aC S • X V)).gauge u ∧
      IsAxialRepresentative G S .mean U V (v V) ∧ layerData S (V.gauge (v V)) = layerData S V

/-- The existing axial inverse chart and the full admissible
representative share a uniform smallness threshold. -/
theorem retained_critical_nearby_chart_of_local_plaquettes (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε →
      LatticeKappa.IsGField G U → ∀ W : Set Fine[S], AdmissibilityPlaquettesOn S U W α →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      RetainedCriticalNearbyChartAt S G U t := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cD, hcD, hDomains⟩ := admissibleFactors_and_domains_of_real_of_local_plaquettes G hGc h hh
  obtain ⟨cN, hcN, hNearby⟩ := retained_constraintChart_nearby_fields_of_block_charts G hGc h hh
  obtain ⟨c₄, _, cP, C₁, C₂, _, _, hcP, _, _, _, _, _, hPairs⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  let ε := min cD (min cN cP)
  let t := ε / (2 * (L : ℝ))
  have hε : 0 < ε := lt_min hcD (lt_min hcN hcP)
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < t := div_pos hε (by positivity)
  refine ⟨ε, t, hε, ht, ?_⟩
  intro S hSL hRM hn U α hα hαs hU W hLocal hBlock
  have hS' : hS S = h := by simp only [hS, hSL, h]
  have hRMr : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hεD : ε ≤ cD := min_le_left _ _
  have hεN : ε ≤ cN := (min_le_right _ _).trans (min_le_left _ _)
  have hεP : ε ≤ cP := (min_le_right _ _).trans (min_le_right _ _)
  have hLt : (S.L : ℝ) * t ≤ ε := by
    have h : (L : ℝ) * t = ε / 2 := by unfold t; field_simp
    rw [hSL, h]
    exact half_le_self hε.le
  have htε : t ≤ ε / 2 := by
    have h : 1 ≤ (L : ℝ) := Nat.one_le_cast.mpr (by omega)
    exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hSample (A : Forms[S]) (hA : 𝑣[S, A] < t) (i : Fin 4) (x : Fine[S]) :
      vectorBlockSpacing S x * ‖A i x‖ < t := by
    have he := (landauValue_sample_le (S := S) (fun _ => 1) (-1) A i x).trans_lt hA
    simpa only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] using he
  constructor
  · intro A hA hAt V u
    have hPa := (hPairs S hS' U 0 A α hα (hαs.trans hεP) hU hBlock
      (fun i x => ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hcP).le,
        (hSample A hAt i x).le.trans (htε.trans (div_le_div_of_nonneg_right hεP (by norm_num)))⟩)).1
    have hEq (x : Fine[S]) : u x = pairTransformation S U 0 A x := by
      simpa only [V, u, smul_zero, RelativeAverage.moveC_zero] using hPa.principal x
    have hu (x : Fine[S]) : u x ∈ G.carrier := by
      rw [hEq x]
      exact hPa.real (fun _ _ => G.zero_mem_lie) hA x
    have hAdm : IsAdmissibleRepresentative S .mean U V u := by
      simpa only [V, smul_zero, RelativeAverage.moveC_zero, ← funext hEq] using hPa.defined
    have hDomain := (hDomains S hS' hn hRMr U α t hα (hαs.trans hεD) hU W hLocal ht.le (hLt.trans hεD)
      A (hSample A hAt) hA).2
    refine ⟨hu, hAdm, ?_⟩
    intro v hv hvAdm hvAx
    have hvDom : AdmissibleTransformationDomain S .mean U V v :=
      fun p j hj y hy => hDomain v hv p j hj y hy
    have hUniq := admissibleTransformation_unique S .mean U V v ⟨hvAx, hvAdm, hvDom⟩
    have hCanon := admissibleTransformation_unique S .mean U V u hAdm
    change V.gauge u = V.gauge v
    rw [hUniq, hCanon]
  · intro A hA hAt W u v X F
    have hNear := (hNearby S hS' hRM U α hα (hαs.trans hεN) hU hBlock A
      (fun i x => (hSample A hAt i x).trans_le ((htε.trans (half_le_self hε.le)).trans hεN)) hA).2.2
    have hFilt : F ≤ 𝓝[{V : Cfg[S] | LatticeKappa.IsGField G V}] W :=
      nhdsWithin_mono _ (fun V hV => hV.1)
    have htend : Tendsto X F (𝓝 A) := by
      apply tendsto_def.2
      intro s hs
      exact ((hNear s hs).filter_mono hFilt).mono fun _ h => h.1
    refine ⟨htend, ?_⟩
    have ht₀ : (Set.univ : Set Forms[S]) ∈ 𝓝 A := univ_mem
    exact ((hNear _ ht₀).filter_mono hFilt).mono fun _ h =>
      ⟨h.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- The existing axial inverse chart and the full admissible
representative share a uniform smallness threshold. -/
theorem retained_critical_nearby_chart (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε →
      RegularField S hG U α → RetainedCriticalNearbyChartAt S G U t := by
  obtain ⟨ε,t,hε,ht,hChart⟩ := retained_critical_nearby_chart_of_local_plaquettes hG hGc L hL
  refine ⟨ε,t,hε,ht,?_⟩
  intro S hSL hRM hn U α hα hαs hU
  have hr : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  exact hChart S hSL hRM hn U α hα hαs hU.1 Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U α hU)
    (fun p hp => determiningBlock_chart_plaquettes S p hp hr U hα (fun j hj => (hU.2 j hj).1))


/-- The full-sequence correction of the nearby inverse representatives lands
in the real fixed-data slice, with the same action for every competitor. -/
theorem retained_critical_slice_lift_of_nearby_chart {S : SeqDom} {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 S)} {α₀ a₄ B_H C₆ t β c_ap C_ap : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (b : retainedLayerBonds S Ω[S] → Mat)
    (hCharts : RetainedCriticalChartsAt S G U t)
    (hNear : RetainedCriticalNearbyChartAt S G U t)
    (hH : ∀ ν : retainedLayerBonds S Ω[S] → Mat, (∀ c, ν c ∈ G.lie) → ∀ i x,
      retainedLinearisingHpi hG Ω[S] U (current (aC S) hG U) ν i x ∈ G.lie)
    (hKH : retainedFunctionalGauge hG Ω[S] U ∘ₗ retainedLinearisingHpi hG Ω[S] U (current (aC S) hG U) = 0)
    (hCorrection : RetainedLandauCorrectionWithResidualAt S hG Ω[S] U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U))
    (hβ : 0 ≤ β) (hβc : β ≤ c_ap) (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14) :
    let r := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let B := retainedCriticalSliceCentre d b
    let A := retainedCriticalSolutionOne d b
    𝑣[S, B] ≤ r →
    landauFieldNorm U (fun _ => 1) (B - retainedCriticalLiftOne hG U b) < a₄ →
    landauFieldNorm U (fun _ => 1) A < β →
    𝑣[S, A] < min t (r / 4) →
    (∀ i x, A i x ∈ G.lie) →
    retainedFunctionalGauge hG Ω[S] U A = 0 →
    retainedLinearisingConstraint Ω[S] U A = b →
    ContinuousAt (retainedConstraintRemainder Ω[S] U) A →
    RetainedCriticalSliceLiftAt d b := by
  intro r B A hBr hInside hAn hAs hReal hLandau hConstraint hC
  have hAt : 𝑣[S, A] < t := hAs.trans_le (min_le_left _ _)
  obtain ⟨hu, hAdm, hRecover⟩ := hNear.representative A hReal hAt
  obtain ⟨hX, hFields⟩ := hNear.inverse A hReal hAt
  obtain ⟨Y, hY, hYprops⟩ := retained_critical_nearby_landau_fields hG U A hβ hβc hβs
    hAn hAt hLandau hCorrection hu hAdm.2.1 hX hFields (fun B hRealB hBt => (hNear.representative B hRealB hBt).2.2)
  exact retained_critical_slice_lift_of_corrected_fields d b hCharts hH hKH hBr hInside
    hAs hConstraint hC Y hY hYprops

end

end CoreLean.WalkLocal
