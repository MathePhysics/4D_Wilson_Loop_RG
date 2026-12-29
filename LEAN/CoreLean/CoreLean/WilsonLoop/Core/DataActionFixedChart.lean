module

public import CoreLean.RetainedConstraintRemainder
public import CoreLean.WilsonLoop.Core.DataActionExpansion
public import CoreLean.WilsonLoop.Core.FirstFixedPoint

/-!
# The slice of a data line from a chart with the fixed-point equations

`dataActionSlice_of_fixedChart` gives the input `DataActionSlice` of the expansion of the least
action (Core `lem:data-action`(iii)) for a supported chart `(D, F)` whose construction kept
its estimates and its critical reconstruction but not its fixed-point equations.

A second chart `(D', F')` at the same field, for which the equations are known, is enough. A
small real critical configuration in the Landau slice is determined by its constraint, by the
uniqueness in `thm:critical`(ii). So on the real data near the base the two charts have the same
configurations, and the path of `(D', F')` serves for `(D, F)`.

## References

Core, `lem:data-action`(iii), `thm:critical`, `lem:functional`, `prop:potential`,
`thm:support`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse SFBounds Filter WalkLocal
  RetainedUnit WilsonLoop PotentialOrders
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))
local notation "J₀" => current (aC S) hG U

/-- The functional of `lem:functional` and the two potentials of `prop:potential` at the
linearising map of a supported fixed chart, on its whole ball. -/
theorem RetainedSupportedBackgroundFixedChart.functional_and_potentials
    {B θ c κ κ' a₄ : ℝ} {D : Forms → retainedLayerBonds S Ω → Mat} {F₀ : Lie → Forms}
    (h : RetainedSupportedBackgroundFixedChart hG Ω U B θ c κ κ' a₄ D F₀)
    (hκ : 0 ≤ κ) (hr : 0 < retainedLinearisingRadius S.L c κ κ' B)
    (hInv : RetainedPropagatorInvertible hG Ω U) (hJ : RetainedLandauCurrentClauses hG Ω U J₀)
    (hU : ∀ i x, U i x ∈ G.complexified)
    {δ c₄ c₄' C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hC₃ : 0 ≤ C₃)
    (hR : RetainedConstraintRemainderAt Ω U δ c₄ c₄' C₂ C₃ C_Q C_K) :
    RetainedFunctionalAtBackground hG Ω U J₀ (retainedLinearisingRadius S.L c κ κ' B) D ∧
    RetainedPotentialProperties hG (retainedLinearisingRadius S.L c κ κ' B)
      (fun A : Lie ↦ retainedPotential hG Ω U J₀ D A.val) ∧
    RetainedPotentialProperties hG (retainedLinearisingRadius S.L c κ κ' B)
      (fun A : Lie ↦ retainedPotentialPi hG Ω U J₀ D A.val) := by
  let a := retainedLinearisingRadius S.L c κ κ' B
  have hV := retained_critical_supported_moved_zero Ω U
  have hF := retained_functional hG Ω U 0 J₀ a θ _ D h.physical (by rwa [hV]) (by rwa [hV])
  unfold RetainedFunctionalAt at hF
  rw [hV] at hF
  have hH (ν) : ∀ i x, retainedLinearisingHpi hG Ω U J₀ ν i x ∈ G.lieC :=
    retainedLinearisingHpi_mem hG Ω U J₀ ν
  have hAn : AnalyticOnNhd ℂ (fun A : Lie ↦ D A.val)
      {A | landauValueNorm (fun _ ↦ 1) (-1) A.val < a} := by
    intro A hA
    have hA' : landauValueNorm (fun _ ↦ 1) (-1) A.val < a := hA
    exact (h.linearising.analytic A.val hA'.le).comp
      ((lieForms hG).subtype.toContinuousLinearMap.analyticAt A)
  have hP := retained_potentials_of_fixedPoint hG Ω U J₀ hU _ hH D hr
    (mul_nonneg zero_le_two hκ) hδ hc₄ hC₃ hR hAn
    fun A hA ↦ ⟨h.linearising.value_bound A.val hA.le, (h.linearising.solves A.val hA.le).2⟩
  exact ⟨hF, hP (hessLin (aC S) hG (aC_ne S) U), hP (hessLin (aC S) hG (aC_ne S) U -
    dirichletDeltaPi S hG (retainedFunctionalData Ω U J₀))⟩

/-- The uniqueness in Core `thm:critical`(ii), at a critical field of the whole torus. -/
theorem RetainedPlaquetteCriticalSupportedConclusion.eq_fixedSolution
    {D : Forms → retainedLayerBonds S Ω → Mat} {F₀ F₁ : Lie → Forms} {α a₅ B₅ : ℝ}
    (h : RetainedPlaquetteCriticalSupportedConclusion hG Ω U D F₀ F₁ α a₅ B₅)
    (hcollar : SupportCollar S (S.ef ⁻¹' Ω)) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) {A : Forms}
    (hA : piF1 hG (S.ef ⁻¹' Ω) A = A) (hl : ∀ i x, A i x ∈ G.lie)
    (hg : retainedFunctionalGauge hG Ω U A = 0) (hn : landauFieldNorm U (fun _ ↦ 1) A ≤ a₅)
    (hc : CriticalField S hG (AverageHolo.moveC U (aC S • A))) :
    A = retainedDivergenceFixedSolution hG Ω U J₀ D F₀
      (dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω) (retainedLinearisingConstraint Ω U A) := by
  refine h.2.1 A hA hl ?_ hn ((retained_support_critical_iff S hG _ hcollar hsep _).1 hc)
  change RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω)
    (piF0 hG (S.ef ⁻¹' Ω) (Ds1L (aC S) U (piF1 hG (S.ef ⁻¹' Ω) A))) = 0
  rw [retainedFluctuation_RsD_piF0, hA]
  exact hg

/-- **The slice from a fixed chart at the same background** (Core `thm:critical`(i), (ii)).
The supported chart `(D, F)` need not itself carry the fixed-point equations: by the
uniqueness in `thm:critical`(ii) its real configurations are those of any chart `(D', F')`
at the same background for which the equations are known. -/
theorem dataActionSlice_of_fixedChart (hΩ : S.IsWide Ω) (hcollar : SupportCollar S (S.ef ⁻¹' Ω))
    (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) (hAlg : RetainedCriticalSupportedOperatorAlgebra hG Ω U)
    (hU : ∀ i x, U i x ∈ G.complexified)
    {δ₀ c₁ c₁' C₂ C₃ C_Q C_K : ℝ} (hδ₀ : 0 ≤ δ₀) (hc₁ : 0 < c₁) (hC₃ : 0 ≤ C₃)
    (hR : RetainedConstraintRemainderAt Ω U δ₀ c₁ c₁' C₂ C₃ C_Q C_K)
    -- the chart with the fixed-point equations
    {B' θ' c κ κ' a₄ α' a₅ B₅ : ℝ} {D' : Forms → retainedLayerBonds S Ω → Mat}
    {F₀' F₁' : Lie → Forms} (hκ : 0 ≤ κ) (hrad : 0 < retainedLinearisingRadius S.L c κ κ' B')
    (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (hfix : RetainedSupportedBackgroundFixedChart hG Ω U B' θ' c κ κ' a₄ D' F₀')
    (hconcl : RetainedPlaquetteCriticalSupportedConclusion hG Ω U D' F₀' F₁' α' a₅ B₅)
    (hcrit : CriticalField S hG U)
    -- the supported chart
    {W : Set (Site (SequenceAverages.N0 S))} {V : LBond S → Matˣ}
    {D : Forms → retainedLayerBonds S Ω → Mat} {F : Lie → Forms} {r t₀ δ₁ β B₆ B₆' Ccf : ℝ}
    (hr : 0 < r) (hchart : RetainedSupportMovedInnerCharts hG W Ω U V D F r t₀ δ₁ β B₆ B₆')
    (hrows : ∀ X : Rows, ‖X‖ < r → (∀ c, X c ∈ G.lie) →
      retainedLinearisingConstraint Ω U (retainedSupportedComparisonSolution hG Ω U V D F X) =
        retainedLayerRestrictL Ω (retainedBackgroundConstraint V X))
    (hdata : RetainedBackgroundConstraintAt V r Ccf)
    (hseries : ∀ X : Rows, ‖X‖ ≤ r → retainedBackgroundConstraint V X =
      RetainedGauge.constraintField S .mean (retainedBackgroundMovedData V X) V)
    {δ : Rows} (hδ : ∀ c, δ c ∈ G.lie) :
    DataActionSlice hG Ω U (retainedSupportedComparisonSolution hG Ω U V D F) δ fun t ↦
      RetainedGauge.constraintField S .mean (retainedBackgroundMovedData V (t • δ)) V := by
  set φ := retainedSupportedComparisonSolution hG Ω U V D F with hφ
  let b (t : ℝ) := retainedBackgroundConstraint V (t • δ)
  have hcritΩ := (retained_support_critical_iff S hG _ hcollar hsep U).1 hcrit
  obtain ⟨hC, hJ, -⟩ := hconcl.2.2 hcritΩ
  obtain ⟨hf, hV, hVπ⟩ := hfix.functional_and_potentials hκ hrad hAlg.units hAlg.currentClauses hU
    hδ₀ hc₁ hC₃ hR
  -- the line of data
  have hline : Tendsto (fun t : ℝ ↦ t • δ) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ t • δ := by fun_prop
    simpa using this.tendsto 0
  have hlineO : (fun t : ℝ ↦ t • δ) =O[𝓝 0] fun t : ℝ ↦ t :=
    .of_bound ‖δ‖ (.of_forall fun t ↦ by rw [norm_smul, mul_comm])
  have hball : ∀ᶠ t : ℝ in 𝓝 0, ‖t • δ‖ < r := by
    have := hline.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  have hlie (t : ℝ) (c) : (t • δ) c ∈ G.lie := G.smul_mem_lie (hδ c) t
  have hbO : b =O[𝓝 0] fun t : ℝ ↦ t := by
    have hd : DifferentiableAt ℂ (retainedBackgroundConstraint V) 0 :=
      ((hdata.2.1 0 (by simpa using hr.le)).2.1).differentiableAt
    have := hd.isBigO_sub
    simp only [hdata.1, sub_zero] at this
    exact (this.comp_tendsto hline).trans hlineO
  -- the configurations of the two charts agree on it
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, landauFieldNorm U (fun _ ↦ 1) (φ (t • δ)) ≤ a₅ := by
    have h₀ : Tendsto (fun t : ℝ ↦ B₆ * ‖t • δ‖) (𝓝 0) (𝓝 0) := by
      simpa using hline.norm.const_mul B₆
    filter_upwards [hball, h₀.eventually (gt_mem_nhds ha₅)] with t ht ht'
    have hest := (hchart.inner.2 (t • δ) (fun c ↦ G.lie_subset_lieC (hlie t c)) ht.le).2.2.2.1
    have hn₃ (X : Forms) : 0 ≤ landauValueNorm (S := S) (fun _ ↦ 1) (-3) X :=
      landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
    refine le_trans ?_ (hest.trans ht'.le)
    linarith [hn₃ (Ds2 (aC S) U (D1 (aC S) U (φ (t • δ)))),
      hn₃ (fun i ↦ Lap (aC S) U (φ (t • δ) i))]
  have hsol : ∀ᶠ t : ℝ in 𝓝 0, retainedFunctionalGauge hG Ω U (φ (t • δ)) = 0 ∧
      φ (t • δ) = retainedDivergenceFixedSolution hG Ω U J₀ D' F₀'
        (dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω) (retainedLayerRestrictL Ω (b t)) := by
    filter_upwards [hball, hsmall] with t ht hn
    obtain ⟨hp, hg, hl, hc⟩ := hchart.phase (t • δ) ht (hlie t)
    have he := RetainedPlaquetteCriticalSupportedConclusion.eq_fixedSolution hconcl hcollar hsep
      hp hl hg hn hc
    rw [← hφ, hrows (t • δ) ht (hlie t)] at he
    exact ⟨hg, he⟩
  obtain ⟨A, hA, hpath⟩ := hAlg.exists_first_path hchart.nested.vectorAverage hrad ha₄ hf hV hVπ
    hfix.fixed hJ hbO (hsol.mono fun t h ↦ h.2 ▸ h.1)
  refine ⟨hΩ, hsep, hAlg, hchart.nested.vectorAverage, hC, _, D', A, hrad, hf, hVπ,
    order_iff_isBigO.2 (by simpa only [pow_one] using hA.norm_right), ?_⟩
  filter_upwards [hball, hsol, hpath] with t ht hs hp
  rw [← hseries _ ht.le]
  exact ⟨hp.1, hp.2.1.le, hp.2.2.1, hp.2.2.2.1, hs.2.trans hp.2.2.2.2⟩

end CoreLean.RetainedVariational
