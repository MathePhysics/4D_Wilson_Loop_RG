module

public import CoreLean.WilsonLoop.Core.DataActionSupport
public import CoreLean.WilsonLoop.Core.LinearisedMoveAverages

/-!
# The background field at a real critical field

Let `U` be a gauge field which is critical on a support `Ω` and has small plaquettes and currents
near `Ω`.  There is a background field `φ` at `U` for the data on `Ω`, on a polydisc whose radius
depends on `L` and `G` only: it is holomorphic, in the Landau gauge of `U`, has the bound `B₆‖B‖`,
is critical at real data, and its relative average is the constraint field of the data.  Along
every real line of data the fixed-point equation of Core `thm:critical` holds (Core,
`thm:background-field`, `thm:critical`, with the Dirichlet domain `Ω`).

The support and the Dirichlet domain are equal here, as in Core, the proof of
`lem:complex-minimisers`: the operators have the Dirichlet domain `Y'`, and the field is continued
off `Y'` by the reference field.

## Main statements

* `CoreLean.RetainedVariational.exists_backgroundField_at_criticalField`.

## References

* Core `thm:critical`, `thm:background-field`, `lem:complex-minimisers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump PairConcrete ConcretePairing CompressedInverse SFBounds Filter
  WalkLocal WalkBridge RetainedGauge
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The background field at a critical field** (Core, `thm:background-field`(i), (ii) with
`thm:critical`): the properties of a function `φ` of the data on the polydisc `‖B‖ ≤ r`, at a gauge
field `U` with the Dirichlet domain `Ω` and with the data `V₀`. -/
structure IsBackgroundFieldAt {S : SeqDom} (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (r B₆ : ℝ) (φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)) :
    Prop where
  map_zero : φ 0 = 0
  analyticAt : ∀ B, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → AnalyticAt ℂ φ B
  piF1_eq : ∀ B, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → piF1 hG (S.ef ⁻¹' Ω) (φ B) = φ B
  inLandauGauge : ∀ B, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → InLandauGauge S hG Ω U (φ B)
  norm_le : ∀ B, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    landauFieldNorm U (fun _ ↦ 1) (φ B) +
      landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) U (D1 (aC S) U (φ B))) +
      landauValueNorm (S := S) (fun _ ↦ 1) (-3) (fun i ↦ Lap (aC S) U (φ B i)) ≤ B₆ * ‖B‖
  mem_lie : ∀ B, (∀ c, B c ∈ G.lie) → ‖B‖ < r → ∀ i x, φ B i x ∈ G.lie
  criticalField : ∀ B, (∀ c, B c ∈ G.lie) → ‖B‖ < r →
    CriticalField S hG (AverageHolo.moveC U (aC S • φ B))
  layerData_eq : ∀ B, (∀ c, B c ∈ G.lie) → ‖B‖ < r → ∀ c ∈ retainedLayerBonds S Ω,
    layerData S (constraintChartMove S U (φ B)) c = retainedBackgroundMovedData V₀ B c
  constraint_eq : ∀ B, (∀ c, B c ∈ G.lie) → ‖B‖ < r →
    retainedLinearisingConstraint Ω U (φ B) =
      retainedLayerRestrictL Ω (constraintField S .mean (retainedBackgroundMovedData V₀ B) V₀)
  slice : ∀ δ, (∀ c, δ c ∈ G.lie) → DataActionSlice hG Ω U φ δ fun t ↦
    constraintField S .mean (retainedBackgroundMovedData V₀ (t • δ)) V₀

/-- **There is a background field at every critical field with small plaquettes near the support**
(Core, `thm:background-field`, `thm:critical`), on a polydisc whose radius `r` depends on `L` and
`G` only. -/
theorem exists_backgroundField_at_criticalField [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hodd : ∃ R : SeqDom, R.L = L) (mMin : ℕ) :
    ∃ (m₁ R₁ : ℕ) (a ε₀ r B₆ ϱ : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ 0 < a ∧ 0 < ε₀ ∧ 0 < r ∧
      0 ≤ B₆ ∧
      ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₁ ≤ S.R → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
      ∀ (Ω : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
        Ω = ⋃ x ∈ C, cell (sM S 0) x) →
      S.ef ⁻¹' Ω ⊆ Z → RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
      ∀ (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → LatticeKappa.IsGField G U →
        retainedBaseGaugeExtension (S := S) Z U = U → RetainedBaseFieldBounds hG Z U a →
        (∀ c, V₀ c ∈ G.carrier) → RegularDataOn S Ω V₀ ε →
        (∀ c ∈ retainedLayerBonds S Ω, V₀ c = layerData S U c) →
        RegularDataOn S Ω (layerData S U) ε →
        SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U) →
        ∃ φ, IsBackgroundFieldAt hG Ω U V₀ r B₆ φ := by
  obtain ⟨R, rfl⟩ := hodd
  have hL := R.three_le_L
  have hGc := G.isClosed_mats
  have eventually_mul_le (C : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ α : ℝ in 𝓝[>] 0, C * α ≤ c := by
    have h : Tendsto (fun α : ℝ ↦ C * α) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul C).tendsto (0 : ℝ)
    exact ((h.eventually (gt_mem_nhds hc)).mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds
  have hconn := G.isConnected_carrier
  obtain ⟨m, c₄, c₄', C₂, C₃, C_Q, C_K, hm, hc₄, hC₃, halgebra⟩ :=
    exists_operatorAlgebra_onGrid hG hGc hconn hL
  obtain ⟨m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃, hmm, hm₂, hR₁, -, -, -, -, -, -, hcBox,
    hfields, hcritical, -⟩ := exists_retainedVariationalProblemOnSupportAt_with_grid R hG hGc hconn
      (βb := 3 / 4) (by norm_num) (by norm_num) (max mMin m)
  have hm₁ : m ≤ m₁ := (le_max_right _ _).trans hmm
  have hmoved := retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent
    R hG hGc hconn hm₂ hR₁ hcritical
  obtain ⟨cAlg, hcAlg, halg⟩ := halgebra m₁ R₁ ρ cBox BBox hm₁ hcBox hfields
  obtain ⟨εCf, rCf, Ccf, hεCf, hrCf, hCcf, hdata⟩ := retained_background_constraint_on G R.L hL
  obtain ⟨P, ρ', c, BBox', θ, Bd, c₅, κ, κ', a₄, a₅, B₅, t', -, -, hc, -, -, -, -, hBd, hc₅, hκ,
    hκ', ha₄, ha₅, -, -, hbg⟩ := hcritical
  obtain ⟨a, ε₀, r, t, δ, B₆, B₆', ϱ, δMax, ha, hε₀, hr, ht, hδ, hδMax, hB₆, hB₆', hmv⟩ := hmoved
  let q' := retainedPlaquetteCoefficient R.L R₁ BBox'
  obtain ⟨α, hαa, hαc, hαalg, hα₅, hα⟩ := ((eventually_mul_le 1 ha).and
    ((eventually_mul_le 1 hc).and ((eventually_mul_le 1 hcAlg).and
      ((eventually_mul_le (((R.L : ℝ) ^ m₁ + 1) * q') ha₅).and self_mem_nhdsWithin)))).exists
  rw [one_mul] at hαa hαc hαalg
  refine ⟨m₁, R₁, α, min ε₀ εCf, min r rCf, B₆,
    max ϱ (max ρ' (max ρ (6 * (R.L : ℝ) * R₁ * (R.L : ℝ) ^ m₁))), (le_max_left _ _).trans hmm, hm₂,
    hR₁, hα, lt_min hε₀ hεCf, lt_min hr hrCf, hB₆, ?_⟩
  intro S hSL hSM hSR hSep hTor hLarge Ω Z hΩ hΩc hgrid hΩZ hZ U V₀ ε hε hε' hU hUZ hB hV₀ hV₀r
    hVdata hVr hcrit
  obtain ⟨hs₁, hs₂, hs₃⟩ := by simpa only [max_le_iff (a := ϱ), max_le_iff (a := ρ')] using hSep
  have hsep : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hrowsΩ : retainedLayerBonds S (S.ef '' (S.ef ⁻¹' Ω)) = retainedLayerBonds S Ω :=
    retainedLayerBonds_image_preimage S Ω
  have hmv' := hmv S hSL hSM hSR hs₁ hTor hLarge Ω Ω Z hΩ hΩ subset_rfl hΩc hΩc hgrid hΩZ hZ U V₀ ε
    hε (hε'.trans (min_le_left _ _)) hU (plaquette_base_bounds_mono hG Z U hαa hB)
  simp only [hUZ] at hmv'
  obtain ⟨D, F, hchart, F₁, Ccf₁, -, hid, -, hrows, -⟩ := hmv'
    (fun c hc ↦ hVdata c (hrowsΩ ▸ hc)) hVr hcrit
  obtain ⟨hCf, hseries⟩ := hdata S hSL hsep Ω hΩ V₀ ε hε (hε'.trans (min_le_right _ _)) hV₀r hV₀
  have hr₁ : min r rCf ≤ r := min_le_left _ _
  have hr₂ : min r rCf ≤ rCf := min_le_right _ _
  have hchart' : RetainedSupportMovedInnerCharts hG (S.ef ⁻¹' Ω) Ω U V₀ D F (min r rCf) t δ (3 / 4)
      B₆ B₆' :=
    ⟨hchart.nested, hchart.nearby,
      ⟨hchart.inner.1, fun B hBL hB ↦ hchart.inner.2 B hBL (hB.trans hr₁)⟩,
      fun B hB ↦ hchart.phase B (hB.trans_le hr₁), fun B hB ↦ hchart.rows B (hB.trans_le hr₁)⟩
  have hCf' : RetainedBackgroundConstraintAt V₀ (min r rCf) Ccf :=
    ⟨hCf.1, fun B hB ↦ hCf.2.1 B (hB.trans hr₂), hCf.2.2⟩
  have hm₂' : 2 ≤ S.mM := hSM ▸ hm.trans hm₁
  obtain ⟨halgV, hremV⟩ := halg S hSL hSM (by omega) hs₃ hLarge Ω hΩ hΩc hgrid Z hZ U α hα hαalg
    hU hB
  have hbgV := hbg S hSL hSM hs₂ hTor hLarge Ω hΩ hΩc hgrid Z hZ U α (le_of_lt hα) hαc
    (fun i x _ ↦ hU i x) hB (by rw [← mul_assoc]; exact hα₅)
  simp only [hUZ] at halgV hremV hbgV
  obtain ⟨_, _, _, _, hopV⟩ := hbgV.operators
  obtain ⟨D', F₀', F₁', hfix, hconcl, -⟩ := hbgV.reconstructions
  refine ⟨retainedSupportedComparisonSolution hG Ω U V₀ D F, ?_⟩
  exact
    { map_zero := hchart'.inner.1
      analyticAt := fun B hBL hB ↦ (hchart'.inner.2 B hBL hB).1
      piF1_eq := fun B hBL hB ↦ (hchart'.inner.2 B hBL hB).2.1
      inLandauGauge := fun B hBL hB ↦ (hchart'.inner.2 B hBL hB).2.2.1
      norm_le := fun B hBL hB ↦ (hchart'.inner.2 B hBL hB).2.2.2.1
      mem_lie := fun B hBL hB ↦ (hchart'.phase B hB hBL).2.2.1
      criticalField := fun B hBL hB ↦ (hchart'.phase B hB hBL).2.2.2
      layerData_eq := fun B hBL hB c hc ↦ by
        have hB₀ : retainedSupportExteriorData (S.ef ⁻¹' Ω) Ω B = 0 := by
          classical
          funext c
          simp only [retainedSupportExteriorData, hrowsΩ, Set.sdiff_self, Set.mem_empty_iff_false,
            ite_false, Pi.zero_apply]
        have h := hchart'.rows B hB hBL c (hrowsΩ.symm ▸ hc)
        simp only [hB₀, sub_zero] at h
        exact h
      constraint_eq := fun B hBL hB ↦ by
        rw [← hseries B (hB.le.trans hr₂)]
        exact hrows B (hB.trans_le hr₁) hBL
      slice := fun δ hδ ↦ dataActionSlice_of_fixedChart hΩ hΩc hsep
        (halgV (retained_critical_supported_green_data hG Ω U _ hΩ hm₂' hsep
          (fun μ x hx ↦ (truncD_of_mem hx).symm) hopV))
        (fun i x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hU i x)) zero_le_one hc₄ hC₃
        hremV hκ.le (retainedLinearisingRadius_conditions (zero_le_one.trans hBd) hc₅ hκ hκ').1 ha₄
        ha₅ hfix hconcl ((retained_support_critical_iff S hG _ hΩc hsep U).2 hcrit)
        (lt_min hr hrCf) hchart' (fun B hB hBL ↦ hrows B (hB.trans_le hr₁) hBL) hCf'
        (fun B hB ↦ hseries B (hB.trans hr₂)) hδ }

end CoreLean.RetainedVariational
