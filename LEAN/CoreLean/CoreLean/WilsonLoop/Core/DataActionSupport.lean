module

public import CoreLean.BlockFormWideTorusPositivity
public import CoreLean.PropagatorsCorWideAverages
public import CoreLean.RetainedLandauOperatorsMovedPlaquettes
public import CoreLean.RetainedSupportComplete
public import CoreLean.WilsonLoop.Core.BlocksPatches
public import CoreLean.WilsonLoop.Core.DataActionFixedChart
public import CoreLean.WilsonLoop.Core.SupportNumbers
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The expansion of the least action on the supports of the variational problem

## Main statements

* `exists_retainedCriticalSupportedOperatorAlgebra`: the operators of the critical slice at a
  regular real field on a wide domain (`thm:landau-operators`).
* `exists_supportedAveragesLieC`: at such a field the averages of supported fields take values
  in `𝔤ᶜ`.
* `exists_operatorAlgebra_onGrid`: these operators, and `lem:constraint-remainder`, at the base of
  `thm:support` on a fixed grid.
* `exists_dataActionSlices_of_grid`: on a fixed grid the chart of the moved minimiser has the
  slices of all its inner data lines.
* `RetainedVariationalProblemOnSupportAt.exists_closedChart_of_grid`: the chart of the moved
  minimiser with any property of the inner charts which holds on the grid.
* `exists_closedChart_dataActionSlices`: above a threshold for the block size, the slices at the
  numbers of every variational problem on a grid with the two theorems of upstream.
* `exists_retainedVariationalProblemOnSupportAt_with_grid`: `thm:support` with the theorems on
  its grid.
* `exists_supported_dataActionSlices`: the uniform choice of constants and charts in
  `thm:support`, with these slices.
* `exists_supportNumbers`: numbers with `thm:support` and Core `lem:data-action` on the supports
  (`WilsonLoop.SupportNumbers`).

## Implementation notes

Upstream's `retained_support` keeps for the inner chart the equality with the reconstruction by
*some* function `F₁`, and its construction of the moved background drops the fixed-point
equations of the chart. We therefore compare with the critical configurations of
`RetainedSupportedCriticalBackgroundOnGrid`, constructed on the same grid and at the same field
(`dataActionSlice_of_fixedChart`).

The grid of `retained_support` is an existential, and the theorems on it are not part of its
statement. `exists_retainedVariationalProblemOnSupportAt_with_grid` therefore repeats its short
proof and returns them. The other statements do not depend on the choice of the grid.

A sequence of domains needs an odd ratio `L`. For an even `L` the statements are vacuous.

## References

Core, `lem:data-action`(iii), `thm:critical`, `thm:support`, `thm:landau-operators`,
`lem:constraint-remainder`, `lem:plaquette-fields`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump PairConcrete ConcretePairing CompressedInverse SFBounds Filter
  WalkLocal WalkBridge
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The operators of the critical slice at a regular real field on a wide domain**
(Core `thm:landau-operators`), given the inverses. -/
theorem exists_retainedCriticalSupportedOperatorAlgebra (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (m : ℕ) (a : ℝ), 2 ≤ m ∧ 0 < a ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), S.IsWide Ω →
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR Ω) →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
      ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S Ω) →
        (S.L : ℝ) ^ S.mM * α ≤ a → RetainedCriticalSupportedGreenData hG Ω U →
        RetainedCriticalSupportedOperatorAlgebra hG Ω U := by
  obtain ⟨mP, aP, haP, hP⟩ := retained_propagators_positive_of_wide_gauge G hGc hG hconn L hL
  obtain ⟨aQ, haQ, hQ⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  obtain ⟨aR, haR, hR⟩ := retained_landau_moved_real_geometry G hGc hG L hL
  refine ⟨max 2 mP, min aP (min aQ aR), le_max_left _ _, lt_min haP (lt_min haQ haR), ?_⟩
  intro S hSL hm hSR hT Ω hΩ hgrid U hU α hα hreg hsmall hgreen
  obtain ⟨hsP, hsQ, hsR⟩ := by simpa only [le_min_iff] using hsmall
  have hn := hn_of_mM S ((le_max_left _ _).trans hm)
  have hwide := retainedFluctuation_wideDom_of_isWide hΩ
  have hgood := (hQ S hSL hSR hn hwide U α hα hU hreg 0 0 le_rfl (regCovFieldOn_zero _ U)
    (by simpa using hsQ)).1
  have hreal := hR S hSL hSR hn hwide U α hα hU hreg 0 0 le_rfl (regCovFieldOn_zero _ U)
    (by simpa using hsR)
  simp only [retained_critical_supported_moved_zero Ω U] at hgood hreal
  obtain ⟨hW, hQR, hC₂⟩ := hreal hU
  have hpos : RetainedPropagatorPositivity hG Ω U :=
    (hP S hSL ((le_max_right _ _).trans hm) hSR hT Ω hgrid hwide U hU α hα hreg hsP).2.2.2
  have hsep : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  exact retained_critical_supported_operator_algebra hG hGc hconn Ω U hΩ hsep hn hU hpos hW hgood
    hQR (fun c ↦ (hC₂ c (hgood c)).1) (fun A A' hA hA' c ↦ (hC₂ c (hgood c)).2 A A' hA hA') hgreen

/-- The averages of supported fields take values in `𝔤ᶜ` at a regular field of the group on a
wide domain, which is upstream's theorem with no complex perturbation. -/
theorem exists_supportedAveragesLieC (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), S.IsWide Ω →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
      ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S Ω) →
        (S.L : ℝ) ^ S.mM * α ≤ a → SupportedAveragesLieC hG Ω U := by
  obtain ⟨a, ha, hQ⟩ := retained_landau_Qseq_complex_of_wide_regular G hGc hG hconn L hL
  refine ⟨a, ha, fun S hSL hm hSR Ω hΩ U hU α hα hreg hsmall A hA c ↦ ?_⟩
  have h := hQ S hSL hSR (hn_of_mM S hm) (retainedFluctuation_wideDom_of_isWide hΩ) U α hα hU hreg
    0 0 le_rfl (regCovFieldOn_zero _ U) (fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem)
    (by simpa using hsmall) A (hA ▸ QLieC.piF1_mem hG _ A) c.val
  rwa [retained_critical_supported_moved_zero] at h

/-- Core `lem:constraint-remainder` at a regular real field on a wide domain, which is
upstream's theorem with no complex perturbation. -/
theorem exists_retainedConstraintRemainderAt (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ a c₄ c₄' C₂ C₃ C_Q C_Q' : ℝ, 0 < a ∧ 0 < c₄ ∧ 0 ≤ C₃ ∧
      ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), S.IsWide Ω →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
      ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S Ω) →
        (S.L : ℝ) ^ S.mM * α ≤ a → RetainedConstraintRemainderAt Ω U 1 c₄ c₄' C₂ C₃ C_Q C_Q' := by
  obtain ⟨a, c₄, c₄', C₂, C₃, C_Q, C_Q', ha, hc₄, -, -, -, hC₃, -, -, hC⟩ :=
    retained_constraint_remainder_of_wide_chart G hGc hconn L hL
  refine ⟨a, c₄, c₄', C₂, C₃, C_Q, C_Q', ha, hc₄, hC₃, ?_⟩
  intro S hSL hm hSR Ω hΩ U hU α hα hreg hsmall
  have hRM : 4 * S.L ^ 2 ≤ S.R * S.L ^ S.mM :=
    Nat.mul_le_mul (by have := S.Lpos; omega) (Nat.pow_le_pow_right S.Lpos hm)
  have h := hC S hSL hm hSR hRM Ω hΩ U α hα hU hreg 0 0 1 le_rfl one_pos
    (fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem) (regCovFieldOn_zero _ U) (by simpa using hsmall)
  rwa [retained_critical_supported_moved_zero] at h

omit [NeZero N] in
/-- Regularity on the wide class passes along an equality of sequences. The fields and domains of
the two sequences have different types, so they are compared by `HEq`, as upstream does in its
inductions on truncated sequences. -/
theorem regWide_of_heq {S T : SeqDom} (hT : T = S) {U : Config N (SequenceAverages.N0 S)}
    {V : Config N (SequenceAverages.N0 T)} (hU : HEq V U) {Ω : Set (Tor (ellT S.L S.mT))}
    {Ω' : Set (Tor (ellT T.L T.mT))} (hΩ : HEq Ω' Ω) {m : ℕ} {α : ℝ} {two : Bool}
    (h : T.toDomSeq.RegWide G m V α (dirichletRegularSites T Ω') two) :
    S.toDomSeq.RegWide G m U α (dirichletRegularSites S Ω) two := by
  subst hT
  rw [← eq_of_heq hU, ← eq_of_heq hΩ]
  exact h

/-- The regularity of a continued field on the grid of Core `thm:support`, from the
plaquette fields theorem at the block size of the sequence itself. -/
theorem regWide_of_plaquetteFields {L m R₁ : ℕ} {ρ cBox BBox : ℝ}
    (h : RetainedPlaquetteFieldsTheorem hG L m R₁ ρ cBox BBox) {S : SeqDom} (hL : S.L = L)
    (hm : S.mM = m)
    (hsep : max ρ (6 * (L : ℝ) * R₁ * (L : ℝ) ^ m) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hT : 10 * S.L ^ m < S.L ^ S.mT) {Ω : Set (Tor (ellT S.L S.mT))} (hΩ : S.IsWide Ω)
    (hcollar : SupportCollar S (S.ef ⁻¹' Ω))
    (hgrid : ∃ C ⊆ Lat (ellT S.L S.mT) (sM S 0), Ω = ⋃ x ∈ C, cell (sM S 0) x)
    {Z : Set (Site (SequenceAverages.N0 S))} (hZ : RetainedBaseNeighbourhood S m R₁ Ω Z)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 < α)
    (hsmall : (20 * (L : ℝ) + 3 * R₁) * (L : ℝ) ^ m * (L : ℝ) ^ 3 * α ≤ cBox)
    (hU : LatticeKappa.IsGField G U) (hB : RetainedBaseFieldBounds hG Z U α) :
    S.toDomSeq.RegWide G S.mM (retainedBaseGaugeExtension Z U)
      (retainedPlaquetteCoefficient L R₁ BBox * α) (dirichletRegularSites S Ω) := by
  subst hm
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩ := h
  have hreg := ((h S hL le_rfl hsep hT).2.2 Ω Z hΩ hcollar hgrid hZ U α hα hsmall
    (fun i x _ ↦ hU i x) hB).1 S.k le_rfl
  have hS : (retainedBaseReblock S S.mM le_rfl (retained_base_cells le_rfl)).truncate S.k = S := by
    rw [retainedBaseReblock_same S rfl]
    exact S.truncate_full
  exact regWide_of_heq hS .rfl .rfl (hreg.of_two_true false)

/-- A positive number below finitely many thresholds: the linear conditions hold near `0`. -/
private theorem eventually_mul_le (C : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ α : ℝ in 𝓝[>] 0, C * α ≤ c := by
  have h : Tendsto (fun α : ℝ ↦ C * α) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul C).tendsto (0 : ℝ)
  exact ((h.eventually (gt_mem_nhds hc)).mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds

/-- **The operators and the constraint remainder on a fixed grid** (Core `thm:landau-operators`,
`lem:constraint-remainder`, at the base of `thm:support`). On the grid of the plaquette fields
theorem, for all large separations and all small plaquette bounds `α`, the theorems for regular real
fields apply to the extension by `1` of a field which satisfies `eq:base-setting`. -/
theorem exists_operatorAlgebra_onGrid (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (m : ℕ) (c₄ c₄' C₂ C₃ C_Q C_Q' : ℝ), 2 ≤ m ∧ 0 < c₄ ∧ 0 ≤ C₃ ∧
      ∀ (m₁ R₁ : ℕ) (ρ cBox BBox : ℝ), m ≤ m₁ → 0 < cBox →
        RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ρ cBox BBox →
      ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L → S.mM = m₁ → 21 * S.L ≤ S.R →
        max ρ (6 * (L : ℝ) * R₁ * (L : ℝ) ^ m₁) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        10 * S.L ^ m₁ < S.L ^ S.mT →
        ∀ Ω : Set (Tor (ellT S.L S.mT)), S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
        (∃ C ⊆ Lat (ellT S.L S.mT) (sM S 0), Ω = ⋃ x ∈ C, cell (sM S 0) x) →
        ∀ Z, RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 < α → α ≤ c →
          LatticeKappa.IsGField G U → RetainedBaseFieldBounds hG Z U α →
          (RetainedCriticalSupportedGreenData hG Ω (retainedBaseGaugeExtension Z U) →
            RetainedCriticalSupportedOperatorAlgebra hG Ω (retainedBaseGaugeExtension Z U)) ∧
          RetainedConstraintRemainderAt Ω (retainedBaseGaugeExtension Z U) 1 c₄ c₄' C₂ C₃ C_Q
            C_Q' := by
  obtain ⟨m, aOp, hm, haOp, hops⟩ := exists_retainedCriticalSupportedOperatorAlgebra hG hGc hconn hL
  obtain ⟨aRem, c₄, c₄', C₂, C₃, C_Q, C_K, haRem, hc₄, hC₃, hrem⟩ :=
    exists_retainedConstraintRemainderAt hG hGc hconn hL
  refine ⟨m, c₄, c₄', C₂, C₃, C_Q, C_K, hm, hc₄, hC₃, fun m₁ R₁ ρ cBox BBox hm₁ hcBox hfields ↦ ?_⟩
  let q := retainedPlaquetteCoefficient L R₁ BBox
  have hq : 0 ≤ q := zero_le_one.trans (le_max_left _ _)
  obtain ⟨c, hcbox, hcop, hcrem, hc⟩ := ((eventually_mul_le
      ((20 * (L : ℝ) + 3 * R₁) * (L : ℝ) ^ m₁ * (L : ℝ) ^ 3) hcBox).and
    ((eventually_mul_le ((L : ℝ) ^ m₁ * q) haOp).and
      ((eventually_mul_le ((L : ℝ) ^ m₁ * q) haRem).and self_mem_nhdsWithin))).exists
  refine ⟨c, hc, fun S hSL hSM hSR hSep hLarge Ω hΩ hΩc hgrid Z hZ U α hα hαc hU hB ↦ ?_⟩
  have hVG : LatticeKappa.IsGField G (retainedBaseGaugeExtension Z U) :=
    retained_plaquette_extension_gauge S Z U fun i x _ ↦ hU i x
  have hreg := regWide_of_plaquetteFields hfields hSL hSM hSep hLarge hΩ hΩc hgrid hZ hα
    ((mul_le_mul_of_nonneg_left hαc (by positivity)).trans hcbox) hU hB
  have hqα : 0 ≤ q * α := mul_nonneg hq hα.le
  have hle {a : ℝ} (h : (L : ℝ) ^ m₁ * q * c ≤ a) : (S.L : ℝ) ^ S.mM * (q * α) ≤ a := by
    rw [hSL, hSM, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hαc (by positivity)).trans h
  exact ⟨hops S hSL (hSM ▸ hm₁) hSR (hSM ▸ hLarge) Ω hΩ
    (fun hM hR ↦ retained_base_grid_dirichlet le_rfl (retained_base_cells le_rfl) Ω hgrid hM
      (by simpa [retainedBaseReblock] using hR)) _ hVG _ hqα hreg (hle hcop),
    hrem S hSL (hSM ▸ hm.trans hm₁) hSR Ω hΩ _ hVG _ hqα hreg (hle hcrem)⟩

/-- **The slices on a fixed grid** (Core `thm:critical`, `thm:support`). The critical
configurations of the supported background and those of the moved background are built on the
same grid. On a smaller plaquette ball both charts exist at the same field, and
`dataActionSlice_of_fixedChart` transfers the fixed-point equations. -/
theorem exists_dataActionSlices_of_grid (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ m : ℕ, ∀ (m₁ R₁ : ℕ) (ρ cBox BBox βb : ℝ), m ≤ m₁ → 21 * L ≤ R₁ → 0 < cBox →
      RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ρ cBox BBox →
      RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ (β := βb) →
      RetainedSupportedMovedBackgroundOnGridWithReconstruction hG L m₁ R₁ βb →
      ∃ Ccf : ℝ, 0 < Ccf ∧ RetainedSupportedMovedBackgroundOnGridWithProperty hG L m₁ R₁ βb
        (DataActionSlices hG Ccf) := by
  obtain ⟨m, c₄, c₄', C₂, C₃, C_Q, C_K, hm, hc₄, hC₃, halgebra⟩ :=
    exists_operatorAlgebra_onGrid hG hGc hconn hL
  refine ⟨m, fun m₁ R₁ ρ cBox BBox βb hm₁ hR₁ hcBox hfields hcritical hmoved ↦ ?_⟩
  obtain ⟨cAlg, hcAlg, halg⟩ := halgebra m₁ R₁ ρ cBox BBox hm₁ hcBox hfields
  obtain ⟨εCf, rCf, Ccf, hεCf, hrCf, hCcf, hdata⟩ := retained_background_constraint_on G L hL
  obtain ⟨P, ρ', c, BBox', θ, Bd, c₅, κ, κ', a₄, a₅, B₅, t', -, -, hc, -, -, -, -, hBd, hc₅, hκ,
    hκ', ha₄, ha₅, -, -, hbg⟩ := hcritical
  obtain ⟨a, ε₀, r, t, δ, B₆, B₆', ϱ, δMax, ha, hε₀, hr, ht, hδ, hδMax, hB₆, hB₆', hmv⟩ := hmoved
  let q' := retainedPlaquetteCoefficient L R₁ BBox'
  obtain ⟨α, hαa, hαc, hαalg, hα₅, hα⟩ := ((eventually_mul_le 1 ha).and
    ((eventually_mul_le 1 hc).and ((eventually_mul_le 1 hcAlg).and
      ((eventually_mul_le (((L : ℝ) ^ m₁ + 1) * q') ha₅).and self_mem_nhdsWithin)))).exists
  rw [one_mul] at hαa hαc hαalg
  refine ⟨Ccf, hCcf, α, min ε₀ εCf, min r rCf, t, δ, B₆, B₆',
    max ϱ (max ρ' (max ρ (6 * (L : ℝ) * R₁ * (L : ℝ) ^ m₁))), δMax, hα, lt_min hε₀ hεCf,
    lt_min hr hrCf, ht, hδ, hδMax, hB₆, hB₆', ?_⟩
  intro S hSL hSM hSR hSep hTor hLarge W Ω Z hW hΩ hΩW hWc hΩc hgrid hWZ hZ U V₀ ε hε hε' hU hB
    hV₀ hV₀r V Wf hVdata hVr hcrit
  obtain ⟨hs₁, hs₂, hs₃⟩ := by simpa only [max_le_iff (a := ϱ), max_le_iff (a := ρ')] using hSep
  have hsep : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  obtain ⟨D, F, hchart, F₁, -, -, hid, -, hrows, -⟩ := hmv S hSL hSM hSR hs₁ hTor hLarge W Ω Z hW hΩ
    hΩW hWc hΩc hgrid hWZ hZ U V₀ ε hε (hε'.trans (min_le_left _ _)) hU
    (plaquette_base_bounds_mono hG Z U hαa hB) hVdata hVr hcrit
  obtain ⟨hCf, hseries⟩ := hdata S hSL hsep W hW V₀ ε hε (hε'.trans (min_le_right _ _)) hV₀r hV₀
  have hr₁ : min r rCf ≤ r := min_le_left _ _
  have hr₂ : min r rCf ≤ rCf := min_le_right _ _
  have hchart' : RetainedSupportMovedInnerCharts hG Wf Ω V V₀ D F (min r rCf) t δ βb B₆ B₆' :=
    ⟨hchart.nested, hchart.nearby,
      ⟨hchart.inner.1, fun B hBL hB ↦ hchart.inner.2 B hBL (hB.trans hr₁)⟩,
      fun B hB ↦ hchart.phase B (hB.trans_le hr₁), fun B hB ↦ hchart.rows B (hB.trans_le hr₁)⟩
  have hCf' : RetainedBackgroundConstraintAt V₀ (min r rCf) Ccf :=
    ⟨hCf.1, fun B hB ↦ hCf.2.1 B (hB.trans hr₂), hCf.2.2⟩
  refine ⟨D, F, hchart', ⟨hCf', fun B hB ↦ hseries B (hB.trans hr₂), F₁,
    fun B hBL hB ↦ hid B hBL (hB.trans hr₁)⟩, fun δ hδ _ ↦ ?_⟩
  -- the operators and the chart with the fixed-point equations at the same field
  have hVG : LatticeKappa.IsGField G V :=
    retained_plaquette_extension_gauge S Z U fun i x _ ↦ hU i x
  have hm₂ : 2 ≤ S.mM := hSM ▸ hm.trans hm₁
  obtain ⟨halgV, hremV⟩ := halg S hSL hSM (by omega) hs₃ hLarge Ω hΩ hΩc hgrid Z hZ U α hα hαalg
    hU hB
  have hbgV := hbg S hSL hSM hs₂ hTor hLarge Ω hΩ hΩc hgrid Z hZ U α (le_of_lt hα) hαc
    (fun i x _ ↦ hU i x) hB (by rw [← mul_assoc]; exact hα₅)
  obtain ⟨_, _, _, _, hopV⟩ := hbgV.operators
  obtain ⟨D', F₀', F₁', hfix, hconcl, -⟩ := hbgV.reconstructions
  exact dataActionSlice_of_fixedChart hΩ hΩc hsep
    (halgV (retained_critical_supported_green_data hG Ω V _ hΩ hm₂ hsep
      (fun μ x hx ↦ (truncD_of_mem hx).symm) hopV))
    (fun i x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hVG i x)) zero_le_one hc₄ hC₃ hremV
    hκ.le (retainedLinearisingRadius_conditions (zero_le_one.trans hBd) hc₅ hκ hκ').1 ha₄ ha₅
    hfix hconcl ((retained_support_critical_iff S hG Wf hWc hsep V).2 hcrit) (lt_min hr hrCf)
    hchart' (fun B hB hBL ↦ hrows B (hB.trans_le hr₁) hBL) hCf'
    (fun B hB ↦ hseries B (hB.trans hr₂)) hδ

/-- The slices persist at smaller radii. -/
theorem DataActionSlices.mono (hG : G.LieInput) (Ccf : ℝ) (T Ω U V D F) {r r' : ℝ} (hr : r' ≤ r)
    (h : DataActionSlices hG Ccf T Ω U V D F r) : DataActionSlices hG Ccf T Ω U V D F r' :=
  ⟨retained_support_inner_principal_reconstruction_mono hG Ccf T Ω U V D F hr h.1, h.2⟩

/-- The problem on the support has no content at a ratio `L` of no sequence of domains
(`L` even). -/
private theorem retainedVariationalProblemOnSupportAt_of_not_exists (hG : G.LieInput) {L : ℕ}
    (hL : ¬∃ S : SeqDom, S.L = L) (m R₁ R₂ : ℕ) (ρ cBox BBox B₃ βb : ℝ) {a₀ a₁ : ℝ} (ha₁ : 0 < a₁) :
    RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ cBox BBox a₀ a₁ B₃ βb ∧
      ∀ Q, RetainedSupportMovedClosedChartAtScales hG L m R₁ R₂ a₀ a₁ 1 5 βb 1 Q := by
  have h {p : SeqDom → Prop} : ∀ S : SeqDom, S.L = L → p S := fun S hS ↦ (hL ⟨S, hS⟩).elim
  have hclosed (Q) : RetainedSupportMovedClosedChartAtScales hG L m R₁ R₂ a₀ a₁ 1 5 βb 1 Q :=
    ⟨a₁, 1, 0, 0, 0, 1, 0, ha₁, le_rfl, one_pos, le_rfl, le_rfl, le_rfl, one_pos, le_rfl, h⟩
  have hinner (Q) :
      RetainedSupportMovedMinimiserUniformTheoremWith hG L m R₁ R₂ a₀ a₁ B₃ 1 5 βb 1 Q :=
    ⟨a₁, 0, 0, 0, 1, 0, ha₁, le_rfl, le_rfl, le_rfl, le_rfl, one_pos, le_rfl, h⟩
  refine ⟨{ core := ?_, rawGaugeCritical := ?_, background := ⟨1, 5, 1, 1, le_rfl, by norm_num,
    one_pos, one_pos, ⟨1, one_pos, h⟩, ?_, hinner _, hclosed _⟩ }, hclosed⟩
  · exact
    { covariance := ⟨1, one_pos, h⟩
      restriction := retained_support_restriction hG
      minimalOrbit := h
      regularity := h
      continuedLandauCritical := ⟨1, 0, 1, 1, 1, 1, 0, one_pos, le_rfl, one_pos, one_pos, le_rfl,
        one_pos, le_rfl, h⟩ }
  · exact ⟨1, 0, 1, 1, 1, 1, 0, one_pos, le_rfl, one_pos, one_pos, le_rfl, one_pos, le_rfl, h⟩
  · exact ⟨a₁, 1, 1, 1, 0, 0, 0, 0, ha₁, le_rfl, one_pos, one_pos, one_pos, le_rfl, le_rfl,
      le_rfl, h⟩

/-- **The chart of the moved minimiser with a property of its reconstruction** (Core `thm:support`,
`lem:support-moved-minimiser`), at the numbers of every variational problem on a grid: a property of
the inner charts which holds on the grid and persists at smaller radii holds for the chart of the
moved minimiser. -/
theorem RetainedVariationalProblemOnSupportAt.exists_closedChart_of_grid (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L m₁ R₁ R₂ : ℕ}
    {ρ cBox BBox aV0 aV1 B₃ βb : ℝ} (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁) (hR₁₂ : R₁ ≤ R₂)
    (hgeom : L * (20 + 5 * R₁) + 6 ≤ R₂) (haV0 : 0 < aV0) (haV1 : 0 < aV1) (hB₃ : 1 ≤ B₃)
    (h : RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb)
    (Q : RetainedSupportInnerChartProperty hG)
    (hQ : ∀ T Ω U V₀ D F₀ {r r' : ℝ}, r' ≤ r → Q T Ω U V₀ D F₀ r → Q T Ω U V₀ D F₀ r')
    (hgrid : RetainedSupportedMovedBackgroundOnGridWithProperty hG L m₁ R₁ βb Q) :
    ∃ Cd Cd' δMax : ℝ, 1 ≤ Cd ∧ 1 + 4 * Cd ≤ Cd' ∧
      RetainedSupportMovedClosedChartAtScales hG L m₁ R₁ R₂ aV0 aV1 Cd Cd' βb δMax Q := by
  obtain ⟨Cd, Cd', -, -, hCd, hCd', -, -, hmoved, -⟩ := h.background
  have hCd₀ : 0 < Cd' := by linarith
  obtain ⟨δMax, -, hinner⟩ := retained_support_moved_minimiser_from_background_grid_with hG hGc
    hconn hL hm₁ hR₁₂ hgeom Q hQ haV0 haV1 hB₃ hCd hCd₀
    (fun S hSL hSM hSR hWalk W hW V ε hε hε₁ hV hData ↦
      (h.core.minimalOrbit S hSL hSM hSR hWalk W hW V hV ε hε hε₁ hData).orbit hG S W) hgrid
  exact ⟨Cd, Cd', δMax, hCd, hCd', retained_support_moved_closed_chart hG
    (by nlinarith) (one_pos.trans_le hCd) hCd₀ _ hmoved hinner⟩

/-- **The slices at the numbers of a given problem** (Core `lem:data-action`(iii),
`thm:critical`, `thm:support`). There is a threshold for the block size with the following
property. On every grid above it at which the plaquette fields theorem and the critical
background hold, and at the numbers of *every* variational problem on this grid, the chart of
the moved minimiser can be chosen with the slices of all its inner data lines.

The variational problem by itself does not suffice. It records neither the operators nor the
fixed-point equations of its chart, and it does not bound its block size from below, which the
positivity of the operators requires (`retained_propagators_positive_of_wide_gauge`). -/
theorem exists_closedChart_dataActionSlices (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ m : ℕ, ∀ (m₁ R₁ : ℕ) (ρ cBox BBox βb : ℝ), m ≤ m₁ → 21 * L ≤ R₁ → 0 < cBox →
      RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ρ cBox BBox →
      RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ (β := βb) →
      ∀ (R₂ : ℕ) (ρ' cBox' BBox' aV0 aV1 B₃ : ℝ), R₁ ≤ R₂ → L * (20 + 5 * R₁) + 6 ≤ R₂ →
        0 < aV0 → 0 < aV1 → 1 ≤ B₃ →
        RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ' cBox' BBox' aV0 aV1 B₃ βb →
        ∃ Cd Cd' δMax Ccf : ℝ, 1 ≤ Cd ∧ 1 + 4 * Cd ≤ Cd' ∧ 0 < Ccf ∧
          RetainedSupportMovedClosedChartAtScales hG L m₁ R₁ R₂ aV0 aV1 Cd Cd' βb δMax
            (DataActionSlices hG Ccf) := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  swap
  · refine ⟨0, fun m₁ R₁ _ _ _ βb _ _ _ _ _ R₂ ρ' cBox' BBox' aV0 aV1 B₃ _ _ _ haV1 _ _ ↦
      ⟨1, 5, 1, 1, le_rfl, by norm_num, one_pos, ?_⟩⟩
    exact (retainedVariationalProblemOnSupportAt_of_not_exists hG hR m₁ R₁ R₂ ρ' cBox' BBox' B₃ βb
      haV1).2 _
  obtain ⟨R, rfl⟩ := hR
  obtain ⟨m, hslices⟩ := exists_dataActionSlices_of_grid hG hGc hconn hL
  refine ⟨max 2 m, fun m₁ R₁ ρ cBox BBox βb hm hR₁ hcBox hfields hcritical R₂ ρ' cBox' BBox' aV0
    aV1 B₃ hR₁₂ hgeom haV0 haV1 hB₃ h ↦ ?_⟩
  have hm₂ : 2 ≤ m₁ := (le_max_left _ _).trans hm
  obtain ⟨Ccf, hCcf, hchart⟩ := hslices m₁ R₁ ρ cBox BBox βb ((le_max_right _ _).trans hm) hR₁ hcBox
    hfields hcritical
    (retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent
      R hG hGc hconn hm₂ hR₁ hcritical)
  obtain ⟨Cd, Cd', δMax, hCd, hCd', hclosed⟩ := h.exists_closedChart_of_grid hGc hconn hL hm₂ hR₁₂
    hgeom haV0 haV1 hB₃ _ (DataActionSlices.mono hG Ccf) hchart
  exact ⟨Cd, Cd', δMax, Ccf, hCd, hCd', hCcf, hclosed⟩

/-- **The variational problem on the supports with its grid** (Core `thm:support`). This is
upstream's `retained_support`, by its own proof, which also returns the two theorems on the
selected grid. These are existentials inside that proof. -/
theorem exists_retainedVariationalProblemOnSupportAt_with_grid (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {βb : ℝ} (hβ : 0 < βb) (hβ₁ : βb < 1) (mMin : ℕ) :
    ∃ (m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R₁ ≤ R₂ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧ 0 < cBox ∧
      RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ρ cBox BBox ∧
      RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁ (β := βb) ∧
      RetainedVariationalProblemOnSupportAt hG R.L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb := by
  -- This repeats upstream's proof of `retained_support`, whose statement forgets `hfields` and
  -- `hBackground`. The present statement should become the primary one in upstream's file, with
  -- `retained_support` as a corollary.
  have hL := R.three_le_L
  obtain ⟨mReg, hReg⟩ := retained_supported_critical_regular_at_least R hG hGc hconn
  obtain ⟨m₁, R₁, ρ, cBox, BBox, hm, hm₂, hR₁, -, hcBox, hBBox, hBox, ⟨hZero, hBackground⟩,
      hfields⟩ :=
    retained_plaquette_fields_of_critical_provider_with R hG hGc hconn (max mMin mReg)
      (fun m₁ R₁ ↦
        (∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
          RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal) ∧
        RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁ (β := βb))
      fun q _ ↦ retained_critical_supported_uniform_with_zero_slice_and_background_at_exponent
        R hG hGc hconn q hβ hβ₁
  obtain ⟨ρZero, cZero, aZero, rReal, hcZero, haZero, hrReal, hZeroAt⟩ := hZero
  obtain ⟨Rzero, hZeroUniform⟩ := retained_supported_zero_slice_on_grid hG R.L m₁ R₁
    hL hm₂ ρZero cZero aZero rReal hZeroAt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hSelection⟩ :=
    retained_supported_minimal_orbit_from_plaquette_fields_with_selection R hG hGc hconn m₁ R₁ hm₂
      hR₁ ρ cBox BBox hcBox (fun _ _ _ ↦ ⟨cBox, BBox, hcBox, hBBox, hBox⟩)
      (hReg m₁ R₁ ((le_max_right _ _).trans hm)) hfields Rzero cZero aZero rReal hcZero haZero
      hrReal hZeroUniform
  have hgrid := retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent
    R hG hGc hconn hm₂ hR₁ hBackground
  obtain ⟨a, ε₀, ha, hε₀, hCharts⟩ :=
    retained_support_continued_charts_of_moved_background_grid hG R.L m₁ R₁ hgrid
  obtain ⟨R₂, aV0, aV1, B₃, hR₁₂, hgeom, haV0, haV1, hB₃, hBase, hData, hallow, hCore, hFinish⟩ :=
    retained_support_at_selected_background_caps hG hGc hconn R.L m₁ R₁ hL hm₂ ρ cBox BBox
      hfields hSelection (βb := βb) a ε₀ ha hε₀
  obtain ⟨Cd, Cd', hCd, hCd', hMoved, hContinued⟩ := (hFinish (hCharts R₂ hR₁₂
    ((by omega : 5 * R.L ≤ R₁).trans hR₁₂) aV0 aV1 B₃ hBase hData)).continuedBackground
  obtain ⟨Ccf, hCcf, hprincipal⟩ :=
    retained_support_inner_principal_reconstruction_of_grid hG R.L m₁ R₁ hL hR₁ hgrid
  have hCd₀ : 0 < Cd' := by linarith
  obtain ⟨δMax, hδMax, hInner⟩ := retained_support_moved_minimiser_from_background_grid_with hG hGc
    hconn hL hm₂ hR₁₂ hgeom (RetainedSupportInnerPrincipalReconstruction hG Ccf)
    (retained_support_inner_principal_reconstruction_mono hG Ccf) haV0 haV1 hB₃ hCd hCd₀
    (fun S hSL hSM hSR hWalk W hW V ε hε hε₁ hV hData ↦
      (hCore.minimalOrbit S hSL hSM hSR hWalk W hW V hV ε hε hε₁ hData).orbit hG S W) hprincipal
  exact ⟨m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃, (le_max_left _ _).trans hm, hm₂, hR₁, hR₁₂, hgeom,
    haV0, haV1, hB₃, hallow, hcBox, hfields, hBackground, hCore,
    retained_support_gauge_critical_at_raw_scale hG R.L m₁ R₁ R₂ R.Lpos ρ cBox BBox hcBox
      hCore.continuedLandauCritical, Cd, Cd', δMax, Ccf, hCd, hCd', hδMax, hCcf, hMoved, hContinued,
    hInner, retained_support_moved_closed_chart hG (by omega) (one_pos.trans_le hCd) hCd₀ _
      hMoved hInner⟩

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **Uniform choice of the chart with its slices** (Core `lem:data-action`(iii),
`thm:critical`, `thm:support`), from `exists_closedChart_dataActionSlices` on a grid selected
above its threshold and above a given `mMin`, in which a consumer joins its own thresholds.

All numbers here depend on `L`, `G` and `mMin` only. For numbers `K` of `thm:minimiser` chosen
afterwards they are thresholds, `m₁ ≤ K.eM₁`, `R₂ ≤ K.R₂` and `K.a₀v ≤ aV0`: the block size and
the collar of a sequence for `K` then suffice here, and its minimisers are those at the cutoff
`aV0` by `RetainedSupportedMinimalOrbitAt.supportedMinimalField_iff`.

So a consumer which quantifies over every `K` needs these inequalities as hypotheses, and the
regime of the constants (`wlRegime`) is their place. It cannot use
`exists_closedChart_dataActionSlices` at the numbers of `K` instead, since
`MinimiserConstants.IsMinimalOrbit` does not supply the two theorems on the grid. -/
theorem exists_supported_dataActionSlices (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (mMin : ℕ) :
    ∃ (m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ Cd Cd' δMax Ccf : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ R₁ ≤ R₂ ∧ L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ (3 / 4) ∧
      1 ≤ Cd ∧ 1 + 4 * Cd ≤ Cd' ∧
      RetainedSupportMovedClosedChartAtScales hG L m₁ R₁ R₂ aV0 aV1 Cd Cd' (3 / 4) δMax
        (DataActionSlices hG Ccf) := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  swap
  · obtain ⟨h, h'⟩ := retainedVariationalProblemOnSupportAt_of_not_exists hG hR (max mMin 2)
      (21 * L) (L * (20 + 5 * (21 * L)) + 6) 0 0 0 1 (3 / 4) (a₀ := 2) (a₁ := 1) one_pos
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, 0, le_max_left _ _, le_max_right _ _, le_rfl,
      by nlinarith, le_rfl, two_pos, one_pos, le_rfl, by norm_num, h, le_rfl, by norm_num, h' _⟩
  obtain ⟨R, rfl⟩ := hR
  obtain ⟨m, hslices⟩ := exists_closedChart_dataActionSlices hG G.isClosed_mats
    G.isConnected_carrier hL
  obtain ⟨m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃, hm, hm₂, hR₁, hR₁₂, hgeom, haV0, haV1, hB₃,
    hallow, hcBox, hfields, hcritical, h⟩ :=
    exists_retainedVariationalProblemOnSupportAt_with_grid R hG G.isClosed_mats
      G.isConnected_carrier (βb := 3 / 4) (by norm_num) (by norm_num) (max mMin m)
  obtain ⟨Cd, Cd', δMax, Ccf, hCd, hCd', -, hchart⟩ := hslices m₁ R₁ ρ cBox BBox (3 / 4)
    ((le_max_right _ _).trans hm) hR₁ hcBox hfields hcritical R₂ ρ cBox BBox aV0 aV1 B₃ hR₁₂ hgeom
    haV0 haV1 hB₃ h
  exact ⟨m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃, Cd, Cd', δMax, Ccf, (le_max_left _ _).trans hm,
    hm₂, hR₁, hR₁₂, hgeom, haV0, haV1, hB₃, hallow, h, hCd, hCd', hchart⟩

/-- **There are numbers of the variational problem on a support** (Core `thm:support`,
`lem:data-action` with `eq:data-expansion` on every layer), on a grid above a given `mMin`. We
exclude variations in the exterior endpoint blocks of `eq:block-mean-factor`, which
could otherwise change the constraint on the next layer (`constraintField_next_layer_ne_zero`).
With the operator grid fixed, the cutoff can absorb `(M_c + 1) α ≤ a₅`. -/
theorem exists_supportNumbers (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (mMin : ℕ) :
    ∃ s : WilsonLoop.SupportNumbers hG L, mMin ≤ s.m₁ := by
  obtain ⟨m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃, Cd, Cd', δMax, Ccf, hm, hm₂, h₁, h₂, h₃,
    ha₀, ha₁, hb, hsmall, h, hd, hd', hclosed⟩ := exists_supported_dataActionSlices hG hL mMin
  refine ⟨{ m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃
            two_le_m₁ := hm₂
            twentyOne_mul_le_R₁ := h₁
            R₁_le_R₂ := h₂
            collar_le_R₂ := h₃
            aV0_pos := ha₀
            aV1_pos := ha₁
            one_le_B₃ := hb
            two_mul_B₃_mul_aV1_le := hsmall
            variationalProblem := h
            dataAction := ?_ }, hm⟩
  apply h.exists_dataAction_of_closedChart (by omega) (by omega) (zero_le_one.trans hb)
    (Ccf := Ccf) (δMax := δMax) hd hd'
  unfold RetainedSupportMovedClosedChartAtScales at hclosed ⊢
  gconvert hclosed
  exact this.expansionOn R₁

end CoreLean.RetainedVariational
