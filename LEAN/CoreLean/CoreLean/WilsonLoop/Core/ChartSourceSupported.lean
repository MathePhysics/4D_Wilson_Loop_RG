module

public import CoreLean.RetainedCriticalSupportedReference
public import CoreLean.RetainedPlaquetteFieldsReblock
public import CoreLean.WilsonLoop.Core.BlocksPatches
public import CoreLean.WilsonLoop.Core.ChartSourceUniform

/-!
# A source through the chart of a field given near a support

In the proof of Supplement `cor:core-minimisers-support`, the operators of run A have the inner
domain of the support as Dirichlet domain. The field need only be regular in a neighbourhood of
that domain. We use the extension by the identity and the operators at the smaller block size
of the proof of `prop:core-minimisers`. The domain may be any wide union of cells of side
`M₁ a₀` on the reblocked grid, as supplied for the inner domain by
`retained_support_inner_reblocked` (Core, `def:support`).

## Main statements

* `exists_linearisingTransposeBounds_supported` gives a common radius and bounds for the two
  transposes at the extended field and its current on the original sequence.
* `chart_source_supported` carries the source back through the chart on the original sequence.

## Implementation notes

The supported reference supplies the divergence operators with a truncated current. This current
agrees with the actual current near the Dirichlet domain. Reblocking preserves the lift and the
weighted distance, so the same estimates apply to the chart of the original sequence.

## References

* Supplement, `lem:chart-source`, `prop:core-minimisers`, `cor:core-minimisers-support`.
* Core, `lem:base-setting`, `prop:linearising`, `prop:divergence-operators`, `thm:support`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  BlockFormDirichlet RetainedGauge SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

section Reblock

variable {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
  {m : ℕ} {hm : m ≤ S.mM} {hCells : RetainedBaseCells S m}

/-- The chart of `lem:chart-source` uses the same linearising map before and after reblocking
(Core, `prop:linearising`). Both its defining equation and the uniqueness test use the lift
`H`, which does not read the block size. -/
theorem isLinearisingOn_retainedBaseReblock_iff {r : ℝ}
    {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Matrix (Fin N) (Fin N) ℂ} :
    IsLinearisingOn (S := retainedBaseReblock S m hm hCells) hG Ω U J r D ↔
      IsLinearisingOn (S := S) hG Ω U J r D := by
  constructor
  · rintro ⟨ha, hs, hu⟩
    rw [retainedLinearisingHpi_retainedBaseReblock] at hs hu
    exact ⟨ha, hs, hu⟩
  · rintro ⟨ha, hs, hu⟩
    refine ⟨ha, ?_, ?_⟩
    · rw [retainedLinearisingHpi_retainedBaseReblock]
      exact hs
    · rw [retainedLinearisingHpi_retainedBaseReblock]
      exact hu

/-- The bounds for the reblocked pair give the bounds for the original sequence
(Supplement, `lem:chart-source`, `cor:core-minimisers-support`). The rate is unchanged since
reblocking preserves the distance on determining blocks. -/
theorem LinearisingTransposeBounds.of_retainedBaseReblock {θ a BT CD : ℝ}
    (h : LinearisingTransposeBounds (S := retainedBaseReblock S m hm hCells) hG Ω U J θ a BT CD) :
    LinearisingTransposeBounds (S := S) hG Ω U J θ a BT CD := by
  have hweight {w : Bp S → ℝ} (hw : landauWeightOfRate θ w) :
      landauWeightOfRate (S := retainedBaseReblock S m hm hCells) θ w := by
    unfold landauWeightOfRate
    rw [dB_retainedBaseReblock]
    exact hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨r, D, hr, hD⟩ := h.exists_isLinearisingOn
    exact ⟨r, D, hr, isLinearisingOn_retainedBaseReblock_iff.mp hD⟩
  · intro r D hD A hr ha
    have hA := h.transform_le (isLinearisingOn_retainedBaseReblock_iff.mpr hD) hr ha
    unfold retainedNestedDirichletTransform at hA
    rw [retainedLinearisingHpi_retainedBaseReblock] at hA
    exact hA
  · intro r D hD A hr ha w hw μ
    exact h.fderiv_transpose_le (isLinearisingOn_retainedBaseReblock_iff.mpr hD) hr ha
      (hweight hw) μ
  · intro w hw K hK p
    have hp := h.liftTranspose_le (hweight hw) hK p
    rw [retainedLinearisingHpi_retainedBaseReblock] at hp
    exact hp

end Reblock

omit [NeZero N] in
/-- The box estimate in Core, `lem:base-setting`, gives first-order regularity with the
smallness required by `prop:linearising`. The extra one in the denominator allows `C = 0`. -/
private theorem exists_regWide_of_box_bound {Ω : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {C α c : ℝ}
    (hReg : S.toDomSeq.RegWide G S.mM U (C * α) (dirichletRegularSites S Ω) true)
    (hC : 0 ≤ C) (hα : 0 ≤ α) (hsmall : α ≤ c / ((S.L : ℝ) ^ S.mM * C + 1)) :
    ∃ α₀ : ℝ, 0 ≤ α₀ ∧ S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S Ω) ∧
      (S.L : ℝ) ^ S.mM * α₀ ≤ c := by
  refine ⟨C * α, mul_nonneg hC hα, hReg.of_two_true false, ?_⟩
  rw [← mul_assoc, mul_comm _ α]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hα).trans
    ((le_div_iff₀ (by positivity)).mp hsmall)

/-- Chart bounds on the reblocked sequence for a wide union of cells of the original
side `M a₀` (Supplement, `lem:chart-source`, `prop:core-minimisers`). The supported reference
at block exponent `m₁` fixes the constants before the field and domain are chosen. -/
theorem exists_linearisingTransposeBounds_supported_reblocked (mMin : ℕ) (R : SeqDom)
    (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (m₁ R₁ : ℕ) (ρ c θ a BT CD : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧
      0 < c ∧ 0 < θ ∧ 0 < a ∧ R.L * (3 * a) ≤ 1 / 32 ∧ 0 ≤ BT ∧ 0 ≤ CD ∧
    ∀ (S : SeqDom), S.L = R.L → ∀ hm : m₁ ≤ S.mM,
      ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ (Ω : Set (Tor (ellT S.L S.mT))), S.IsWide Ω →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
        Ω = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ (Z : Set (Site (SequenceAverages.N0 S))), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    LinearisingTransposeBounds (S := retainedBaseReblock S m₁ hm (retained_base_cells hm))
        hG Ω (retainedBaseGaugeExtension (S := S) Z U)
        (current (aC (retainedBaseReblock S m₁ hm (retained_base_cells hm)))
          hG (retainedBaseGaugeExtension (S := S) Z U)) θ a BT CD := by
  obtain ⟨P, m₁, R₁, ρ, c, cBox, BBox, θ, CQ, κRef, γb, CT₀, Bd, c₄, κ, κ', a₃', a₄, C₄, C₆,
    hmMin, hm₂, hR₁, -, -, hc, -, hBox, -, hθ, -, -, -, -, -, hBd, -, -, -, -, -, -, -, -, -, -,
    hRef⟩ := retained_critical_supported_reference_uniform R hG hGc hconn mMin (β := 1 / 2)
      (by norm_num) (by norm_num)
  obtain ⟨ϱ, c', a, BT, CD, hc', ha, haL, hBT, hCD, hBounds⟩ :=
    exists_linearisingTransposeBounds_of_divergenceOperatorsAt R hG hGc hconn hBd hθ
  let K := (R.L : ℝ) ^ m₁ * ((1 + (R₁ : ℝ) / 5) * BBox * (R.L : ℝ) ^ 3)
  have hK : 0 ≤ K := by
    unfold K
    positivity
  refine ⟨m₁, R₁, max ρ ϱ, min c (c' / (K + 1)), θ / 4, a, BT, CD, hmMin, hm₂, hR₁, by positivity,
    by positivity, ha, haL, hBT, hCD, ?_⟩
  intro S hSL hm hρ h16 h10 Ω hΩ hGrid Z hZ U α hα hαc hU hB
  obtain ⟨hR, hReg, -, hJ, -, -, -, hData⟩ :=
    hRef S hSL hm ((le_max_left _ _).trans hρ) h16 h10 Ω hΩ hGrid Z hZ U α hα
      (hαc.trans (min_le_left _ _)) hU hB
  obtain ⟨a₀, CP, CT, r₃, C₂, C₃, C_Q, C_Q', -, -, -, -, -, hOp, -⟩ := hData
  let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
  have hsep : ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    unfold T
    rw [retainedBaseReblock_R_mul_pow_mM]
    exact (le_max_right _ _).trans hρ
  obtain ⟨α₀, hα₀, hReg₀, hsmall⟩ := exists_regWide_of_box_bound (S := T) hReg
    (by positivity) hα (c := c') (by
      change α ≤ c' / ((S.L : ℝ) ^ m₁ * ((1 + (R₁ : ℝ) / 5) * BBox * (S.L : ℝ) ^ 3) + 1)
      rw [hSL]
      exact hαc.trans (min_le_right _ _))
  exact hBounds T hSL hm₂ (hSL ▸ hR₁.trans hR) hsep Ω hΩ _ α₀ hα₀
    (retained_plaquette_extension_gauge S Z U hU) hReg₀ hsmall _ hJ hOp

/-- **Uniform chart bounds for a field given near a support** (Supplement, `lem:chart-source`,
`prop:core-minimisers`, `cor:core-minimisers-support`). For any wide union of cells of side
`M₁ a₀` on the reblocked grid, the extension by the identity has bounds for the linearising
map and both transposes on the original sequence. The separation threshold is on `RM`. -/
theorem exists_linearisingTransposeBounds_supported (mMin : ℕ) (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (m₁ R₁ : ℕ) (ρ c θ a BT CD : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧
      0 < c ∧ 0 < θ ∧ 0 < a ∧ R.L * (3 * a) ≤ 1 / 32 ∧ 0 ≤ BT ∧ 0 ≤ CD ∧
    ∀ (S : SeqDom), S.L = R.L → ∀ hm : m₁ ≤ S.mM,
      ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ (Ω : Set (Tor (ellT S.L S.mT))), S.IsWide Ω →
      (∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lat (ellT S.L S.mT) (sM (retainedBaseReblock S m₁ hm (retained_base_cells hm)) 0) ∧
        Ω = ⋃ x ∈ C, cell (sM (retainedBaseReblock S m₁ hm (retained_base_cells hm)) 0) x) →
    ∀ (Z : Set (Site (SequenceAverages.N0 S))), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    LinearisingTransposeBounds (S := S) hG Ω (retainedBaseGaugeExtension (S := S) Z U)
      (current (aC S) hG (retainedBaseGaugeExtension (S := S) Z U)) θ a BT CD := by
  obtain ⟨m₁, R₁, ρ, c, θ, a, BT, CD, hmMin, hm₂, hR₁, hc, hθ, ha, haL, hBT, hCD, h⟩ :=
    exists_linearisingTransposeBounds_supported_reblocked mMin R hG hGc hconn
  refine ⟨m₁, R₁, ρ, c, θ, a, BT, CD, hmMin, hm₂, hR₁, hc, hθ, ha, haL, hBT, hCD, ?_⟩
  intro S hSL hm hρ h16 h10 Ω hΩ hGrid Z hZ U α hα hαc hU hB
  let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
  have hρ' : ρ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    unfold T
    rw [retainedBaseReblock_R_mul_pow_mM]
    exact hρ
  have hB' : RetainedBaseFieldBounds (S := T) hG Z U α := by
    unfold RetainedBaseFieldBounds T
    rw [toDomSeq_retainedBaseReblock]
    exact hB
  have hT := h T hSL le_rfl hρ' h16 h10 Ω hΩ hGrid Z hZ U α hα hαc hU hB'
  exact hT.of_retainedBaseReblock.of_retainedBaseReblock

/-- **A source through the chart on a support** (Supplement, `lem:chart-source` in the proof of
`cor:core-minimisers-support`). The Dirichlet domain is a wide union of cells of side `M₁ a₀`,
including the inner domain of Core, `def:support`, under the hypotheses of
`retained_support_inner_reblocked`. The chart uses the extension by the identity and the
pairings and weights of the original sequence. -/
theorem chart_source_supported (mMin : ℕ) (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ (m₁ R₁ : ℕ) (ρ c θ a C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧
      0 < c ∧ 0 < θ ∧ 0 < a ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = R.L → ∀ hm : m₁ ≤ S.mM,
      ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ (Ω : Set (Tor (ellT S.L S.mT))), S.IsWide Ω →
      (∃ X : Set (Tor (ellT S.L S.mT)),
        X ⊆ Lat (ellT S.L S.mT) (sM (retainedBaseReblock S m₁ hm (retained_base_cells hm)) 0) ∧
        Ω = ⋃ x ∈ X, cell (sM (retainedBaseReblock S m₁ hm (retained_base_cells hm)) 0) x) →
    ∀ (Z : Set (Site (SequenceAverages.N0 S))), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    HasChartSourceBounds (S := S) hG Ω (retainedBaseGaugeExtension (S := S) Z U) θ a C := by
  obtain ⟨m₁, R₁, ρ, c, θ, a, BT, CD, hmMin, hm₂, hR₁, hc, hθ, ha, haL, hBT, hCD, h⟩ :=
    exists_linearisingTransposeBounds_supported mMin R hG hGc hconn
  refine ⟨m₁, R₁, max ρ (8 * (R.L : ℝ) ^ 2), c, θ, a, chartSourceConstant N R.L θ a BT CD,
    hmMin, hm₂, hR₁, hc, hθ, ha, chartSourceConstant_nonneg _ _ ha.le hBT hCD, ?_⟩
  intro S hSL hm hρ h16 h10 Ω hΩ hGrid Z hZ U α hα hαc hU hB
  have hBounds := h S hSL hm ((le_max_left _ _).trans hρ) h16 h10 Ω hΩ hGrid Z hZ U α hα
    hαc hU hB
  rw [← hSL] at hρ haL ⊢
  exact hBounds.hasChartSourceBounds (retained_plaquette_extension_gauge S Z U hU) hθ.le
    ((le_max_right _ _).trans hρ) haL hBT hCD

end CoreLean.RetainedVariational
