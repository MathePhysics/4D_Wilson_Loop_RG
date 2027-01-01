module

public import CoreLean.WilsonLoop.Proof.FlatBackgroundRep
public import CoreLean.WilsonLoop.Proof.LocalisationNumbersShift
public import CoreLean.WilsonLoop.Proof.LocalisationRun
import CoreLean.StepTorusExist
import CoreLean.WilsonLoop.Core.StepSettingNumbers

/-!
# The moved pairs of the word of a step in the production neighbourhoods

The expansion of a word at the step `k` evaluates its factors at the moved pairs
`(e^{iη𝐇(s, B)}U, J)`, where `U` is the new background. For localisation numbers whose field
carries the shift bounds, and for a step whose background is that of a field of a term without
large-field regions of order `k + 1`, these pairs lie in the production neighbourhoods of all
members for `‖s‖ < e^{κ₁}`.

## Main statements

* `PreCouplingConstants.exists_eventually_mapsToProductionNbhds_of_shift_of_lieInput` removes the
  auxiliary pair parameters from `exists_eventually_mapsToProductionNbhds_of_flat`.
* `HistoryTests.StepIdentitySetting.norm_moveField_fibreStep_le` is the closed form of the bound
  of `B'(A)` on the domain of integration.
* `ParameterConstants.ChainRunSetting.norm_moveField_fibreStep_le_moveFieldBound` compares it with
  the number `b_k` of [WL].
* `PreCouplingConstants.exists_eventually_mapsToProductionNbhds_of_holdsWithShift` gives the field
  of the localisation expansion with the membership, for every small block field.
* `PreCouplingConstants.exists_eventually_mapsToProductionNbhds_fibreStep` is the case of the block
  fields `B'(A)` of the fluctuations in the domain of integration.

## Implementation notes

The identification of the background of the step with that of the field of the new term is a
hypothesis (expected from [WL] `prop:step-identity`). The field is chosen before the ensemble, the
constants of the run, the new term and the block field. The Hölder exponent of the class must be at
most `1 / 2`, that of the charts of the localisation expansion.

## References

* [WL] `eq:production-space`, `eq:localised-h-size`, `eq:expansion-condition`,
  `lem:word-expansion`, `lem:background-averages`, `app:constants`.
* Core `def:pair-space`, `thm:fluctuation-coordinates`, `thm:step-identity`.
-/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices RetainedGauge RetainedSmallField

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The bound of the block field -/

/-- On the domain of integration of Core `thm:step-identity`, `‖B'(A)‖_∞` is at most
`(7/6)(1 + 2L³C_ul)` times the radius of integration (Core, the proof of
`thm:fluctuation-coordinates`). -/
theorem HistoryTests.StepIdentitySetting.norm_moveField_fibreStep_le {C : CubeSystem} {r : ℝ}
    {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {σ : ℓ.StepChoice hk}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    {A : ℓ.regionUnitBonds σ.region → GaugeGroup.LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    ‖(T.fibreStep σ w Vout).moveField A‖ ≤
      7 / 6 * (1 + 2 * C.L ^ 3 * unitConst r C.L) * H.stepRadius O n := by
  have h := le_of_forall_gt fun _ hε ↦ T.norm_moveField_fibreStep_lt hw hε hA
  rwa [T.minimiserSetting.r_eq] at h

/-- At a chain run, `‖B'(A)‖_∞ ≤ b_k = 2c₀ r_y ϑ_k` on the domain of integration ([WL]
`sec:localisation-expansion`, "The domain of the factors"). -/
theorem ParameterConstants.ChainRunSetting.norm_moveField_fibreStep_le_moveFieldBound [NeZero L]
    {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc) {r : ℝ} {k e : ℕ}
    {ℓ : Label Z.setting.cubeSystem k} {hk : k < Z.setting.cubeSystem.k}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (T : Z.runData.c.historyTests.StepIdentitySetting O K hr hG e ℓ hk) {σ : ℓ.StepChoice hk}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    {A : ℓ.regionUnitBonds σ.region →
      GaugeGroup.LieSpace Z.runData.c.historyTests.cubeTest.hG}
    (hA : A ∈ fluctDomain Z.runData.c.historyTests.cubeTest.hG T.g
      (Z.runData.c.historyTests.stepRadius O k)) :
    ‖(T.fibreStep σ w Vout).moveField A‖ ≤ Z.moveFieldBound r k := by
  have h := T.norm_moveField_fibreStep_le hw hA
  rw [TubeSetting.cubeSystem_L] at h
  have hc := (unitConst_pos hr.pos (NeZero.pos L)).le
  have ha := Z.runData.c.historyTests.stepRadius_nonneg O k
  have hca : 0 ≤ (1 + 2 * L ^ 3 * unitConst r L) * Z.runData.c.historyTests.stepRadius O k := by
    positivity
  rw [moveFieldBound]
  linarith

variable [NeZero L] [ConnectedSpace G.carrier]

namespace PreCouplingConstants

/-! ### Without the auxiliary pair parameters -/

/-- The moved pairs over a new flat background lie in the production neighbourhoods of all members
for `‖s‖ < R` ([WL] `lem:word-expansion`, `eq:production-space`), as in
`exists_eventually_mapsToProductionNbhds_of_flat`, with no parameters of the spaces of pairs in the
statement: suitable ones exist for `49 ≤ L` beyond a block exponent `m₀`.

The identity relating the shift to the localised field, its values in `𝔤^c` and its five bounds are
assumed here (expected from [WL] `eq:localised-h-bound`, `eq:localised-h-size`). -/
theorem exists_eventually_mapsToProductionNbhds_of_shift_of_lieInput.{u, v} (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ}
    (c₀ : DressedLoopConstants Λ) (CH r : ℝ),
    C.toConstructionExponents.IsStageZero → m₀ ≤ C.m →
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (z : Z.TermField), z.term.label.NoLargeFields → ∀ (k : ℕ) (hk : k ≤ Z.k), z.n = k + 1 →
      ∀ {m : ℕ} [NeZero m] {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq κ]
      (γ : κ → List (Bond Z.scales.size)) (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ hk))
      (hG : G.LieInput) (H : LocalisationField G Z.scales.size m ι)
      (B : Form1 N m) (R : ℝ) (η : ℂ) (A : (ι → ℂ) → Form1 N Z.scales.size),
      (∀ s ∈ Metric.ball 0 R, (Z.scales.spacing 0 : ℂ) • A s = η • H s B ∧
        (∀ μ x, A s μ x ∈ G.lieC) ∧ IsShiftOfSize Z.scales
          (z.term.backgroundField z.y).toConfig Finset.univ k c.βd
          (Z.localisedFieldBound CH r k) (A s) 0) →
      H.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
        (Z.scales.spacing 0) hG η (z.term.backgroundField z.y) B R := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  case neg =>
    exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ ↦ .of_forall fun _ _ Z ↦
      (hR ⟨Z.setting.cubeSystem.seqDom, Z.setting.cubeSystem_L⟩).elim⟩
  obtain ⟨R₀, rfl⟩ := hR
  obtain ⟨P₀, hβb, hP₀, -⟩ := exists_good_gridGood (G := G) R₀ one_half_pos one_half_lt_one
  obtain ⟨ν, -, -, -, -, -, hϱ, hν⟩ := WalkFamilies.exists_settingNumbers R₀.three_le_L P₀
    (by have := hP₀.2.2.1; omega) (1 / 2) one_half_pos hβb.ge 0 0 1 one_pos
  obtain ⟨A₀, -, -, hlayer, -⟩ := hν 1 1 le_rfl (by norm_num)
  obtain ⟨m₀, h⟩ := exists_eventually_mapsToProductionNbhds_of_flat.{u, v} (G := G) (L := R₀.L)
    (by omega)
  refine ⟨max m₀ A₀.blockThreshold, fun C P eMc O Hc Λ c₀ CH r hC hm ↦ ?_⟩
  have hM : A₀.blockThreshold ≤ R₀.L ^ C.m :=
    ((le_max_right _ _).trans hm).trans (Nat.lt_pow_self (by omega)).le
  filter_upwards [h C P eMc O Hc c₀ CH r hC ((le_max_left _ _).trans hm) P₀ hP₀ A₀.Br]
    with g hg₀ hg Z j E c hc z hz k hk hn m _ ι κ _ _ γ 𝔅 hG H B R η A hA
  obtain ⟨Q, hQ, hβd, hBr⟩ := exists_pairSpaceParams_βd (N := N) (C := Z.setting.cubeSystem)
    Z.setting.cubeSystem_L.symm hP₀ A₀ (hlayer ▸ hϱ) hL hM c.βd c.βd_pos c.βd_lt_one
  exact hg₀ hg Z j E c hc z hz k hk hn γ 𝔅 Q H B R η A hQ hBr hβd hA

/-! ### At the localisation numbers -/

/-- **The moved pairs of the word of a step lie in the production neighbourhoods** ([WL]
`lem:word-expansion`, `eq:production-space`). Fix localisation numbers `LP` with the shift bounds
of `eq:localised-h-size`, the rate `κ₁` and the class constants `c₀` with `β_d ≤ 1 / 2`. For small
`g`, every step `S` of order `k` in the setting of the localisation expansion has a field `F` of
this expansion such that, for every block field `B` with values in `𝔤^c`, `‖B‖` below the radius of
`F` and `‖B‖ ≤ b_k`, the moved pairs over the background of `S` lie in the production
neighbourhoods of all members for `‖s‖ < e^{κ₁}`.

The background of `S` is assumed here to be that of a field of a term without large-field regions
of order `k + 1` of the run (expected from [WL] `prop:step-identity`). The threshold on `g` does
not depend on the other numbers of the step, on the ensemble or on the run constants beyond `c₀`,
and the same `F` serves for all of them. -/
theorem exists_eventually_mapsToProductionNbhds_of_holdsWithShift.{v} (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ}
    (c₀ : DressedLoopConstants Λ) {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (LP : LocalisationNumbers G r L) (κ₁ : ℝ),
    LP.HoldsWithShift hr hG → c₀.βd ≤ 1 / 2 →
    C.toConstructionExponents.IsStageZero → m₀ ≤ C.m →
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (K : MinimiserConstants G r L) (e : ℕ) {T : HistoryTests Z.setting.cubeSystem G} {k : ℕ}
      {ℓ : Label Z.setting.cubeSystem k} {hk : k < Z.setting.cubeSystem.k} {σ : ℓ.StepChoice hk}
      (S : T.BoundaryChangeStep K.eM₁ K.R₂ σ) {ε₁ : ℝ},
      S.IsLocalisationSetting K hr hG e (LP.data K e) (LP.threshold K e) κ₁ ε₁ →
      ∃ F, S.IsLocalisationField (Real.exp κ₁) (LP.fieldRadius κ₁) (LP.moveRadius K κ₁)
          (LP.fieldConst κ₁) F ∧
        ∀ (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
          (c : DressedRunConstants Λ C.A₁ C.p₀), c.toDressedLoopConstants = c₀ →
        ∀ z : Z.TermField, z.term.label.NoLargeFields → z.n = k + 1 →
          S.background = z.term.backgroundField z.y →
        ∀ {κ : Type v} [DecidableEq κ] (γ : κ → List (Bond Z.scales.size))
          (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ hk.le))
          (B : Form1 N (Z.setting.cubeSystem.cellNum k)), ‖B‖ < LP.fieldRadius κ₁ →
          (∀ μ x, B μ x ∈ G.lieC) → ‖B‖ ≤ Z.moveFieldBound r k →
          F.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
            (Z.scales.spacing 0) hG ((L : ℂ) ^ k)⁻¹ S.background B (Real.exp κ₁) := by
  obtain ⟨m₀, h⟩ :=
    exists_eventually_mapsToProductionNbhds_of_shift_of_lieInput.{0, v} (G := G) hL
  refine ⟨m₀, fun C P eMc O Hc Λ c₀ r hr hG LP κ₁ hLP hβ hC hm ↦ ?_⟩
  filter_upwards [h C P eMc O Hc c₀ (LP.fieldConst κ₁) r hC hm]
    with g hg₀ hg Z K e T k ℓ hk σ S ε₁ hS
  obtain ⟨F, hF, hshift⟩ := hLP.exists_shift hS hβ
  refine ⟨F, hF, fun j E c hc z hz hn hbase κ _ γ 𝔅 B hB hBG hb ↦ ?_⟩
  obtain ⟨A, hA⟩ := hshift B hB hBG _ hb
  subst hc
  rw [hbase] at hA ⊢
  exact hg₀ hg Z j E c rfl z hz k hk.le hn γ 𝔅 hG F B _ _ A hA

/-- **The moved pairs of the fluctuations of a step lie in the production neighbourhoods** ([WL]
`lem:word-expansion`, "For real fluctuation fields in the support of the test functions"). At the
fibres of Core `thm:step-identity` for the tests of the run, the block field `B'(A)` of every
fluctuation `A` of the domain of integration satisfies the conditions on `B` in
`exists_eventually_mapsToProductionNbhds_of_holdsWithShift` for small `g`.

The background of the fibre is assumed here to be that of a field of a term without large-field
regions of order `k + 1` of the run (expected from [WL] `prop:step-identity`). -/
theorem exists_eventually_mapsToProductionNbhds_fibreStep.{v} (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ}
    (c₀ : DressedLoopConstants Λ) {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (LP : LocalisationNumbers G r L) (κ₁ : ℝ),
    LP.HoldsWithShift hr hG → c₀.βd ≤ 1 / 2 →
    C.toConstructionExponents.IsStageZero → m₀ ≤ C.m →
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (K : MinimiserConstants G r L) (e : ℕ) {k : ℕ} {ℓ : Label Z.setting.cubeSystem k}
      {hk : k < Z.setting.cubeSystem.k}
      (T : Z.runData.c.historyTests.StepIdentitySetting O K hr hG e ℓ hk) {σ : ℓ.StepChoice hk}
      {Vout : ℓ.stepOutBonds σ.region → G.carrier}
      {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier},
      w ∈ T.regularSet σ.region Vout → ∀ {ε₁ : ℝ},
      (T.fibreStep σ w Vout).IsLocalisationSetting K hr hG e (LP.data K e) (LP.threshold K e)
        κ₁ ε₁ →
      ∃ F, (T.fibreStep σ w Vout).IsLocalisationField (Real.exp κ₁) (LP.fieldRadius κ₁)
          (LP.moveRadius K κ₁) (LP.fieldConst κ₁) F ∧
        ∀ (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
          (c : DressedRunConstants Λ C.A₁ C.p₀), c.toDressedLoopConstants = c₀ →
        ∀ z : Z.TermField, z.term.label.NoLargeFields → z.n = k + 1 →
          (T.fibreStep σ w Vout).background = z.term.backgroundField z.y →
        ∀ {κ : Type v} [DecidableEq κ] (γ : κ → List (Bond Z.scales.size))
          (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ hk.le)),
        ∀ A ∈ fluctDomain Z.runData.c.historyTests.cubeTest.hG T.g
            (Z.runData.c.historyTests.stepRadius O k),
          F.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
            (Z.scales.spacing 0) hG ((L : ℂ) ^ k)⁻¹ (T.fibreStep σ w Vout).background
            ((T.fibreStep σ w Vout).moveField A) (Real.exp κ₁) := by
  obtain ⟨m₀, h⟩ := exists_eventually_mapsToProductionNbhds_of_holdsWithShift.{v} (G := G) hL
  refine ⟨m₀, fun C P eMc O Hc Λ c₀ r hr hG LP κ₁ hLP hβ hC hm ↦ ?_⟩
  filter_upwards [h C P eMc O Hc c₀ LP κ₁ hLP hβ hC hm,
    C.eventually_stepRadius_lt (G := G) (r := r) O (LP.fieldRadius κ₁)
      (mul_pos LP.c₁₂_pos (Real.exp_pos _))]
    with g hg₀ hsmall hg Z K e k ℓ hk T σ Vout w hw ε₁ hS
  obtain ⟨F, hF, hmaps⟩ := hg₀ hg Z K e _ hS
  exact ⟨F, hF, fun j E c hc z hz hn hbase κ _ γ 𝔅 A hA ↦ hmaps j E c hc z hz hn hbase γ 𝔅 _
    ((T.norm_moveField_fibreStep_le hw hA).trans_lt (hsmall hg Z.setting _ Z.isRunData k))
    (fun μ x ↦ GaugeGroup.lie_subset_lieC ((T.fibreStep σ w Vout).moveField_mem_lie A μ x))
    (Z.norm_moveField_fibreStep_le_moveFieldBound T hw hA)⟩

end PreCouplingConstants

end CoreLean.WilsonLoop
