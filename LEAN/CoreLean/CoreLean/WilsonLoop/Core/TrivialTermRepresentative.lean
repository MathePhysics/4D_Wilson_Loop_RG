module

public import CoreLean.WilsonLoop.Core.RIntegratedTop
public import CoreLean.WilsonLoop.Core.StepTermAEEq
public import CoreLean.WilsonLoop.Core.TrivialStepTermContinuity

/-!
# Representatives of the trivial terms continuous on a region

The value at the trivial field of the part of a density with the label of `ℓ₀` ([WL]
`eq:flat-value-ratio`; Supplement `S-prop:flat-values`) is the value of a density with respect to
the Haar measure.  The integrand of a term determines it through a representative continuous there
(`Density.hasLabelValue_top`).  This file carries such representatives through the construction: a
term has one on a set `U` of block fields when its integrand is almost everywhere a function of the
block field which is continuous at every field of `U`.

The step integrates the old term over the fluctuations of the fibre of the new block field, which is
a null set, so that a representative of the old integrand does not enter the new term by itself.
The step of the term with the representative as integrand does, and its new integrand is almost
everywhere the new integrand of the term (`CoreTerm.integrand_newStepTerm_withIntegrand_ae_eq`); it
is continuous on the region which the fluctuations reach
(`CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`).

## Main definitions

* `ExpansionTerm.HasContinuousRepresentativeOn t U`: the integrand of `t` is almost everywhere a
  Borel function of the block field, continuous at every field of `U`.

## Main statements

* `ExpansionTerm.HasContinuousRepresentativeOn.of_isBigO`: extend across zeros of a soft test.
* `DensityTerm.hasContinuousRepresentativeOn_iff`: for a term without large fields, in its block
  coordinate.
* `CoreTerm.hasContinuousRepresentativeOn_mulFactor_newStepTerm_univ`,
  `Density.hasContinuousRepresentativeOn_term_mulFactor_step`: the step carries representatives of
  the terms with the label of `ℓ₀` to the region which its fluctuations reach.
* `Density.hasContinuousRepresentativeOn_term_initial`: the term of `ϱ₀` is continuous.
* `Density.hasContinuousRepresentativeOn_term_rCoreMeanOn`: the `𝐑`-operation carries them on the
  same region for the terms which it forms from terms with the label of `ℓ₀`.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Supplement `S-prop:flat-values`; Core
  `def:density`(iv), `lem:step-term`, `def:step-operation`, `def:r-operation`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-! ### Terms with a continuous representative -/

/-- **The integrand of a term is almost everywhere a function of the block field continuous on a
region** (Supplement `S-prop:flat-values`: "the density, with respect to the Haar measure of `V_j`"
of the part with the label of `ℓ₀`): there is a Borel function `g` of the block field, continuous at
every field of `U`, such that the integrand is `g` at the block field, almost everywhere for the
measure of the fields of the term. -/
def ExpansionTerm.HasContinuousRepresentativeOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (t : ExpansionTerm X) (U : Set X) : Prop :=
  ∃ g : X → ℂ, Measurable g ∧ t.integrand =ᵐ[t.measure] g ∘ t.toBlock ∧
    ∀ W ∈ U, ContinuousAt g W

variable [CompactSpace G.carrier]

/-- **A continuous representative of a term without large fields, in its block coordinate**
(`DensityTerm.blockEquiv`, which carries the measure of the term to the Haar measure). -/
theorem DensityTerm.hasContinuousRepresentativeOn_iff {n : ℕ} (t : DensityTerm C G n)
    (h : t.label.Z n = ∅) (hf : Nonempty t.ComponentForm) (U : Set (GField G (C.cellNum n))) :
    t.HasContinuousRepresentativeOn U ↔ ∃ g : GField G (C.cellNum n) → ℂ, Measurable g ∧
      (fun V ↦ t.integrand ((t.blockEquiv h hf).symm V)) =ᵐ[haarField G _] g ∧
        ∀ W ∈ U, ContinuousAt g W := by
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have hμ := t.measurePreserving_blockEquiv h hf
  refine ⟨fun hae ↦ ?_, fun hae ↦ ?_⟩
  · filter_upwards [hμ.symm.quasiMeasurePreserving.ae hae] with V hV
    rw [hV, Function.comp_apply, toBlock_blockEquiv_symm]
  · filter_upwards [hμ.quasiMeasurePreserving.ae hae] with x hx
    rwa [MeasurableEquiv.symm_apply_apply, coe_blockEquiv] at hx

/-- A term without large fields whose integrand is continuous on a region in its block coordinate is
its own continuous representative there. -/
theorem DensityTerm.hasContinuousRepresentativeOn_of_continuousAt {n : ℕ} (t : DensityTerm C G n)
    (h : t.label.Z n = ∅) (hf : Nonempty t.ComponentForm) {U : Set (GField G (C.cellNum n))}
    (hc : ∀ W ∈ U, ContinuousAt (fun V ↦ t.integrand ((t.blockEquiv h hf).symm V)) W) :
    t.HasContinuousRepresentativeOn U :=
  (t.hasContinuousRepresentativeOn_iff h hf U).2
    ⟨_, t.measurable_integrand.comp (MeasurableEquiv.measurable _), .rfl, hc⟩

/-- The complex numbers have a continuous retraction to the ball of radius `M > 0`. -/
private theorem exists_continuous_retraction_closedBall {M : ℝ} (hM : 0 < M) :
    ∃ ρ : ℂ → ℂ, Continuous ρ ∧ (∀ z, ‖ρ z‖ ≤ M) ∧ ∀ z, ‖z‖ ≤ M → ρ z = z := by
  have h0 (z : ℂ) : 0 < max M ‖z‖ := hM.trans_le (le_max_left _ _)
  refine ⟨fun z ↦ (M / max M ‖z‖) • z, ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · exact (continuous_const.div (continuous_const.max continuous_norm) fun z ↦ (h0 z).ne').smul
      continuous_id
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le (h0 z).le), div_mul_eq_mul_div,
      div_le_iff₀ (h0 z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM.le
  · dsimp only
    rw [max_eq_left hz, div_self hM.ne', one_smul]

open Asymptotics in
/-- **Extend continuity across the zeros of a soft test** (Supplement `S-prop:flat-values`,
Core `def:r-operation`). Divide the representative by the test, retract to a fixed ball and
multiply back. The bound at every field of the term preserves the representative almost
everywhere, and the bound at every block field gives continuity at zeros of the test. -/
theorem ExpansionTerm.HasContinuousRepresentativeOn.of_isBigO {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {t : ExpansionTerm X} {U : Set X} {χ : X → ℝ}
    (hχ : Continuous χ) (hO : t.integrand =O[⊤] fun z ↦ χ (t.toBlock z))
    (h : t.HasContinuousRepresentativeOn (U ∩ {V | χ V ≠ 0})) :
    t.HasContinuousRepresentativeOn U := by
  obtain ⟨g, hg, he, hc⟩ := h
  obtain ⟨M, hM, hbound⟩ := hO.exists_pos
  obtain ⟨ρ, hρ, hρM, hfix⟩ := exists_continuous_retraction_closedBall hM
  refine ⟨fun V ↦ χ V • ρ ((χ V)⁻¹ • g V),
    hχ.measurable.smul (hρ.measurable.comp (hχ.measurable.inv.smul hg)), ?_, fun V hV ↦ ?_⟩
  · filter_upwards [he] with z hz
    have hb := isBigOWith_top.mp hbound z
    simp only [hz, Function.comp_apply] at hb ⊢
    by_cases h₀ : χ (t.toBlock z) = 0
    · simpa [h₀] using hb
    rw [hfix, smul_inv_smul₀ h₀]
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr h₀), mul_comm]
    exact hb
  · by_cases h₀ : χ V = 0
    · unfold ContinuousAt
      simp only [h₀, zero_smul]
      apply squeeze_zero_norm (a := fun W ↦ ‖χ W‖ * M)
      · exact fun W ↦ (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hρM _) (norm_nonneg _))
      · simpa [h₀] using (hχ.norm.continuousAt (x := V)).tendsto.mul_const M
    exact hχ.continuousAt.smul (hρ.continuousAt.comp
      ((hχ.continuousAt.inv₀ h₀).smul (hc V ⟨hV, h₀⟩)))

/-! ### The step -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {t' : ℝ≥0∞}

/-- **A continuous representative as the integrand which a step reads** (Core, `def:density`(iv),
the proof of `lem:step-term`, "The integrand as a function of `V_n`"): if `Φ` of a term
(`reducedIntegrand`) is bounded and the integrand has a representative continuous on `U`, there is
a Borel function `g` of the block field with `g/χ_n(Ω_n)` bounded and almost everywhere equal to
`Φ`, which is where `χ_n(Ω_n) = 1` a function `Ψ` continuous on `U`.  With `M` the bound of `Φ`,
`Ψ` is the retraction of the representative to the ball of radius `M`, and `g` is `Ψ` where
`‖Ψ‖ ≤ M χ_n(Ω_n)` and `0` elsewhere. -/
private theorem exists_reducedIntegrand_ae_eq_div (hb : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M)
    {U : Set (GField G (C.cellNum n))} (h : t.HasContinuousRepresentativeOn U) :
    ∃ g Ψ : GField G (C.cellNum n) → ℂ, Measurable g ∧
      (∃ M, ∀ V, ‖g V / (c.historyTests.labelTest t.label V : ℂ)‖ ≤ M) ∧
      (∀ V, c.historyTests.labelTest t.label V = 1 → g V = Ψ V) ∧
      (∀ W ∈ U, ContinuousAt Ψ W) ∧
      ∀ᵐ x ∂t.measure, g (t.toBlock x) / (c.historyTests.labelTest t.label (t.toBlock x) : ℂ) =
        t.reducedIntegrand c x := by
  obtain ⟨M₀, hM₀⟩ := hb
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 < M ∧ ∀ x, ‖t.reducedIntegrand c x‖ ≤ M :=
    ⟨max M₀ 1, lt_max_of_lt_right one_pos, fun x ↦ (hM₀ x).trans (le_max_left _ _)⟩
  obtain ⟨g, hgm, hae, hc⟩ := h
  obtain ⟨ρ, hρ, hρM, hρe⟩ := exists_continuous_retraction_closedBall hM0
  have hχ (V : GField G (C.cellNum n)) := c.historyTests.labelTest_mem_Icc t.label V
  have hmem {V : GField G (C.cellNum n)}
      (hV : V ∈ {V | ‖ρ (g V)‖ ≤ M * c.historyTests.labelTest t.label V}) :
      {V | ‖ρ (g V)‖ ≤ M * c.historyTests.labelTest t.label V}.indicator (fun V ↦ ρ (g V)) V =
        ρ (g V) := Set.indicator_of_mem hV _
  refine ⟨{V | ‖ρ (g V)‖ ≤ M * c.historyTests.labelTest t.label V}.indicator fun V ↦ ρ (g V),
    fun V ↦ ρ (g V), (hρ.measurable.comp hgm).indicator (measurableSet_le
      (hρ.measurable.comp hgm).norm ((c.historyTests.measurable_labelTest t.label).const_mul M)),
    ⟨M, fun V ↦ ?_⟩, fun V hV ↦ hmem (by rw [Set.mem_ofPred, hV, mul_one]; exact hρM _),
    fun W hW ↦ hρ.continuousAt.comp (hc W hW), ?_⟩
  · rcases (hχ V).1.eq_or_lt with h0 | h0
    · rw [← h0, Complex.ofReal_zero, div_zero, norm_zero]
      exact hM0.le
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0]
    by_cases hV : V ∈ {V | ‖ρ (g V)‖ ≤ M * c.historyTests.labelTest t.label V}
    · rw [hmem hV]
      exact hV
    · rw [Set.indicator_of_notMem hV, norm_zero]
      positivity
  · filter_upwards [hae] with x hx
    have hx' : t.integrand x = g (t.toBlock x) := hx
    rw [reducedIntegrand, testFunction]
    rcases (hχ (t.toBlock x)).1.eq_or_lt with h0 | h0
    · rw [← h0, Complex.ofReal_zero, div_zero, div_zero]
    have hb : ‖g (t.toBlock x)‖ ≤ M * c.historyTests.labelTest t.label (t.toBlock x) := by
      have := hM x
      rwa [reducedIntegrand, testFunction, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
        div_le_iff₀ h0, hx'] at this
    have hρg := hρe _ (hb.trans (mul_le_of_le_one_right hM0.le (hχ _).2))
    rw [hx', hmem (by rwa [Set.mem_ofPred, hρg]), hρg]

/-- **The step of a term without large fields whose integrand is continuous on a region where
`χ_n(Ω_n) = 1`** (`continuousAt_integrand_mulFactor_newStepTerm_univ`), as a representative. -/
private theorem hasContinuousRepresentativeOn_newStepTerm_univ_of_eq (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) {U : Set (GField G (C.cellNum n))}
    {Ψ : GField G (C.cellNum n) → ℂ} (hΨ : ∀ V, c.historyTests.labelTest t.label V = 1 →
      t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V) = Ψ V)
    (hc : ∀ W ∈ U, ContinuousAt Ψ W) (a : ℝ) (φ : f.Fields)
    {U' : Set (GField G (C.cellNum (n + 1)))}
    (hU' : U' ⊆ (T.componentFibre hT f φ).fibreReach (Label.univRegion hΛ) U) :
    ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).HasContinuousRepresentativeOn U' := by
  have hf : Nonempty ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).ComponentForm :=
    (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ).map fun f ↦ f.mulIntegrand _ _
  exact DensityTerm.hasContinuousRepresentativeOn_of_continuousAt
    ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor a).toDensityTerm
    (Z_newStepTerm_univ c f T hT t' hΛ) hf fun W hW ↦
      continuousAt_integrand_mulFactor_newStepTerm_univ hΛ hF hΨ hc a φ (hU' hW) hf

/-- **The step carries a continuous representative of a term without large fields to the region
which its fluctuations reach** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`;
[WL] `sec:reference-gas`; Supplement `S-prop:flat-values`): if the integrand of a term without large
fields has a representative continuous on `U`, then the new term of `(𝕋, ∅, 𝕋)`, times the factor
`F` of a history with any coefficient `a` (`mulFactor`), has one continuous on every set of block
fields in `fibreReach (𝕋) U`, under the hypotheses with which the step carries a factor
(`StepFactorHyp`) and for a threshold `t' ≤ ϑ_n`.

The representative is made the integrand of a term which satisfies the hypotheses of the step
(`exists_reducedIntegrand_ae_eq_div`).  The new integrand of that term is continuous on the region
(`continuousAt_integrand_mulFactor_newStepTerm_univ`), and it is almost everywhere the new integrand
of `t` (`integrand_newStepTerm_withIntegrand_ae_eq`). -/
theorem hasContinuousRepresentativeOn_mulFactor_newStepTerm_univ (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) (ht' : t' ≤ c.historyTests.ϑ n)
    {U : Set (GField G (C.cellNum n))} (h : t.HasContinuousRepresentativeOn U) (a : ℝ)
    (φ : f.Fields) {U' : Set (GField G (C.cellNum (n + 1)))}
    (hU' : U' ⊆ (T.componentFibre hT f φ).fibreReach (Label.univRegion hΛ) U) :
    ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).HasContinuousRepresentativeOn U' := by
  obtain ⟨g, Ψ, hgm, hgb, hgΨ, hΨ, hred⟩ := exists_reducedIntegrand_ae_eq_div hF.bounded h
  have hm : Measurable fun x ↦ g (t.toBlock x) := hgm.comp t.measurable_toBlock
  have hF₁ : (t.withIntegrand _ hm).StepFactorHyp c T :=
    hF.withIntegrand hm (hgb.imp fun _ hM x ↦ hM _)
  have hnew := integrand_newStepTerm_withIntegrand_ae_eq (f := f) hm hF hF₁ hT
    (Label.univRegion hΛ) (empty_subset _) ht' univ hred
  -- the new term of the term with this integrand is continuous on the region
  obtain ⟨g', hg'm, hae', hc'⟩ := hasContinuousRepresentativeOn_newStepTerm_univ_of_eq
    (t := t.withIntegrand _ hm) (f := f.withIntegrand hm) (hT := hT) (t' := t') hΛ hF₁
    (fun V hV ↦ (congrArg g (DensityTerm.toBlock_blockEquiv_symm
      (t := (t.withIntegrand _ hm).toDensityTerm) _ _ V)).trans (hgΨ V hV)) hΨ a φ hU'
  refine ⟨g', hg'm, ?_, hc'⟩
  refine Filter.Eventually.mp hnew (Filter.Eventually.mono hae' fun y hy hy' ↦ ?_)
  exact (congrArg (· * (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).historyFactor a y)
    hy'.symm).trans hy

end CoreTerm

namespace Density

variable [NeZero N] {n : ℕ} {ϱ : Density C G n}

/-- **The step carries the continuous representatives of the terms with the label of `ℓ₀`** (Core,
`lem:step-term`, `thm:step-density`; [WL] `sec:reference-gas`; Supplement `S-prop:flat-values`): if
every term of `ϱ` with the label of `ℓ₀` has a representative continuous on `U`, every term of
`F T ϱ` with that label has one continuous on every set `U'` of block fields which the steps of
these terms carry to `U` (`StepIdentitySetting.fibreReach`).  A term of `T ϱ` has the label of `ℓ₀`
exactly when it is the new term of `(𝕋, ∅, 𝕋)` of a term with that label
(`label_term_step_eq_top_iff`, `Label.newΛ_eq_univ_iff`). -/
theorem hasContinuousRepresentativeOn_term_mulFactor_step {c : DensityConstants C G} {hk : n < C.k}
    (σ : ϱ.StepData c hk) (a : ℝ) (hF : ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i))
    {U : Set (GField G (C.cellNum n))} {U' : Set (GField G (C.cellNum (n + 1)))}
    (hU' : ∀ (i : ϱ.Index) (h : (ϱ.term i).label = Label.top C n hk.le)
      (φ : (σ.componentForm i).Fields), U' ⊆ ((σ.setting i).componentFibre
        (σ.hasReferenceFamilies i) (σ.componentForm i) φ).fibreReach
          (Label.univRegion (Label.noLargeFields_iff_eq_top.2 h)) U)
    (h : ∀ i, (ϱ.term i).label = Label.top C n hk.le →
      (ϱ.term i).HasContinuousRepresentativeOn U)
    (p : ((ϱ.step σ).mulFactor a).Index)
    (hp : (((ϱ.step σ).mulFactor a).term p).label = Label.top C (n + 1) hk) :
    (((ϱ.step σ).mulFactor a).term p).HasContinuousRepresentativeOn U' := by
  obtain ⟨i, q⟩ := p
  obtain ⟨hi, hq⟩ := (ϱ.label_term_step_eq_top_iff σ i q).1 hp
  have hΛ := Label.noLargeFields_iff_eq_top.2 hi
  obtain rfl := (Label.newΛ_eq_univ_iff hΛ).1 hq
  have φ : (σ.componentForm i).Fields := fun X ↦
    (Label.isEmpty_largeComponents_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi)).elim X
  exact CoreTerm.hasContinuousRepresentativeOn_mulFactor_newStepTerm_univ hΛ (hF i)
    σ.threshold_le (h i hi) a φ (hU' i hi φ)

omit [NeZero N] in
/-- **The term of `ϱ₀ = e^{-A/g₀²}` is continuous everywhere** ([WL] `sec:reference-gas` at the
order `0`): its block field is its field, and `e^{-A/g₀²}` is continuous. -/
theorem hasContinuousRepresentativeOn_term_initial (g : ℕ → ℝ)
    (i : (initial (C := C) (G := G) g).Index) (U : Set (GField G (C.cellNum 0))) :
    ((initial (C := C) (G := G) g).term i).HasContinuousRepresentativeOn U :=
  ⟨initialWeight (g 0), (continuous_initialWeight _).measurable, .rfl,
    fun _ _ ↦ (continuous_initialWeight _).continuousAt⟩

/-! ### The `𝐑`-operation without treated components -/

/-- **The operation keeps the continuous representatives of the terms with the label of `ℓ₀`**
(Core, `def:r-operation`; [WL] `sec:reference-gas`): a new term which the operation forms from a
term of `ϱ` with the label of `ℓ₀` is the old one times the weight of the orientations in the block
coordinate, since the operation may treat none of its components
(`integrand_rCoreMeanOn_blockEquiv_symm`). -/
theorem hasContinuousRepresentativeOn_term_rCoreMeanOn {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
    (S : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) {hn : n ≤ C.k}
    (hS : ∀ i, S i ⊆ (ϱ.term i).label.smallOldComponents P.toOperationParams)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    (hg : Nonempty ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).ComponentForm)
    (hp : (ϱ.term p.1).label = Label.top C n hn) {U : Set (GField G (C.cellNum n))}
    (h : (ϱ.term p.1).HasContinuousRepresentativeOn U) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).HasContinuousRepresentativeOn U := by
  obtain ⟨i, r, ρ⟩ := p
  have hS₀ : S i = ∅ := subset_empty.1 <|
    Label.smallOldComponents_eq_empty_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hp) ▸ hS i
  obtain ⟨g, hgm, hae, hc⟩ := (DensityTerm.hasContinuousRepresentativeOn_iff _
    (Label.Z_eq_empty_of_eq_top hp) ⟨F i⟩ U).1 h
  refine (DensityTerm.hasContinuousRepresentativeOn_iff _ (Label.Z_eq_empty_of_eq_top
    (label_term_rCoreMeanOn_of_eq_top D S hL 𝔫 s c 𝔱 hp r ρ)) hg U).2
      ⟨_, hgm.mul_const ((ϱ.term i).label.orientationWeight (S i) : ℂ), ?_,
        fun W hW ↦ (hc W hW).mul continuousAt_const⟩
  filter_upwards [hae] with V hV
  rw [integrand_rCoreMeanOn_blockEquiv_symm D S hL 𝔫 s c 𝔱 hp hS₀ r ρ hg V, hV]

end Density

end WilsonLoop

end CoreLean
