module

public import CoreLean.WilsonLoop.Core.TrivialStepFactorContinuity

/-!
# The new term of the trivial term is continuous on a region

The value of the trivial term at the trivial field ([WL] `sec:reference-gas`,
`eq:flat-value-ratio`) is read through the continuity of its integrand there.  The step of a term
without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`) has one new term with `Λ_{n+1} = 𝕋`, that of `(𝕋, ∅, 𝕋)`
(`Core/TrivialStepTerm.lean`).  Its continuity is carried on a region
(`HistoryTests.StepIdentitySetting.fibreReach`, `Core/TrivialStepContinuity.lean`) rather than at
the trivial field alone: the step integrates the old term over the fluctuations of the fibre of the
new block field, which leave every small neighbourhood of the trivial field.  The Core states the
value of the new term at the trivial field only.

## Main statements

* `CoreTerm.integrand_newStepTerm_univ_eventuallyEq_zero`: off the closure of `𝒲` the new term of
  `(𝕋, ∅, 𝕋)` vanishes near the block field.
* `CoreTerm.data_newStepTerm_univ_blockEquiv_symm_succ`, `CoreTerm.data_newStepTerm_univ_of_le`:
  the data of the new term of `(𝕋, ∅, 𝕋)` are its block field on the top layer and fixed below.
* `CoreTerm.continuousAt_integrand_newStepTerm_univ_of_mem_interior`: in the interior of
  `𝒲` the new term is continuous.
* `CoreTerm.continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet`: on `𝒲` the factor `F`
  of a history of the new term is continuous.
* `CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`,
  `Density.continuousAt_integrand_term_mulFactor_step_univ`: the new term of `(𝕋, ∅, 𝕋)`, times the
  factor `F`, is continuous on the region `fibreReach` of a region on which the old term is.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Core `lem:step-term`, `def:step-operation`,
  `thm:step-density`, `thm:minimiser`, `thm:step-identity`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The continuity of the new term of `(𝕋, ∅, 𝕋)` -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {t' : ℝ≥0∞}

/-- **Off the closure of `𝒲` the new term of `(𝕋, ∅, 𝕋)` vanishes near the block field** (Core,
`def:step-operation`, the factor `𝟏_{W ∈ 𝒲}`; `lem:step-term`): if the restriction `W` of a block
field lies off the closure of the set `𝒲` of the step, so do the restrictions of the block fields
near it, at which the integrand of the new term vanishes
(`StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet`).  At `Ω_{n+1} = 𝕋` there is no field
`V^{out}_n` (`Label.stepOutBonds_univ`), and without large fields the fields of the components
are a point, so that the condition is on `W` alone. -/
theorem integrand_newStepTerm_univ_eventuallyEq_zero (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : ∀ Vout, GField.restrict _ W ∉
      closure ((T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) Vout)) :
    (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V))
      =ᶠ[𝓝 W] 0 := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty (Label.noLargeFields_iff_Z_eq_empty.1 hΛ)
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have hU : IsOpen (GField.restrict _ ⁻¹'
      (closure ((T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) default))ᶜ) :=
    isClosed_closure.isOpen_compl.preimage (GField.continuous_restrict _)
  filter_upwards [hU.mem_nhds (hW default)] with V hV
  rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _), Pi.zero_apply]
  have hZ := Z_newStepTerm_univ c f T hT t' hΛ
  have hf := nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ
  have hy := DensityTerm.toBlock_blockEquiv_symm hZ hf V
  generalize ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv hZ hf).symm V = y
    at hy ⊢
  change t.stepTermField c f T (Label.univRegion hΛ) ∅ univ at y
  dsimp only [CoreTerm.stepTermIntegrand]
  obtain rfl : stepTermFibre y = φ := Subsingleton.elim _ _
  rw [stepTermW_eq_restrict_of_toBlock_eq hΛ hy, Subsingleton.elim (stepTermVout y) default]
  exact StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet fun h ↦ hV (subset_closure h)

/-- **In the interior of `𝒲` the step carries the continuity of a term without large fields**
(Core, `lem:step-term`, `def:step-operation`; [WL] `sec:reference-gas`): if the integrand of a term
without large fields is, in its block coordinate and where `χ_n(Ω_n) = 1`, a function `Ψ` continuous
at every field of a set `U` (the integrand itself, if it is continuous there), then the new term of
`(𝕋, ∅, 𝕋)` is continuous in its block coordinate at every block field whose restriction
`W` lies in the interior of `𝒲` and whose fluctuations land in `U` almost surely (`fibreReach`),
under the hypotheses with which the step carries a factor (`StepFactorHyp`).  The Core states no
continuity of the new term, only its value at the trivial field.

Near `W` the factor `𝟏_{W ∈ 𝒲}` is `1`, and the new integrand is the outer weight
`χ_{n+1}(𝕋) e^{E₀} z^{(n)}` times the integral over the fluctuation (`regionOuterFactor_univ`).
The outer weight is continuous on `𝒲` (`StepIdentitySetting.continuousOn_stepOuterWeight_univ`).
Where `χ_{n+1}(𝕋)` vanishes at `W`, the outer weight tends to `0` and the integral is bounded
(`BoundaryChangeStep.norm_regionInnerIntegral_le_mul_measureReal`).  Elsewhere the integral is
continuous by dominated convergence (`StepIdentitySetting.continuousAt_regionInnerIntegral_univ`):
at almost every fluctuation `A` the field `V_n(A; W)` lands in `U` (`fibreReach`), and where the
tests of the fluctuation do not vanish the factors `F(A; W)` are continuous in `W`
(`StepIdentitySetting.continuousAt_fluctFactor_univ`), since there `Φ` is the function `Ψ`
(`DensityTerm.ComponentForm.fibreReducedIntegrand_eq_div`, `lem:old-tests`(i)). -/
theorem continuousAt_integrand_newStepTerm_univ_of_mem_interior (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) {U : Set (GField G (C.cellNum n))}
    {Ψ : GField G (C.cellNum n) → ℂ} (hΨ : ∀ V, c.historyTests.labelTest t.label V = 1 →
      t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V) = Ψ V)
    (hc : ∀ W ∈ U, ContinuousAt Ψ W)
    (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : W ∈ (T.componentFibre hT f φ).fibreReach (Label.univRegion hΛ) U)
    (hint : ∀ Vout, GField.restrict _ W ∈
      interior ((T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) Vout)) :
    ContinuousAt (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V))
      W := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty (Label.noLargeFields_iff_Z_eq_empty.1 hΛ)
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have hΩ := Label.coe_univRegion (hk := hk) hΛ
  obtain ⟨B, hB, hN⟩ := hF.boundaryChange
  obtain ⟨M, hM⟩ := hF.bounded
  have hMΦ (V : GField G (C.cellNum n)) : ‖f.fibreReducedIntegrand c φ V‖ ≤ M := by
    rw [f.fibreReducedIntegrand_of_Z_eq_empty c (Label.noLargeFields_iff_Z_eq_empty.1 hΛ)]
    exact hM _
  set S := T.componentFibre hT f φ
  -- `set` would abstract `Label.univRegion hΛ` in the goal, whose elaboration then times out
  let Ω : t.label.newRegions hk := Label.univRegion hΛ
  set Vo : t.label.stepOutBonds Ω → G.carrier := default
  set D := fluctDomain (β := t.label.regionUnitBonds Ω)
    c.historyTests.cubeTest.hG S.g (c.historyTests.stepRadius O n)
  -- the function under the operation: the outer weight times the integral over the fluctuation
  set N : ((t.label.stepCoordinateSets S.hLR Ω).coarse → G.carrier) → ℂ :=
    fun w ↦ c.historyTests.stepOuterWeight t.label S.hLR Ω
        (S.W Ω).sites S.V S.g w (S.outField Ω Vo) •
      (S.fibreStep (.ofCascade Ω ∅ univ) w Vo).regionInnerIntegral univ
        (c.historyTests.ϑ n) (D.indicator fun A ↦ S.fluctFactor Ω
          (f.fibreReducedIntegrand c φ) A w (S.outField Ω Vo)) default
  have hw₀ := mem_interior_iff_mem_nhds.1 (hint default)
  -- near `W` the new integrand is `N` at the restriction of the block field
  have heq : (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V)) =ᶠ[𝓝 W]
      fun V ↦ N (GField.restrict _ V) := by
    have hU : IsOpen (GField.restrict _ ⁻¹' interior (S.regularSet Ω default)) :=
      isOpen_interior.preimage (GField.continuous_restrict _)
    filter_upwards [hU.mem_nhds (hint default)] with V hV
    rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _)]
    have := (Label.StepChoice.ofCascade Ω ∅ univ).isEmpty_outerBonds_univ
    have hZ := Z_newStepTerm_univ c f T hT t' hΛ
    have hf := nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ
    have hy := DensityTerm.toBlock_blockEquiv_symm hZ hf V
    generalize ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv hZ hf).symm V =
      y at hy ⊢
    change t.stepTermField c f T (Label.univRegion hΛ) ∅ univ at y
    dsimp only [CoreTerm.stepTermIntegrand]
    obtain rfl : stepTermFibre y = φ := Subsingleton.elim _ _
    rw [stepTermW_eq_restrict_of_toBlock_eq hΛ hy, Subsingleton.elim (stepTermVout y) default,
      StepIdentitySetting.stepTermIntegrand_of_mem (interior_subset hV)
        (BoundaryChangeStep.mem_outerPreDomain_univ _ hΩ rfl _),
      BoundaryChangeStep.regionOuterFactor_univ _ hΩ rfl, mul_one,
      Subsingleton.elim (stepTermAout y) default]
    rfl
  refine ContinuousAt.congr ?_ heq.symm
  refine ContinuousAt.comp (g := N) ?_ (GField.continuous_restrict _).continuousAt
  -- the outer weight is continuous on `𝒲`
  have hO := (S.continuousOn_stepOuterWeight_univ hΩ default).continuousAt hw₀
  by_cases hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites
      Ω) (c.historyTests.stepNewField t.label S.hLR Ω
        (GField.restrict _ W) (S.outField Ω default)) = 0
  · -- `χ_{n+1}(𝕋) = 0` at `W`: the outer weight tends to `0`, the integral is bounded
    have h0 : c.historyTests.stepOuterWeight t.label S.hLR Ω
        (S.W Ω).sites S.V S.g (GField.restrict _ W)
        (S.outField Ω default) = 0 := by
      rw [HistoryTests.stepOuterWeight, hχ, zero_mul, zero_mul]
    obtain ⟨cJ, hcJ⟩ := S.exists_forall_abs_stepJacobianRatio_le Ω
    obtain ⟨cζ, hcζ⟩ : ∃ a, ∀ Vn Vn', c.historyTests.stepZeta t.label hk S.g Ω Vn Vn' ≤ a :=
      ⟨_, c.historyTests.stepZeta_le t.label hk S.g Ω⟩
    have hO0 : Tendsto (fun w ↦ c.historyTests.stepOuterWeight t.label S.hLR Ω (S.W Ω).sites S.V
        S.g w (S.outField Ω Vo)) (𝓝 (GField.restrict _ W)) (𝓝 0) := h0 ▸ hO.tendsto
    have hN0 : N (GField.restrict _ W) = 0 := by
      dsimp only [N]
      rw [h0, zero_smul]
    change Tendsto N _ (𝓝 (N _))
    rw [hN0]
    refine hO0.zero_smul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (a := cζ * cJ * M * volume.real (fluctDomain (β := ((Label.StepChoice.ofCascade Ω ∅
        univ).innerBonds univ)) c.historyTests.cubeTest.hG S.g (c.historyTests.stepRadius O n)))
      ?_)
    filter_upwards [hw₀] with w hw
    have hb := StepIdentitySetting.norm_indicator_fluctFactor_le (T := S) (Ω := Ω) (Vout := Vo)
      (w := w) (Φ := f.fibreReducedIntegrand c φ) (fun V ↦ hMΦ V) (hcJ default w hw) fun V ↦ hcζ V _
    exact (S.fibreStep (.ofCascade Ω ∅ univ) w Vo).norm_regionInnerIntegral_le_mul_measureReal
      S.hyp.g_pos hF.ϑ_le hb default
  -- `χ_{n+1}(𝕋) ≠ 0` at `W`: the integral is continuous by dominated convergence, at the
  -- fluctuations which land in `U`, where `Φ` is the old integrand once `χ_n(Ω_n) = 1`
  have hΦΨ (V : GField G (C.cellNum n)) (hV : c.historyTests.labelTest t.label V = 1) :
      f.fibreReducedIntegrand c φ V = Ψ V := by
    rw [f.fibreReducedIntegrand_eq_div c (Label.noLargeFields_iff_Z_eq_empty.1 hΛ), hV,
      Complex.ofReal_one, div_one, hΨ V hV]
  have hfib := ((S.mem_fibreReach_univ_iff hΩ).1 hW default).resolve_left
    fun h ↦ h (interior_subset_closure (hint default))
  refine hO.smul (S.continuousAt_regionInnerIntegral_univ
    (f.measurable_fibreReducedIntegrand_right c φ).stronglyMeasurable ⟨M, hMΦ⟩ hw₀ ?_
    default)
  filter_upwards [hfib.2, ae_restrict_mem (measurableSet_fluctDomain _ _)] with A hAU hAD hAϑ
  exact S.continuousAt_fluctFactor_univ hΩ hΦΨ hw₀ hχ hAD hAϑ (hc _ hAU)

variable (c f T hT t') in
/-- **The top layer of the data of the new term of `(𝕋, ∅, 𝕋)` is its block field** (Core,
`def:step-operation`, the proof of `thm:step-identity`): the data of the new term carry
`(W, M(V^{out}_n))` on the layer `n + 1`, which is the block field. -/
theorem data_newStepTerm_univ_blockEquiv_symm_succ (hΛ : t.label.NoLargeFields)
    (V : GField G (C.cellNum (n + 1))) :
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V) (n + 1) = V := by
  have hy := DensityTerm.toBlock_blockEquiv_symm (Z_newStepTerm_univ c f T hT t' hΛ)
    (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ) V
  exact Data.withStep_succ.trans hy

/-- **The lower layers of the data of the new term of `(𝕋, ∅, 𝕋)` are fixed** (Core,
`def:step-operation`): without large fields the fibre of the component form is a point, and at
`Ω_{n+1} = 𝕋` so is the field `V^{out}_n`, so that the data of the new term on the layers `i ≤ n`
are the same at all its fields. -/
theorem stepTermData_univ_of_le (hΛ : t.label.NoLargeFields) {i : ℕ} (hi : i ≤ n)
    (y y' : t.stepTermField c f T (Label.univRegion hΛ) ∅ univ) :
    t.stepTermData c f T (Label.univRegion hΛ) ∅ univ y i =
      t.stepTermData c f T (Label.univRegion hΛ) ∅ univ y' i := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty (Label.noLargeFields_iff_Z_eq_empty.1 hΛ)
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have h1 : stepTermFibre y = stepTermFibre y' := Subsingleton.elim _ _
  have h2 : stepTermVout y = stepTermVout y' := Subsingleton.elim _ _
  simp only [stepTermData, stepNewData, Data.withStep_of_ne_succ (show i ≠ n + 1 by omega),
    stepTermOutField, h1, h2]

variable (c f T hT t') in
/-- **The lower layers of the data of the new term of `(𝕋, ∅, 𝕋)` are fixed**
(`stepTermData_univ_of_le`). -/
theorem data_newStepTerm_univ_of_le (hΛ : t.label.NoLargeFields) {i : ℕ} (hi : i ≤ n)
    (y y' : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).Field) :
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data y i =
      (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data y' i :=
  stepTermData_univ_of_le hΛ hi y y'

/-- **On `𝒲` the factor of a history of the new term is continuous** (Core, `thm:step-density`,
the factor `F_{n+1}`; [WL] `eq:history-factor`; the proof of `lem:step-term`): the factor
`exp(c A(φ_{n+1}, U_{n+1}))` of the new term of `(𝕋, ∅, 𝕋)` (`historyFactor`) is continuous in its
block coordinate at every block field whose restriction `W` lies in `𝒲`.  The Core states no
continuity of the factor, only its value at the trivial field.

The new label is that of `ℓ₀` (`label_newStepTerm_univ`), whose data are regular as soon as the
plaquettes of the block field are small (`Label.isRegularData_top_of_plaqSmallOn`).  On `𝒲` they
are at most `ε' < a^v_1` (`StepIdentitySetting.plaqSmallOn_of_restrict_mem_regularSet_univ`,
`newDataConstant_lt_a₁v`), so the data are regular with `a^v_1` near `W`
(`Scales.PlaqSmallOn.eventually_nhds`).  The data move continuously with the block field
(`data_newStepTerm_univ_blockEquiv_symm_succ`, `data_newStepTerm_univ_of_le`), and the factor is a
continuous function of regular data (`continuousOn_historyFactor_comp`, from `thm:minimiser`(ii) and
the gauge invariance of the action). -/
theorem continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet
    (hΛ : t.label.NoLargeFields) (a : ℝ) (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : ∀ Vout, GField.restrict _ W ∈
      (T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) Vout) :
    ContinuousAt (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).historyFactor a
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V))
      W := by
  set g := fun V ↦ ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
    (Z_newStepTerm_univ c f T hT t' hΛ)
    (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V
  have hd (i : ℕ) (hi : i ≤ n + 1) : Continuous fun V ↦
      (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data (g V) i := by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · simp only [data_newStepTerm_univ_of_le c f T hT t' hΛ (Nat.lt_succ_iff.1 hi) _ (g W)]
      exact continuous_const
    · simp only [g, data_newStepTerm_univ_blockEquiv_symm_succ]
      exact continuous_id
  have hB (V : GField G (C.cellNum (n + 1))) :
      ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data (g V)).background =
        ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data (g W)).background := by
    simp only [Data.background, data_newStepTerm_univ_of_le c f T hT t' hΛ (Nat.zero_le n) (g V)
      (g W)]
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  refine (continuousOn_historyFactor_comp
    (hasAxialBackground_newStepTerm t c f T hT (Label.univRegion hΛ) ∅ t' univ) T.minimiserSetting
    n.succ_pos hd hB a).continuousAt ?_
  have hsmall := (T.componentFibre hT f φ).plaqSmallOn_of_restrict_mem_regularSet_univ
    (Label.coe_univRegion hΛ) (hW default) univ
  filter_upwards [hsmall.eventually_nhds (T.componentFibre hT f φ).newDataConstant_lt_a₁v]
    with V hV
  show IsRegularData _ _ _ _ _
  rw [label_newStepTerm_univ hΛ]
  refine Label.isRegularData_top_of_plaqSmallOn _ _ ?_
  rwa [data_newStepTerm_univ_blockEquiv_symm_succ]

/-- **The step carries the continuity of a term without large fields to the region which its
fluctuations reach** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`; [WL]
`sec:reference-gas`): if the integrand of a term without large fields is, in its block coordinate
and where `χ_n(Ω_n) = 1`, a function `Ψ` continuous at every field of a set `U` (the integrand
itself, if it is continuous there), then the new term of `(𝕋, ∅, 𝕋)`, times the factor `F` of
a history with any coefficient `a` (`mulFactor`), is continuous in its block coordinate at every
block field of `fibreReach (𝕋) U`, under the hypotheses with which the step carries a factor
(`StepFactorHyp`).  The source states the value of the new term at the trivial field only; the
continuity on a region is the form in which it is carried from one order to the next.

The two cases of `fibreReach`: off the closure of `𝒲` the new term vanishes near the block field
(`integrand_newStepTerm_univ_eventuallyEq_zero`), and with it the product with the factor; in the
interior of `𝒲` the new term (`continuousAt_integrand_newStepTerm_univ_of_mem_interior`) and the
factor (`continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet`) are continuous.  The factor
alone is not asked for off `𝒲`, where the background need not be continuous. -/
theorem continuousAt_integrand_mulFactor_newStepTerm_univ (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) {U : Set (GField G (C.cellNum n))}
    {Ψ : GField G (C.cellNum n) → ℂ} (hΨ : ∀ V, c.historyTests.labelTest t.label V = 1 →
      t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V) = Ψ V)
    (hc : ∀ W ∈ U, ContinuousAt Ψ W)
    (a : ℝ) (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : W ∈ (T.componentFibre hT f φ).fibreReach (Label.univRegion hΛ) U)
    (hf : Nonempty ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).ComponentForm) :
    ContinuousAt (fun V ↦ ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).integrand ((((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
        a).blockEquiv (Z_newStepTerm_univ c f T hT t' hΛ) hf).symm V))
      W := by
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have hf' := nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ
  have hZ := Z_newStepTerm_univ c f T hT t' hΛ
  simp only [blockEquiv_mulFactor_symm_apply
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ) a hZ hf hf', integrand_mulFactor]
  rcases ((T.componentFibre hT f φ).mem_fibreReach_univ_iff (Label.coe_univRegion hΛ)).1 hW
    default with h | h
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [integrand_newStepTerm_univ_eventuallyEq_zero hΛ hF φ
      (Unique.forall_iff.2 h)] with V hV
    rw [hV, Pi.zero_apply, zero_mul]
  · exact (continuousAt_integrand_newStepTerm_univ_of_mem_interior hΛ hF hΨ hc φ hW
      (Unique.forall_iff.2 h.1)).mul
      (continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet hΛ a φ
        (Unique.forall_iff.2 (interior_subset h.1)))

end CoreTerm

/-! ### The term of `F T ϱ` -/

namespace Density

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term without large fields is continuous on
the region which the fluctuations reach** (Core, `lem:step-term`, `thm:step-density`; [WL]
`sec:reference-gas`; `CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`), if the old term
is continuous on `U`. -/
theorem continuousAt_integrand_term_mulFactor_step_univ (σ : ϱ.StepData c hk) (a : ℝ)
    {i : ϱ.Index} (hΛ : (ϱ.term i).label.NoLargeFields)
    (hF : (ϱ.term i).StepFactorHyp c (σ.setting i)) {U : Set (GField G (C.cellNum n))}
    (hc : ∀ W ∈ U, ContinuousAt (fun V ↦ (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm V)) W)
    (φ : (σ.componentForm i).Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : W ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
      φ).fibreReach (Label.univRegion hΛ) U)
    (hf : Nonempty (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).ComponentForm) :
    ContinuousAt (fun V ↦ (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).integrand
      (((((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).blockEquiv
        (Label.Z_eq_empty_of_eq_top (label_term_mulFactor_step_univ σ a hΛ)) hf).symm V)) W :=
  CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ hΛ hF (fun _ _ ↦ rfl) hc a φ hW hf

end Density

end WilsonLoop

end CoreLean
