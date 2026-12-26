module

public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# The new term of the trivial term: positive at the trivial field, continuous on a region

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
`eq:flat-value-ratio`) divides by the value at the trivial field of the trivial term `ℓ₀`, whose
"reference data, the trivial field, lie in the support of all its test functions".  The step of a
term without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`) has one new term with `Λ_{n+1} = 𝕋`, that of `(Ω_{n+1}, 𝖱, Λ_{n+1}) =
(𝕋, ∅, 𝕋)` (`Label.univStepTermIndex`, `Label.existsUnique_stepTermIndex_newΛ_eq_univ`).  This file
proves that this new term, times the factor `F` of a history (`Density.mulFactor`), is positive at
the field over the trivial block field, when the old term is positive and its integrand continuous
and positive at the trivial field in the block coordinate, under the hypotheses with which the step
carries a factor (`CoreTerm.StepFactorHyp`), by
`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`.  The step reads the
function `Φ` of the old term, its integrand divided by the test function `χ_n(Ω_n)`; near the
trivial field `χ_n(Ω_n) = 1` (`HistoryTests.MinimiserSetting.eventually_labelTest_eq_one`), so that
`Φ` is the integrand there.  This rests on the continuity of the plaquette tests at the trivial
field (`HistoryTests.MinimiserSetting.tendsto_test_nhds_one`, proved by `continuousAt_cubeTest`), so
that the positivity is proved with no `sorry` beyond the hypotheses of `thm:minimiser`.

The continuity of the new term is carried on a region
(`HistoryTests.StepIdentitySetting.fibreReach`) rather than at the trivial field alone: the step
integrates the old term over the fluctuations of the fibre of the new block field, which leave every
small neighbourhood of the trivial field.

## Main definitions

* `HistoryTests.StepIdentitySetting.fibreReach`: the block fields of the order `n + 1` which lie off
  the frontier of the set `𝒲` of the step, and inside it only where the fluctuations land in a
  given region almost surely.

## Main statements

* `HistoryTests.StepIdentitySetting.eventually_labelTest_eq_one`: in the setting of
  `thm:step-identity`, the test functions are `1` near the trivial field.
* `DensityTerm.ComponentForm.fibreReducedIntegrand_of_Z_eq_empty`: without large fields, the
  function `Φ` of a fibre is the reduced integrand in the block coordinate.
* `CoreTerm.integrand_newStepTerm_univ_pos`: the new term of `(𝕋, ∅, 𝕋)` is positive at a field
  over the trivial block field.
* `Density.label_term_mulFactor_step_univ`: the term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term
  without large fields has the label of `ℓ₀`.
* `Density.integrand_term_mulFactor_step_univ_pos`: it is positive at a field over the trivial block
  field.
* `HistoryTests.StepIdentitySetting.mem_fibreReach_univ_iff`: at `Ω_{n+1} = 𝕋` the region is read
  off the block field itself.
* `CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ` (`sorry`),
  `Density.continuousAt_integrand_term_mulFactor_step_univ`: the new term of `(𝕋, ∅, 𝕋)`, times the
  factor `F`, is continuous on the region `fibreReach` of a region on which the old term is.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Core `lem:step-term`, `def:step-operation`,
  `def:soft-test`, `thm:minimiser`, `thm:step-identity`, `lem:old-tests`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The test function near the trivial field -/

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

/-- **In the setting of `thm:step-identity` the test functions of the order `n` are `1` near the
trivial field** (Core, `def:density`, `def:soft-test`; [WL] `sec:reference-gas`;
`MinimiserSetting.eventually_labelTest_eq_one`, with `κ_s > 0` and `ε_n > 0` of the numbers of
`lem:old-tests`). -/
theorem eventually_labelTest_eq_one (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    (ℓ' : Label C n) : ∀ᶠ V in 𝓝 1, H.labelTest ℓ' V = 1 :=
  T.minimiserSetting.eventually_labelTest_eq_one T.hyp.numbers.κs_pos T.hyp.numbers.ε_pos ℓ'

/-! ### The region which the fluctuations reach -/

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The block fields whose fluctuations land in a region** (Core, `thm:step-identity`,
`lem:step-term`; [WL] `sec:reference-gas`), for a region `Ω_{n+1}` of the step and a set `U` of
fields of the order `n`: the block fields `V` of the order `n + 1` such that at every field
`V^{out}_n` and every field `W` on `𝖼(Ω_{n+1})` with `(W, M(V^{out}_n)) = V` (`stepNewField`),
either `W` lies off the closure of the set `𝒲` of the step (`regularSet`), or it lies in its
interior and the field `V_n(A; W)` of the step (`stepField`, `eq:step-field`) lies in `U` for
almost every fluctuation `A` of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of the integral over `A`.

These are the block fields at which the new term is continuous once the old one is continuous on
`U` (`CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`).  Off the closure of `𝒲` the new
term vanishes near `W` (`stepTermIntegrand_of_notMem_regularSet`).  In the interior of `𝒲` the
factor `𝟏_{W ∈ 𝒲}` is `1` near `W`, and the integral over `A` of the old term at `V_n(A; W)` is
continuous at `W` by dominated convergence, since `V_n(A; W)` is continuous in `W` on `𝒲`
(`continuousOn_stepField`) and the old term is continuous at almost every point of the fibre.  So
the fields left out are those on the frontier of `𝒲`, a closed set, and those whose fibre meets the
complement of `U` in a set of positive measure. -/
def fibreReach (Ω : ℓ.newRegions hk) (U : Set (GField G (C.cellNum n))) :
    Set (GField G (C.cellNum (n + 1))) :=
  {V | ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse →
      G.carrier), H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout) = V →
    w ∉ closure (T.regularSet Ω Vout) ∨ w ∈ interior (T.regularSet Ω Vout) ∧
      ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
        H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) ∈ U}

/-- **The block fields whose fluctuations land in a region grow with the region** (Core,
`thm:step-identity`, `lem:step-term`; `fibreReach`). -/
theorem fibreReach_mono (Ω : ℓ.newRegions hk) {U U' : Set (GField G (C.cellNum n))}
    (h : U ⊆ U') : T.fibreReach Ω U ⊆ T.fibreReach Ω U' :=
  fun _ hV Vout w hw ↦ (hV Vout w hw).imp_right fun h' ↦ ⟨h'.1, h'.2.mono fun _ hA ↦ h hA⟩

/-- **At `Ω_{n+1} = 𝕋` the field `W` is the block field** (Core, `thm:step-identity`): every bond of
`T^{(n+1)}` is one of `𝖼(Ω_{n+1})`, so that `(W, M(V^{out}_n)) = V` exactly when `W` is the
restriction of `V`. -/
theorem stepNewField_eq_iff_of_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}
    {V : GField G (C.cellNum (n + 1))} :
    H.stepNewField ℓ T.hLR Ω w Vo = V ↔ w = GField.restrict _ V := by
  refine ⟨fun h ↦ h ▸ (GField.restrict_glue _ _).symm, fun h ↦ ?_⟩
  subst h
  funext μ x
  have hb : (μ, x) ∈ (ℓ.stepCoordinateSets T.hLR Ω).coarse := by
    rw [Label.coarse_stepCoordinateSets, hΩ, CubeGrid.unionSites_univ, Scales.bondsMeeting_univ]
    exact mem_univ _
  exact GField.glue_of_mem hb

/-- **At `Ω_{n+1} = 𝕋` the region is read off the block field** (Core, `thm:step-identity`;
`stepNewField_eq_iff_of_univ`): a block field `V` lies in `fibreReach` when, at every field
`V^{out}_n`, its restriction `W` to `𝖼(Ω_{n+1})` lies off the closure of `𝒲`, or in its interior
with almost every fluctuation landing in `U`. -/
theorem mem_fibreReach_univ_iff {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ)
    {U : Set (GField G (C.cellNum n))} {V : GField G (C.cellNum (n + 1))} :
    V ∈ T.fibreReach Ω U ↔ ∀ Vout : ℓ.stepOutBonds Ω → G.carrier,
      GField.restrict _ V ∉ closure (T.regularSet Ω Vout) ∨
        GField.restrict _ V ∈ interior (T.regularSet Ω Vout) ∧
          ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
            H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A (GField.restrict _ V)
              (T.outField Ω Vout) ∈ U := by
  refine ⟨fun h Vout ↦ h Vout _ ((T.stepNewField_eq_iff_of_univ hΩ).2 rfl), fun h Vout w hw ↦ ?_⟩
  obtain rfl := (T.stepNewField_eq_iff_of_univ hΩ).1 hw
  exact h Vout

end HistoryTests.StepIdentitySetting

/-! ### `Φ` without large fields -/

namespace DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)

/-- **Without large fields `Φ` of a fibre is the reduced integrand in the block coordinate** (Core,
`def:density`(iv), the proof of `lem:step-term`, "The integrand as a function of `V_n`"): the fields
of the components are a point (`Fields` is a product over no component), and the field of the term
over `V` is the field over `V` of the block coordinate (`DensityTerm.blockEquiv`). -/
theorem fibreReducedIntegrand_of_Z_eq_empty (h : t.label.Z n = ∅) (φ : f.Fields) :
    f.fibreReducedIntegrand c φ = t.reducedIntegrand c ∘ (t.blockEquiv h ⟨f⟩).symm := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty h
  funext V
  have hφ : (f.split ((t.blockEquiv h ⟨f⟩).symm V)).2 = φ := Subsingleton.elim _ _
  have := fibreReducedIntegrand_toBlock (f := f) (c := c) ((t.blockEquiv h ⟨f⟩).symm V)
  rwa [hφ, DensityTerm.toBlock_blockEquiv_symm] at this

end DensityTerm.ComponentForm

/-! ### The new term of `(𝕋, ∅, 𝕋)` at the trivial field -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {t' : ℝ≥0∞}

/-- **The field `W` of a field of the new term of `Ω_{n+1} = 𝕋` is its block field** (Core,
`def:step-operation`, `thm:step-identity`): every bond of `T^{(n+1)}` is one of `𝖼(Ω_{n+1})`
(`stepNewField_one`), so a field over the trivial block field has `W = 1`. -/
theorem stepTermW_eq_one_of_toBlock_eq_one (hΛ : t.label.NoLargeFields)
    {y : t.stepTermField c f T (Label.univRegion hΛ) ∅ univ}
    (hy : t.stepTermToBlock c f T (Label.univRegion hΛ) ∅ univ y = 1) : stepTermW y = 1 := by
  funext b
  have h := congrFun (congrFun hy b.1.1) b.1.2
  simpa only [stepTermToBlock, HistoryTests.stepNewField, GField.glue_of_mem b.2, Pi.one_apply]
    using h

/-- **The new term of `(𝕋, ∅, 𝕋)` is positive at a field over the trivial block field** (Core,
`lem:step-term`, `def:step-operation`; [WL] `sec:reference-gas`, `eq:flat-value-ratio`): for a
positive term without large fields, under the hypotheses with which the step carries a factor
(`StepFactorHyp`: `Φ` bounded, the integrand of the new term Borel, `ϑ_n ≤ (π/2) C₁₂ ε_n`), when
its integrand is continuous and positive at the trivial field in the block coordinate
(`StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`).  The step reads the function `Φ`
(the reduced integrand), which is the integrand near the trivial field, where `χ_n(Ω_n) = 1`
(`StepIdentitySetting.eventually_labelTest_eq_one`). -/
theorem integrand_newStepTerm_univ_pos (hΛ : t.label.NoLargeFields) (hF : t.StepFactorHyp c T)
    (hpos : t.IsPositive)
    (hc : ContinuousAt (fun V ↦ t.integrand
      ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V)) 1)
    (h1 : 0 < t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm 1))
    {y : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).Field}
    (hy : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).toBlock y = 1) :
    0 < (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand y := by
  have hZ := Label.noLargeFields_iff_Z_eq_empty.1 hΛ
  obtain ⟨M, hM⟩ := hF.bounded
  have he : (fun V ↦ t.reducedIntegrand c ((t.blockEquiv hZ ⟨f⟩).symm V)) =ᶠ[𝓝 1]
      fun V ↦ t.integrand ((t.blockEquiv hZ ⟨f⟩).symm V) :=
    (T.eventually_labelTest_eq_one t.label).mono fun V hV ↦
      reducedIntegrand_of_testFunction_eq_one (by
        rw [testFunction, DensityTerm.toBlock_blockEquiv_symm]
        exact hV)
  have hΦ := f.fibreReducedIntegrand_of_Z_eq_empty c hZ y.1
  rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _)]
  dsimp only [CoreTerm.stepTermIntegrand]
  rw [stepTermW_eq_one_of_toBlock_eq_one hΛ (hk := hk) hy, hΦ]
  refine (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand_univ_one_pos_of_complex rfl
    hF.ϑ_le ((t.measurable_reducedIntegrand c).comp (MeasurableEquiv.measurable _))
    ⟨M, fun V ↦ hM _⟩ (fun V ↦ reducedIntegrand_nonneg hpos _) (hc.congr he.symm)
    (h1.trans_eq he.eq_of_nhds.symm) t' _ _

/-- **The new term of `(𝕋, ∅, 𝕋)` of a term without large fields has the label of `ℓ₀`** (Core,
`eq:step-term`; `Label.step_eq_top_iff`). -/
theorem label_newStepTerm_univ (hΛ : t.label.NoLargeFields) :
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).label = Label.top C (n + 1) hk :=
  (Label.step_eq_top_iff _ T.hLR).2
    ⟨Label.noLargeFields_iff_eq_top.1 hΛ, (Label.univStepTermIndex (hk := hk) hΛ).newΛ_choice⟩

/-- **The step carries the continuity of a term without large fields to the region which its
fluctuations reach** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`; [WL]
`sec:reference-gas`): if the integrand of a term without large fields is continuous, in its block
coordinate, at every field of a set `U`, then the new term of `(𝕋, ∅, 𝕋)`, times the factor `F` of
a history with any coefficient `a` (`mulFactor`), is continuous in its block coordinate at every
block field of `fibreReach (𝕋) U`, under the hypotheses with which the step carries a factor
(`StepFactorHyp`).  The source states the value of the new term at the trivial field only; the
continuity on a region is the form in which it is carried from one order to the next.

`sorry`.  Off the closure of `𝒲` the new term vanishes near the field
(`StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet`).  In the interior of `𝒲` it is the
integral over the fluctuations `A` of a function continuous in the block field `W` at almost every
`A` (`fibreReach`; `HistoryTests.continuousOn_stepField`), dominated by the bound of `Φ`
(`StepFactorHyp.bounded`); the argument needs three ingredients besides the continuity of the old
integrand on `U`:
* (a) **`Φ` against the integrand** (Core, `lem:old-tests`): the step reads `Φ`, the integrand
  divided by `χ_n(Ω_n)`, which is not continuous where `χ_n(Ω_n)` vanishes; on the support of the
  new tests the old tests pass at `V_n(A; W)`, so that `Φ` is the integrand there, and where the new
  tests tend to `0` the rest, bounded, tends to `0` with them;
* (b) **the new tests** `χ_{n+1}(𝕋)` of the outer factor (Core, `def:step-operation`,
  `thm:minimiser`): products of `χ̄(f_□/ε_{n+1})`, with `f_□` a supremum over the minimal
  configurations of the data of a cube, `⊤` off the regular cube data; `f_□` is continuous at a
  field whose cube data are regular with a constant `< a^v_1` (`continuousAt_cubeTest`; in the
  setting of `thm:minimiser`, `MinimiserSetting.continuousAt_test`), and no jump to `⊤` occurs
  where `χ̄ > 0`;
* (c) **the factor `F` of a history** (`historyFactor`), which reads the background of the new
  term, continuous where the minimiser of the step is unique (`thm:minimiser`).

The statement is about the term times the factor `F` (`mulFactor`), as the induction uses it.  The
proof is expected to split along the cases of `fibreReach`: the new term without the factor is
continuous at `W` (ingredients (a) and (b)); off the closure of `𝒲` it vanishes near `W`, and the
product with the factor with it; in the interior of `𝒲` the factor is continuous (ingredient (c)).
The second case makes the factor alone a poor separate statement: off `𝒲` the background, hence the
factor, need not be continuous. -/
theorem continuousAt_integrand_mulFactor_newStepTerm_univ (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) {U : Set (GField G (C.cellNum n))}
    (hc : ∀ W ∈ U, ContinuousAt (fun V ↦ t.integrand
      ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V)) W)
    (a : ℝ) (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : W ∈ (T.componentFibre hT f φ).fibreReach (Label.univRegion hΛ) U)
    (hf : Nonempty ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).ComponentForm) :
    ContinuousAt (fun V ↦ ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).integrand ((((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
        a).blockEquiv (Label.Z_eq_empty_of_eq_top
          (label_newStepTerm_univ (c := c) (f := f) (T := T) (hT := hT) (t' := t') hΛ)) hf).symm V))
      W := by
  have _ := @StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet.{0}
  have _ := @HistoryTests.continuousOn_stepField
  have _ := @continuousOn_comp_axialMinimiser.{0, 0}
  have _ := @MinimiserSetting.continuousAt_test
  sorry

end CoreTerm

/-! ### The term of `F T ϱ` -/

namespace Density

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term without large fields has the label
of `ℓ₀`** (Core, `eq:step-term`; `label_term_step_eq_top_iff`, `Label.noLargeFields_iff_eq_top`). -/
theorem label_term_mulFactor_step_univ (σ : ϱ.StepData c hk) (a : ℝ) {i : ϱ.Index}
    (hΛ : (ϱ.term i).label.NoLargeFields) :
    (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).label =
      Label.top C (n + 1) hk :=
  (ϱ.label_term_step_eq_top_iff σ i _).2 ⟨Label.noLargeFields_iff_eq_top.1 hΛ, rfl⟩

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term without large fields is positive at
the field over the trivial block field** (Core, `lem:step-term`, `thm:step-density`; [WL]
`sec:reference-gas`, `eq:history-factor`): the new term is
(`CoreTerm.integrand_newStepTerm_univ_pos`), and the factor `F` of a history is a positive real
number (`CoreTerm.historyFactor_pos`). -/
theorem integrand_term_mulFactor_step_univ_pos (σ : ϱ.StepData c hk) (a : ℝ) {i : ϱ.Index}
    (hΛ : (ϱ.term i).label.NoLargeFields) (hF : (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hpos : (ϱ.term i).IsPositive)
    (hc : ContinuousAt (fun V ↦ (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm V)) 1)
    (h1 : 0 < (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm 1))
    {y : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).Field}
    (hy : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).toBlock y = 1) :
    0 < (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).integrand y :=
  mul_pos (CoreTerm.integrand_newStepTerm_univ_pos hΛ hF hpos hc h1 hy)
    (CoreTerm.historyFactor_pos _ _ _)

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
  CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ hΛ hF hc a φ hW hf

end Density

end WilsonLoop

end CoreLean
