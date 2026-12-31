module

public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.StepTermBound
public import CoreLean.WilsonLoop.Core.TorusMinimiserCellGauge
public import CoreLean.WilsonLoop.Core.TrivialFieldTests

/-!
# The step of the trivial term at the trivial field

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
`eq:flat-value-ratio`) divides by the value at `V_n = 1` of the part of the density which carries
the trivial label `ℓ₀`.  This value is positive because the trivial field lies in the support of
every test function of the trivial term and the fluctuation integral over it is positive.  This
file proves the case of one step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`): exactly one of the new terms of the trivial term carries the trivial label,
that of `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)`, and the function under its operation is positive over
`V_{n+1} = 1` if the function `Φ` of the old term is continuous and positive at `V_n = 1`.  At
the order `0` the value is `1`.

## Main statements

* `Label.existsUnique_stepTermIndex_newΛ_eq_univ`: one term of the step of the trivial term
  carries the trivial label.
* `Density.hasLabelValue_initial`: the part of `ϱ₀` with the trivial label has the value `1` at the
  trivial field.
* `DomainSeq.MinimiserUniquenessHyp.evaluationField_eq_one`: the field `V^{(n)}` of data which are
  trivial on the only layer is trivial.
* `HistoryTests.stepFieldWeight_univ`, `stepFieldWeight_univ_pos`: at `Ω_{n+1} = 𝕋` the weight is
  `ζ(∅) e^{-g_n^{-2} 𝐆}`, positive at every field; `ζ(∅)` does not depend on the fields
  (`zetaTerm_univ`, `stepZeta_univ_eq`).
* `HistoryTests.stepFluctWeight_univ_empty`: at `(Ω_{n+1}, 𝖱) = (𝕋, ∅)` only the tests `χ^{(n)}(𝕋)`
  of the fluctuation are left.
* `HistoryTests.BoundaryChangeStep.change_eq_id`, `regionOuterFactor_univ`,
  `regionInnerIntegral_univ_pos`: at `Λ_{n+1} = 𝕋` the change of variables is the identity, the
  outer factor is `1` and the inner integral is positive.
* `Label.StepChoice.integral_innerOuterFluct_of_isEmpty`,
  `HistoryTests.BoundaryChangeStep.regionInnerIntegral_eq_integral_of_isEmpty`,
  `regionInnerIntegral_univ_eq_integral`: with no outer bond (as at `Λ_{n+1} = 𝕋`) the inner
  integral is the integral over the whole fluctuation.
* `Label.stepOutBonds_univ`, `Label.isEmpty_stepOutBonds_univRegion`: at `Ω_{n+1} = 𝕋` no bond
  of the order `n` lies outside the step.
* `HistoryTests.StepIdentitySetting.fibreField_one`: the field `eq:step-field` at `A = 0` over
  `W = 1` is trivial.
* `HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_pos`: the step keeps the positivity of a
  term without large fields, over every field `W` of `𝒲` with `χ_{n+1}(𝕋) ≠ 0`, if the old term is
  continuous and positive at the field `eq:step-field` of `A = 0`
  (`fibreField_eq_stepEvaluationFieldAt`); `stepTermIntegrand_univ_pos_of_complex` for the complex
  functions `Φ` of the terms.  `stepTermIntegrand_univ_one_pos` and
  `stepTermIntegrand_univ_one_pos_of_complex` are the cases of the trivial field.

## Implementation notes

* The statements about the fields ask `Ω_{n+1} = 𝕋` of a region of the step, not that the label is
  the trivial one: such a region exists exactly when `Λ_n = 𝕋` (`Label.univ_mem_newRegions_iff`).
* The continuity of the new function at `V_{n+1} = 1`, which the next step reads, is not proved
  here.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Core `lem:step-term`, `def:step-operation`,
  `def:step-regions`, `def:step-weights`, `thm:step-identity`, `eq:evaluation-field`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

open GaugeGroup.LieSpace in
/-- **The domain `g ‖A‖_∞ ≤ a` of the fluctuations is a neighbourhood of `A = 0`** for `a > 0`. -/
theorem fluctDomain_mem_nhds_zero {β : Type*} [Finite β] {G : GaugeGroup N}
    {hG : G.LieInput} (g : ℝ) {a : ℝ} (ha : 0 < a) :
    fluctDomain hG (β := β) g a ∈ 𝓝 0 := by
  have h (b : β) : ∀ᶠ A : β → LieSpace hG in 𝓝 0, g * ‖val (A b)‖ < a :=
    (continuous_const.mul (LieSpace.continuous_val.comp (continuous_apply b)).norm).continuousAt
      |>.eventually_lt continuousAt_const (by simpa using ha)
  filter_upwards [eventually_all.2 h] with A hA
  exact fun b ↦ (hA b).le

/-- **A fluctuation domain of nonzero volume contains a neighbourhood of zero** for `g > 0`
(Core, `thm:step-identity`). For `a ≤ 0` it lies in `{0}`, null unless the space is trivial. -/
theorem fluctDomain_mem_nhds_zero_of_volume_ne_zero {G : GaugeGroup N} {hG : G.LieInput}
    {β : Type*} [Fintype β] {g a : ℝ} (hg : 0 < g)
    (h : volume (fluctDomain hG (β := β) g a) ≠ 0) : fluctDomain hG (β := β) g a ∈ 𝓝 0 := by
  rcases lt_or_ge 0 a with ha | ha
  · exact fluctDomain_mem_nhds_zero g ha
  have hsub : fluctDomain hG (β := β) g a ⊆ {0} := fun A hA ↦ funext fun b ↦ by
    have hb := nonpos_of_mul_nonpos_right ((hA b).trans ha) hg
    exact LieSpace.val_injective ((norm_le_zero_iff.1 hb).trans (map_zero _).symm)
  rcases subsingleton_or_nontrivial (β → LieSpace hG) with hs | hs
  · rw [(nonempty_of_measure_ne_zero h).eq_univ]
    exact univ_mem
  · have : NullSingletonClass (volume : Measure (β → LieSpace hG)) :=
      Measure.IsAddHaarMeasure.nullSingletonClass _
    exact absurd (measure_mono_null hsub (measure_singleton _)) h

open GaugeGroup.LieSpace

/-! ### The regions of the trivial term -/

/-- The shrunken whole grid is the whole grid. -/
@[simp]
theorem Cubes.shrink_univ {m : ℕ} [NeZero m] (k : ℕ) :
    shrink k (univ : Finset (Fin 4 → ZMod m)) = univ := by
  simp [shrink]

namespace CubeSystem

variable (C : CubeSystem) {n : ℕ} (hk : n < C.k)

/-- **The cascade at `Ω_{n+1} = 𝕋` and `𝖱 = ∅` starts at `𝕋`** (Core, `def:step-regions`(vi)). -/
theorem cascadeStart_univ : C.cascadeStart hk univ ∅ = univ := by
  rw [cascadeStart, shrink_univ, meet_empty, enlarge_empty, sdiff_empty]

variable {hk} in
/-- **The cascade at `Ω_{n+1} = 𝕋` and `𝖱 = ∅` ends at `Λ_{n+1} = 𝕋`** (Core,
`def:step-regions`(vi)), whatever the failing bonds: it starts at `𝕋`, and no bond is at the
boundary of `𝕋`. -/
theorem cascadeRegion_univ (F : Finset (Fin 4 × Site (C.cellNum n))) :
    C.cascadeRegion hk univ ∅ F = univ := by
  have h1 : C.badOf hk univ F univ = ∅ := by
    have hb : C.bondsAtBoundary hk univ univ = ∅ := by
      ext b
      simp [mem_bondsAtBoundary, unionSites_univ]
    rw [badOf, hb, empty_inter]
    ext c
    simp [Scales.mem_endCubes]
  have h2 : cascadeStep 100 (C.badOf hk univ F) univ = univ := by
    rw [cascadeStep, h1, enlarge_empty, sdiff_empty]
    simp [fill, components]
  rw [cascadeRegion, C.cascadeStart_univ, cascadeLimit,
    cascade_eq_of_fixed (i := 0) (by rw [cascade_succ]; exact h2) (Nat.zero_le _)]
  rfl

end CubeSystem

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **`Λ_{n+1} = 𝕋` only if `Ω_{n+1} = 𝕋`** (Core, `def:step-regions`(vi)). -/
theorem StepChoice.region_eq_univ {σ : ℓ.StepChoice hk} (h : σ.newΛ = univ) :
    σ.region.1 = univ := by
  have h₁ : σ.newΛ ⊆ C.cascadeStart hk σ.region σ.R := CubeSystem.cascadeRegion_subset_cascadeStart
  rw [h] at h₁
  exact univ_subset_iff.1 ((h₁.trans CubeSystem.cascadeStart_subset_shrink_two).trans
    (shrink_subset _ _))

/-- **`Λ_{n+1} = 𝕋` only if `𝖱 = ∅`** (Core, `def:step-regions`(vi)). -/
theorem StepChoice.R_eq_empty {σ : ℓ.StepChoice hk} (h : σ.newΛ = univ) : σ.R = ∅ := by
  have h₁ : σ.newΛ ⊆ C.cascadeStart hk σ.region σ.R := CubeSystem.cascadeRegion_subset_cascadeStart
  rw [h] at h₁
  refine eq_empty_of_forall_notMem fun c hc ↦ ?_
  have h₂ := (disjoint_left.1 CubeSystem.disjoint_cascadeStart_enlarge_meet)
    (h₁ (mem_univ (parent (C.s (n + 1) hk) (C.r (n + 1) hk) c)))
  exact h₂ (subset_enlarge _ (mem_meet.2 ⟨c, rfl, mem_enlarge.1 (subset_enlarge _ hc)⟩))

/-- **At `Λ_{n+1} = 𝕋` there are no outer bonds** (Core, `def:step-operation`). -/
theorem StepChoice.isEmpty_outerBonds_univ (σ : ℓ.StepChoice hk) : IsEmpty (σ.outerBonds univ) := by
  refine isEmpty_subtype _ |>.2 fun b hb ↦ ?_
  obtain ⟨b, rfl⟩ := (C.unitBond n hk).surjective b
  have := (Scales.mem_unitStarBondsOut (hn := hk)).1 hb
  simp [unionSites_univ] at this

/-- **`𝕋` is a region `Ω_{n+1}` of the step exactly when `Λ_n = 𝕋`** (Core, `eq:new-omega`): a
region lies in `Λ_n`, and without large fields the pair `𝖯 = 𝖰 = ∅` gives `𝕋`. -/
theorem univ_mem_newRegions_iff : univ ∈ ℓ.newRegions hk ↔ ℓ.Λ n = univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := unionSites_subset_Λ_of_mem_newRegions h
    rwa [unionSites_univ, univ_subset_iff] at this
  · refine mem_newRegions.2 ⟨∅, empty_subset _, ∅, empty_subset _, ?_⟩
    have hZ : ℓ.Zp hk = ∅ := by
      have hc : ℓ.largeCubes n hk.le = ∅ := eq_empty_of_forall_notMem fun c hc ↦ by
        have := ℓ.mem_largeCubes.1 hc
        rw [Z, h, compl_univ, subset_empty] at this
        exact notMem_empty _ (this ▸ (C.pi n hk.le).centre_mem_sites c)
      rw [Zp, hc, meet_empty]
    rw [newΩ, D₂, hZ]
    simp

/-- **The region `Ω_{n+1} = 𝕋` of the step** of a label without large fields (Core,
`def:step-regions`, `eq:new-omega`; `univ_mem_newRegions_iff`), the region of the new term of the
trivial term.  The order `n < k` is implicit: it is read off the expected type. -/
def univRegion (h : ℓ.NoLargeFields) : ℓ.newRegions hk :=
  ⟨univ, univ_mem_newRegions_iff.2 h⟩

@[simp]
theorem coe_univRegion (h : ℓ.NoLargeFields) :
    ((univRegion h : ℓ.newRegions hk) : Finset (C.r (n + 1) hk).Idx) = univ :=
  rfl

/-- **At `Ω_{n+1} = 𝕋` there are no bonds of `V^{out}_n`** (Core, `def:step-setting`(ii),
`thm:step-identity`): every bond of `T^{(n)}` has an end in the region
(`CubeSystem.mem_stepBonds`). -/
@[simp]
theorem stepOutBonds_univ : ℓ.stepOutBonds (hk := hk) univ = ∅ := by
  refine sdiff_eq_empty_iff_subset.2 fun b _ ↦ CubeSystem.mem_stepBonds.2 (.inl ?_)
  rw [CubeGrid.unionSites_univ]
  exact mem_univ _

/-- At the region `Ω_{n+1} = 𝕋` of a label without large fields there are no bonds of `V^{out}_n`
(`stepOutBonds_univ`), so that the field `V^{out}_n` is a point. -/
theorem isEmpty_stepOutBonds_univRegion (h : ℓ.NoLargeFields) :
    IsEmpty (ℓ.stepOutBonds ((univRegion h : ℓ.newRegions hk) : Finset (C.r (n + 1) hk).Idx)) := by
  rw [coe_univRegion, stepOutBonds_univ]
  exact Finset.isEmpty_coe_sort.2 rfl

/-- **The index `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` of the new terms** of a label without large
fields (Core, `def:step-regions`, `eq:step-term`), the only one with `Λ_{n+1} = 𝕋`
(`existsUnique_stepTermIndex_newΛ_eq_univ`). -/
def univStepTermIndex (h : ℓ.NoLargeFields) : ℓ.StepTermIndex hk :=
  ⟨univRegion h, ⟨∅, empty_mem_powerset _⟩, ⟨univ,
    CubeSystem.mem_cascadeRegions.2 ⟨∅, C.cascadeRegion_univ ∅⟩⟩⟩

@[simp]
theorem univStepTermIndex_region (h : ℓ.NoLargeFields) :
    (univStepTermIndex h : ℓ.StepTermIndex hk).region = univRegion h :=
  rfl

@[simp]
theorem univStepTermIndex_R (h : ℓ.NoLargeFields) :
    (univStepTermIndex h : ℓ.StepTermIndex hk).R = ∅ :=
  rfl

@[simp]
theorem univStepTermIndex_newΛ (h : ℓ.NoLargeFields) :
    (univStepTermIndex h : ℓ.StepTermIndex hk).newΛ = univ :=
  rfl

/-- **Only the index `(𝕋, ∅, 𝕋)` has `Λ_{n+1} = 𝕋`** (Core, `def:step-regions`(vi)): `Λ_{n+1} = 𝕋`
forces `Ω_{n+1} = 𝕋` (`StepChoice.region_eq_univ`) and `𝖱 = ∅` (`StepChoice.R_eq_empty`). -/
theorem newΛ_eq_univ_iff (h : ℓ.NoLargeFields) {q : ℓ.StepTermIndex hk} :
    q.newΛ = univ ↔ q = univStepTermIndex h := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ rfl⟩
  have hc : q.choice.newΛ = univ := q.newΛ_choice.trans hq
  have hΩ := StepChoice.region_eq_univ hc
  have hR : q.R = ∅ := q.R_choice.symm.trans (StepChoice.R_eq_empty hc)
  obtain ⟨⟨Ω, hΩm⟩, ⟨R, hRm⟩, ⟨Λ, hΛm⟩⟩ := q
  obtain rfl : Ω = univ := hΩ
  obtain rfl : R = ∅ := hR
  obtain rfl : Λ = univ := hq
  rfl

/-- **One term of the step of the trivial term carries the trivial label** (Core,
`def:step-regions`, `eq:step-term`; [WL] `sec:reference-gas`): without large fields, exactly one of
the indices `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the new terms, `(𝕋, ∅, 𝕋)` (`univStepTermIndex`), has
`Λ_{n+1} = 𝕋`. -/
theorem existsUnique_stepTermIndex_newΛ_eq_univ (h : ℓ.NoLargeFields) :
    ∃! q : ℓ.StepTermIndex hk, q.newΛ = univ :=
  ⟨univStepTermIndex h, rfl, fun _ hq ↦ (newΛ_eq_univ_iff h).1 hq⟩

/-! ### The volume without outer bonds -/

/-- **Without outer bonds the inner variable is the whole fluctuation** (Core, the proof of
`lem:step-term`, "The change of variables"): when `𝖡^out` is empty, `A^in ↦ A^in + A'^out` preserves
the volume and is onto (`measurePreserving_innerOuterEquiv`, the volume on the outer variable being
the Dirac mass at its only point), so that `∫ g(A^in + A'^out) dA^in = ∫ g(A) dA` for every `g`. -/
theorem StepChoice.integral_innerOuterFluct_of_isEmpty
    {G : GaugeGroup N} {hG : G.LieInput} (σ : ℓ.StepChoice hk) {Λ : Finset (C.r (n + 1) hk).Idx}
    [IsEmpty (σ.outerBonds Λ)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ℓ.stepUnitBonds σ → LieSpace hG) → E) (Aout : σ.outerBonds Λ → LieSpace hG) :
    ∫ Ain, g (σ.innerOuterFluct hG Λ Ain Aout) = ∫ A, g A := by
  have hd : (volume : Measure (σ.outerBonds Λ → LieSpace hG)) = Measure.dirac Aout := by
    rw [volume_pi, Measure.pi_of_empty (x := Aout)]
  have hemb : MeasurableEmbedding (Prod.mk Aout : (σ.innerBonds Λ → LieSpace hG) → _) :=
    MeasurableEmbedding.prodMk_left Aout MeasurableEmbedding.id
  have hmk : MeasurePreserving (Prod.mk Aout : (σ.innerBonds Λ → LieSpace hG) → _) volume
      volume := ⟨hemb.measurable, by rw [Measure.volume_eq_prod, hd, Measure.dirac_prod]⟩
  have he := σ.measurePreserving_innerOuterEquiv (hG := hG) (Λ := Λ)
  rw [← (he.comp hmk).integral_comp
    ((σ.innerOuterEquiv hG Λ).toHomeomorph.measurableEmbedding.comp hemb)]
  simp only [Function.comp_apply, Label.StepChoice.innerOuterEquiv_apply]

end Label

/-! ### The part with the trivial label at the order `0` -/

section Initial

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The only label of the order `0` is the trivial one** (Core, `def:label`): it has
`Λ₀ = 𝕋`. -/
theorem Label.zero_eq_top (h0 : 0 ≤ C.k) : Label.zero C = Label.top C 0 h0 := by
  refine Label.eq_top_iff.2 fun j hj ↦ ?_
  obtain rfl : j = 0 := by omega
  exact (Label.zero C).Λ_zero

namespace Density

/-- The weight `e^{-A/g₀²}` is `1` at the trivial field, whose action is `0`. -/
@[simp]
theorem initialWeight_one [NeZero N] (g₀ : ℝ) : initialWeight (C := C) (G := G) g₀ 1 = 1 := by
  simp [initialWeight, weightedAction, plaquetteAction]

variable [CompactSpace G.carrier] [NeZero N]

/-- **The part of `ϱ₀ = e^{-A/g₀²}` with the trivial label has the value `1` at the trivial field**
([WL] `eq:flat-value-ratio` at the order `0`): its single term carries the trivial label, and its
integrand is continuous. -/
theorem hasLabelValue_initial (g : ℕ → ℝ) (h0 : 0 ≤ C.k) :
    (initial (C := C) (G := G) g).HasLabelValue (Label.top C 0 h0) 1 1 := by
  have hu : ∀ i, ((initial (C := C) (G := G) g).term i).label = Label.top C 0 h0 ↔
      i = PUnit.unit := fun i ↦ iff_of_true (Label.zero_eq_top h0) rfl
  rw [← initialWeight_one (C := C) (G := G) (g 0)]
  exact hasLabelValue_of_unique (initial (C := C) (G := G) g) hu
    (MeasurableEquiv.refl (GField G (C.cellNum 0))) (fun _ ↦ rfl)
    (MeasurePreserving.id (haarField G (C.cellNum 0))) (V := 1)
    (integrable_initialWeight _) (continuous_initialWeight _).continuousAt

omit [NeZero N] in
open scoped ComplexOrder in
/-- **The term of `ϱ₀ = e^{-A/g₀²}` is continuous and positive everywhere** ([WL]
`sec:reference-gas`, `lem:background-averages` at the order `0`): it carries the trivial label, its
block coordinate is the identity (the component form of the order `0`, `ComponentForm.ofOrdZero`),
and `e^{-A/g₀²}` is a continuous positive function.  So it is continuous on every region `U` and
positive at every field `V`. -/
theorem hasContinuousPositiveTopTerm_initial_of_blockField (g : ℕ → ℝ) (h0 : 0 ≤ C.k)
    (U : Set (GField G (C.cellNum 0))) (V : GField G (C.cellNum 0)) :
    (initial (C := C) (G := G) g).HasContinuousPositiveTopTerm h0 U V := by
  have he (i h hf) : (fun V ↦ ((initial (C := C) (G := G) g).term i).integrand
      ((((initial (C := C) (G := G) g).term i).blockEquiv h hf).symm V)) = initialWeight (g 0) :=
    funext fun V ↦ congrArg (initialWeight (g 0)) ((DensityTerm.blockEquiv_symm_eq_iff h hf).2 rfl)
  refine ⟨default, Label.zero_eq_top h0, ⟨DensityTerm.ComponentForm.ofOrdZero
    (initialTerm (g 0)).toDensityTerm (MeasurableEquiv.refl _) (MeasurePreserving.id _)
      fun _ ↦ rfl⟩,
    fun W _ ↦ ?_, ?_⟩
  · rw [he]
    exact (continuous_initialWeight _).continuousAt
  · rw [congrFun (he _ _ _) V]
    exact (isPositive_initial g PUnit.unit V).lt_of_ne' (Complex.exp_ne_zero _)

set_option linter.unusedSectionVars false in -- the statement keeps the instance `NeZero N`
open scoped ComplexOrder in
/-- **The term of `ϱ₀ = e^{-A/g₀²}` is continuous everywhere and positive at the trivial field**
([WL] `sec:reference-gas` at the order `0`): it carries the trivial label, its block coordinate is
the identity (the component form of the order `0`, `ComponentForm.ofOrdZero`), and `e^{-A/g₀²}`
is continuous and `1` at the trivial field.  So it is continuous on every region `U`.
It is `hasContinuousPositiveTopTerm_initial_of_blockField` at `V = 1`. -/
theorem hasContinuousPositiveTopTerm_initial (g : ℕ → ℝ) (h0 : 0 ≤ C.k)
    (U : Set (GField G (C.cellNum 0))) :
    (initial (C := C) (G := G) g).HasContinuousPositiveTopTerm h0 U 1 :=
  hasContinuousPositiveTopTerm_initial_of_blockField g h0 U 1

end Density

end Initial

/-! ### The trivial data on a sequence whose last domain is the torus -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {p : ℕ} (hp : D.Ω p = univ)
  (hp' : D.Ω (p + 1) = ∅) {V : Data G S} (hV : V p = 1)
include hp hp' hV

/-- **Data which are trivial on the only layer are regular with the constant `0`** (Core,
`def:regular-data`): if `Ω_p = 𝕋` and `Ω_{p+1} = ∅`, the plaquettes of the data are those of
`V_p = 1`. -/
theorem isRegularData_zero_of_eq_one (W : Finset (Site S.size)) : IsRegularData hr D W V 0 := by
  refine (isRegularData_congr fun j hj q hq b _ ↦ ?_).2 (isRegularData_one hr D W)
  obtain ⟨-, ⟨x, hx, hxΩ⟩, hq'⟩ := D.mem_layerPlaquettes.1 hq
  rcases lt_trichotomy j p with h | rfl | h
  · exact absurd (D.Ω_anti (Nat.succ_le_of_lt h) (hp ▸ mem_univ x)) (hq' x hx)
  · refine (dataPlaqField_apply_of_mem (hr := hr) (D := D) V hj (.inl (hp ▸ mem_univ _))).trans ?_
    rw [hV, dataPlaqField_one]
  · exact absurd (D.Ω_anti (Nat.succ_le_of_lt h) hxΩ) (by simp [hp'])

omit [CompactSpace G.carrier] in
/-- **Data which are trivial on the only layer agree with the trivial data where the problem reads
them** (Core, `def:regular-fields`(ii), `def:support`(ii)), on a support with the bonds with an end
in `Ω₁`, if the layer has an order `p ≥ 1`: the datum `V₀` is not read, as every bond is one of
the support. -/
theorem eqOnProblem_one_of_eq_one (hp1 : 1 ≤ p) {W : Finset (Site S.size)}
    (hW : D.ContainsΩOneBonds W) : V.EqOnProblem D W 1 where
  layer j hj b hb _ _ := by
    obtain ⟨hb₁, hb₂, -⟩ := D.mem_layerBonds.1 hb
    rcases lt_trichotomy j p with h | rfl | h
    · exact absurd (D.Ω_anti (Nat.succ_le_of_lt h) (hp ▸ mem_univ _)) hb₂
    · rw [hV]; rfl
    · have h' := D.Ω_anti (Nat.succ_le_of_lt h)
      rw [hp', subset_empty] at h'
      simp [h'] at hb₁
  background b hb := by
    refine absurd (hW b ?_) hb
    rw [univ_subset_iff.1 (hp.symm.trans_subset (D.Ω_anti hp1))]
    exact .inl (mem_univ _)

/-- **The field `V^{(n)}` of data which are trivial on the only layer is trivial** (Core,
`eq:evaluation-field`, `thm:minimiser`(ii)): the background reads the data only where the problem
does (`stepBackgroundField_congr`). -/
theorem MinimiserUniquenessHyp.evaluationField_eq_one [NeZero N] [NeZero R]
    {W : Finset (Site S.size)} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}
    (h : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hp1 : 1 ≤ p) {𝔱 : TransportRule G S}
    (h𝔱 : 𝔱.TransportsOne) (n : ℕ) (hn : n + 1 ≤ S.k) :
    evaluationField hr D W hG 𝔱 a₀v a₁v n hn V = 1 := by
  rw [← h.evaluationField_one h𝔱 n hn, evaluationField, evaluationField,
    DomainSeq.stepBackgroundField_congr (iff_of_true
      ((isRegularData_zero_of_eq_one hp hp' hV W).mono h.a₁v_nonneg)
      ((isRegularData_one _ _ _).mono h.a₁v_nonneg))
      (eqOnProblem_one_of_eq_one hp hp' hV hp1 h.containsΩOneBonds)]

end DomainSeq

/-! ### The fields and the weights of the step at the trivial region -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **Every term of `ζ(∅)` is `1`** (Core, `def:step-weights`(i)): at `Ω_{n+1} = 𝕋` no cube and
no point is left for the factors of a pair `(𝖯, 𝖰)`, at every field. -/
theorem zetaTerm_univ (g : ℝ) (P Q : Finset (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : H.zetaTerm ℓ hk g univ P Q V W = 1 := by
  have hr : refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ = univ := by ext; simp
  have hp : ℓ.gaugePointsOff hk P univ = ∅ := by simp [Label.gaugePointsOff, unionSites_univ]
  have hs (X : Finset (C.s (n + 1) hk).Idx) : X \ univ = ∅ :=
    sdiff_eq_empty_iff_subset.2 (subset_univ X)
  simp [zetaTerm, hr, hp, hs, softTerm, TransportRule.axialCutoff,
    TransportRule.gaugeFixingFunction, Scales.offCentrePoints]

/-- **`ζ(∅)` does not depend on the fields** (Core, `def:step-weights`(i)): every term of its sum
is `1` (`zetaTerm_univ`). -/
theorem stepZeta_univ_eq (g : ℝ) (V V' : GField G (C.cellNum n))
    (W W' : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g univ V W = H.stepZeta ℓ hk g univ V' W' := by
  simp only [stepZeta, zetaTerm_univ]

/-- **`ζ(∅) > 0`** (Core, `def:step-weights`(i)): every term of the sum is `1`
(`zetaTerm_univ`), and the sum has a term since `𝕋` is a region of the step. -/
theorem stepZeta_univ_pos (h : univ ∈ ℓ.newRegions hk) (g : ℝ) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : 0 < H.stepZeta ℓ hk g univ V W := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Label.mem_newRegions.1 h
  refine sum_pos' (fun P _ ↦ sum_nonneg fun Q _ ↦ H.zetaTerm_nonneg ..)
    ⟨P, mem_powerset.2 hP, sum_pos' (fun Q _ ↦ H.zetaTerm_nonneg ..)
      ⟨Q, mem_filter.2 ⟨mem_powerset.2 hQ, hPQ⟩, ?_⟩⟩
  rw [zetaTerm_univ]
  exact one_pos

/-- **The test function of the empty set is `1`**: no cube lies in it. -/
@[simp]
theorem regionTest_empty {j : ℕ} (hj : j ≤ C.k) (V : GField G (C.cellNum j)) :
    H.regionTest j hj ∅ V = 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact H.regionTest_zero ..
  · rw [H.regionTest_of_ne_zero hj0, CubeTestParams.testProduct_eq_softProduct, softProduct]
    refine prod_eq_one fun c hc ↦ absurd (mem_inner.1 hc) fun hc ↦ ?_
    exact notMem_empty _ (hc ((C.s j hj).centre_mem_sites c))

/-- **The weight `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}` at `Ω_{n+1} = 𝕋`** (Core,
`eq:step-identity`): no cube is left for `χ_n`, so that it is `ζ(∅) e^{-g_n^{-2} 𝐆}`. -/
theorem stepFieldWeight_univ (g : ℝ) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ (hk := hk) univ g V W = H.stepZeta ℓ hk g univ V W *
      Real.exp (-(1 / g ^ 2) * H.𝔱.gaugeFixingFunction n hk
        ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites univ)) V) := by
  have he : ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge univ) = ∅ := by
    rw [univ_subset_iff.1 (subset_enlarge univ), unionSites_univ,
      sdiff_eq_empty_iff_subset.2 (subset_univ _)]
  rw [stepFieldWeight, he, regionTest_empty, mul_one]

/-- **The weight `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}` is positive at
`Ω_{n+1} = 𝕋`** (Core, `eq:step-identity`), at every field: no cube is left for `χ_n`
(`stepFieldWeight_univ`). -/
theorem stepFieldWeight_univ_pos (h : univ ∈ ℓ.newRegions hk) (g : ℝ)
    (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    0 < H.stepFieldWeight ℓ (hk := hk) univ g V W := by
  rw [stepFieldWeight_univ]
  exact mul_pos (stepZeta_univ_pos h g V W) (Real.exp_pos _)

/-- **The tests of the fluctuation and of the deviation at `(Ω_{n+1}, 𝖱) = (𝕋, ∅)`** (Core,
`def:step-weights`(ii)): `Ω^{∼-1}_{n+1} = 𝕋` and `S_{n+1} = ∅`, so that only the tests
`χ^{(n)}(𝕋)` of the fluctuation are left. -/
theorem stepFluctWeight_univ_empty (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞)
    (V : GField G (C.cellNum n)) :
    H.stepFluctWeight (hk := hk) univ ∅ a V =
      fluctPassProduct hk (H.ϑ n) a (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) := by
  have hd : H.deviationTestProduct n hk ∅ V = 1 := by
    rw [deviationTestProduct, softProduct]
    refine prod_eq_one fun c hc ↦ absurd (mem_inner.1 hc) fun hc ↦ ?_
    exact notMem_empty _ (hc ((C.s (n + 1) hk).centre_mem_sites c))
  rw [stepFluctWeight, shrink_univ, sdiff_self, bot_eq_empty, sdiff_empty, unionSites_empty,
    unionSites_empty, union_empty, hd, mul_one]
  simp [fluctFailProduct, sharpFailProduct]

/-- **The new field `(W, M(V^{out}_n))` over `W = 1` is trivial at `Ω_{n+1} = 𝕋`** (Core,
`thm:step-identity`): every bond of `T^{(n+1)}` is one of `𝖼(Ω_{n+1})`. -/
theorem stepNewField_one {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk}
    (hΩ : Ω.1 = univ) (Vo : GField G (C.cellNum n)) :
    H.stepNewField ℓ hLR Ω 1 Vo = 1 := by
  funext μ y
  have h : (μ, y) ∈ (ℓ.stepCoordinateSets hLR Ω).coarse := by
    rw [Label.coarse_stepCoordinateSets, hΩ, unionSites_univ, Scales.bondsMeeting_univ]
    exact mem_univ _
  exact GField.glue_of_mem h

/-! ### The change of variables at `Λ_{n+1} = 𝕋` -/

namespace BoundaryChangeStep

variable {eM₁ R₂ : ℕ} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **At `Λ_{n+1} = 𝕋` the change of variables `Ψ_{n+1}` is the identity** (Core,
`def:boundary-field`(iv), `def:step-operation`: `Ψ_{n+1}` acts on the outer variable). -/
theorem change_eq_id (hΛ : univ ⊆ C.cascadeStart hk σ.region σ.R) : S.change = id := by
  funext A u
  refine stepChange_apply_of_mem_innerBonds H S.P σ S.hLR _ _ _ _ hΛ A ?_
  by_contra hu
  exact (σ.isEmpty_outerBonds_univ).false ⟨u.1, mem_sdiff.2 ⟨u.2, hu⟩⟩

/-- **The outer factor is `1` at `Λ_{n+1} = 𝕋`** (Core, `def:step-operation`): there is no outer
variable, `Ψ_{n+1}` is the identity, the cascade ends at `𝕋`, and no cube is left for the tests of
the fluctuation outside `Λ_{n+1}` and for `χ'^{loc}_n(S_{n+1})`. -/
theorem regionOuterFactor_univ (hΩ : σ.region.1 = univ) (hR : σ.R = ∅) (t t' : ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) (r : ℝ) (Aout : σ.outerBonds univ → LieSpace S.P.hG) :
    S.regionOuterFactor univ t t' X ∅ r Aout = 1 := by
  have := σ.isEmpty_outerBonds_univ
  have hΛ : univ ⊆ C.cascadeStart hk σ.region σ.R := by
    rw [hΩ, hR, CubeSystem.cascadeStart_univ]
  have hr : refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ = univ := by ext; simp
  have hS : S.testCubes = ∅ := by
    refine eq_empty_of_forall_notMem fun c hc ↦ ?_
    have := mem_inner.1 hc ((C.s (n + 1) hk).centre_mem_sites c)
    simp [Label.StepChoice.newS, hΩ, hR] at this
  have hd : S.outerField univ Aout ∈ fluctDomain S.P.hG S.g r := fun u ↦ isEmptyElim u
  rw [regionOuterFactor, S.change_eq_id hΛ, fderiv_id, regionChangeWeight, hS, hr,
    sdiff_eq_empty_iff_subset.2 (subset_univ X), Set.indicator_of_mem hd]
  simp [CubeSystem.regionIndicator, hΩ, CubeSystem.cascadeRegion_univ, fluctPassProduct,
    fluctFailProduct, sharpProduct, sharpFailProduct, localDeviationProduct, softProduct,
    ContinuousLinearMap.det]

/-- **The outer variable lies in `𝒜'_out` at `Λ_{n+1} = 𝕋`** (Core, `prop:boundary-change`): there
are no outer bonds, and `A' = 0` lies in `𝒜'`. -/
theorem mem_outerPreDomain_univ (hΩ : σ.region.1 = univ) (hR : σ.R = ∅)
    (Aout : σ.outerBonds univ → LieSpace S.P.hG) : Aout ∈ S.outerPreDomain univ := by
  have := σ.isEmpty_outerBonds_univ
  have hΛ : univ ⊆ C.cascadeStart hk σ.region σ.R := by
    rw [hΩ, hR, CubeSystem.cascadeStart_univ]
  rw [outerPreDomain, Set.mem_preimage, Subsingleton.elim Aout 0, map_zero, preDomain,
    stepPreDomain_eq, ← change, S.change_eq_id hΛ]
  refine ⟨fun u ↦ ?_, zero_mem_boundaryDomain S.g⟩
  change S.g * ‖val (0 : LieSpace S.P.hG)‖ < 1 / 64
  rw [map_zero, norm_zero, mul_zero]
  norm_num

/-- **Without outer bonds the integral over the inner variable is over the whole fluctuation**
(Core, `def:step-operation`, the proof of `lem:step-term`): when `𝖡^out` is empty,
`∫ χ^{(n)}_t(Λ)(A^in + A'^out) f(A^in + A^out) dA^in = ∫ χ^{(n)}_t(Λ)(A) f(A) dA`
(`Label.StepChoice.integral_innerOuterFluct_of_isEmpty`). -/
theorem regionInnerIntegral_eq_integral_of_isEmpty {Λ : Finset (C.r (n + 1) hk).Idx}
    [IsEmpty (σ.outerBonds Λ)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ≥0∞) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionInnerIntegral Λ t f Aout =
      ∫ A, fluctPassProduct hk t (fluctMagnitude S.g (S.fluct A))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) • f A := by
  rw [regionInnerIntegral, Subsingleton.elim (S.outerField Λ Aout) Aout]
  exact σ.integral_innerOuterFluct_of_isEmpty (fun A ↦ fluctPassProduct hk t
    (fluctMagnitude S.g (S.fluct A)) (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) • f A) Aout

/-- **At `Λ_{n+1} = 𝕋` the integral over the inner variable is over the whole fluctuation** (Core,
`def:step-operation`): there are no outer bonds (`Label.StepChoice.isEmpty_outerBonds_univ`), and
`∫ χ^{(n)}_t(𝕋)(A^in) f(A^in) dA^in = ∫ χ^{(n)}_t(𝕋)(A) f(A) dA`
(`regionInnerIntegral_eq_integral_of_isEmpty`). -/
theorem regionInnerIntegral_univ_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ≥0∞) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds univ → LieSpace S.P.hG) :
    S.regionInnerIntegral univ t f Aout =
      ∫ A, fluctPassProduct hk t (fluctMagnitude S.g (S.fluct A))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) • f A :=
  have := σ.isEmpty_outerBonds_univ
  S.regionInnerIntegral_eq_integral_of_isEmpty t f Aout

/-- **The integral over the inner variable is positive at `Λ_{n+1} = 𝕋`** for a bounded Borel
function `f ≥ 0` which is positive near `A = 0` (Core, `def:step-operation`, `lem:inner-mean`), for
thresholds `0 < t ≤ a` with `a` finite: the characteristic function `χ^{(n)}_t(𝕋)` is `1` near
`A = 0` and vanishes off a bounded set. -/
theorem regionInnerIntegral_univ_pos {f : (S.unitBonds → LieSpace S.P.hG) → ℝ} {t : ℝ≥0∞}
    (ht : 0 < t) {a : ℝ} (hta : t ≤ ENNReal.ofReal a) (hg : 0 < S.g) (hfm : StronglyMeasurable f)
    (hfb : ∃ c, ∀ A, ‖f A‖ ≤ c) (hf0 : ∀ A, 0 ≤ f A) (hf : ∀ᶠ A in 𝓝 0, 0 < f A)
    (Aout : σ.outerBonds univ → LieSpace S.P.hG) : 0 < S.regionInnerIntegral univ t f Aout := by
  have := σ.isEmpty_outerBonds_univ
  obtain ⟨c, hc⟩ := hfb
  set ι : (σ.innerBonds univ → LieSpace S.P.hG) → S.unitBonds → LieSpace S.P.hG :=
    fun Ain ↦ σ.innerOuterFluct S.P.hG univ Ain (S.outerField univ Aout) with hι
  have hιc : Continuous ι :=
    (LinearMap.continuous_of_finiteDimensional _).add continuous_const
  have hι0 : ι 0 = 0 := by
    rw [hι]
    dsimp only
    rw [Label.StepChoice.innerOuterFluct_zero_left, Subsingleton.elim (S.outerField univ Aout) 0,
      map_zero]
  set χ : (σ.innerBonds univ → LieSpace S.P.hG) → ℝ := fun Ain ↦ fluctPassProduct hk t
    (fluctMagnitude S.g (S.fluct (ι Ain))) (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) with hχ
  have hint : S.regionInnerIntegral univ t f Aout = ∫ Ain, χ Ain • f (ι Ain) := by
    simp only [regionInnerIntegral, hχ, hι, Subsingleton.elim (S.outerField univ Aout) Aout]
  have hmag (b) : Continuous fun Ain ↦ fluctMagnitude S.g (S.fluct (ι Ain)) b :=
    (continuous_fluctMagnitude_apply S.g b).comp ((continuous_pi fun b' ↦
      Scales.continuous_fluctOnBonds_apply b').comp hιc)
  have hχm : Measurable χ := measurable_fluctPassProduct (fun b ↦ (hmag b).measurable) t _
  have hχ0 : ∀ᶠ Ain in 𝓝 0, χ Ain ≠ 0 := by
    have : ∀ᶠ Ain in 𝓝 0, ∀ b, fluctMagnitude S.g (S.fluct (ι Ain)) b < t :=
      eventually_all.2 fun b ↦ (hmag b).continuousAt.eventually_lt continuousAt_const (by
        have h0 : S.fluct (ι 0) b = 0 := by
          rw [hι0]
          by_cases hb : C.unitBond n hk b ∈ S.unitBonds
          · exact Scales.fluctOnBonds_of_mem _ hb
          · exact S.fluct_of_notMem 0 hb
        rwa [fluctMagnitude, h0, map_zero, norm_zero, mul_zero, ENNReal.ofReal_zero])
    filter_upwards [this] with Ain hA
    exact sharpProduct_ne_zero_iff.2 fun c _ ↦ (fluctuationTest_lt_iff ht).2 fun b _ ↦ hA b
  have h0 : 0 ≤ fun Ain ↦ χ Ain • f (ι Ain) := fun Ain ↦
    smul_nonneg (fluctPassProduct_mem_Icc ..).1 (hf0 _)
  have hsupp : Function.support (fun Ain ↦ χ Ain • f (ι Ain)) ⊆
      fluctDomain S.P.hG S.g a := fun Ain hA ↦
    CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero hta (left_ne_zero_of_mul hA)
  have hi : Integrable fun Ain ↦ χ Ain • f (ι Ain) := by
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    refine IntegrableOn.of_bound (isCompact_fluctDomain hg a).measure_lt_top
      (hχm.aestronglyMeasurable.smul (hfm.comp_measurable hιc.measurable).aestronglyMeasurable) c
      (ae_of_all _ fun Ain ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (fluctPassProduct_mem_Icc ..).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fluctPassProduct_mem_Icc ..).2).trans (hc _)
  rw [hint, integral_pos_iff_support_of_nonneg h0 hi]
  refine Measure.measure_pos_of_mem_nhds volume (x := 0) ?_
  have hf' : ∀ᶠ Ain in 𝓝 0, 0 < f (ι Ain) :=
    (hιc.tendsto' 0 0 hι0).eventually hf
  filter_upwards [hχ0, hf'] with Ain h₁ h₂
  exact smul_ne_zero h₁ h₂.ne'

end BoundaryChangeStep

/-! ### The function under the operation of the new trivial term -/

namespace StepIdentitySetting

variable [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {Ω : ℓ.newRegions hk}
  (hΩ : Ω.1 = univ)

include T in
/-- The transport rule of the setting, the mean rule, transports the trivial field trivially. -/
theorem transportsOne : H.𝔱.TransportsOne := by
  rw [(T.oldTestsParams default).usesMeanTransports.transport_eq]
  exact TransportRule.mean_transportsOne _ _

include hΩ

/-- The last domain of the new sequence is the torus at `Ω_{n+1} = 𝕋`. -/
theorem stepSeq_Ω_eq_univ : (ℓ.stepSeq T.hLR Ω).Ω (n + 1) = univ := by
  rw [Label.stepSeq_Ω_succ, hΩ, unionSites_univ]

/-- The datum of the layer `n + 1` over `W = 1` is trivial at `Ω_{n+1} = 𝕋`. -/
theorem stepNewData_one (Vo : GField G (C.cellNum n)) :
    H.stepNewData ℓ T.hLR Ω T.V 1 Vo (n + 1) = 1 := by
  rw [stepNewData, Data.withStep_succ, H.stepNewField_one hΩ]

/-- **The field `W = 1` lies in `𝒲` at `Ω_{n+1} = 𝕋`** (Core, the proof of `thm:step-identity`;
[WL] `sec:reference-gas`), at every field `V^{out}_n`. -/
theorem one_mem_regularSet (Vout : ℓ.stepOutBonds Ω → G.carrier) : 1 ∈ T.regularSet Ω Vout := by
  have h := T.oldTestsParams (.ofCascade Ω ∅ univ)
  have hε : 0 ≤ T.ε := (h.pos T.hyp.numbers).le
  exact (DomainSeq.isRegularData_zero_of_eq_one (T.stepSeq_Ω_eq_univ hΩ)
    (Label.stepSeq_Ω_add_two Ω) (T.stepNewData_one hΩ _) _).mono
    (H.newDataConstant_nonneg (by linarith [T.hyp.numbers.κs_pos]) hε)

/-- **`V^{(n)}_W = 1` at `W = 1` and `Ω_{n+1} = 𝕋`** (Core, `eq:evaluation-field`). -/
theorem stepEvaluationFieldAt_one (Vo : GField G (C.cellNum n)) :
    H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites T.V 1 Vo = 1 :=
  (T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _
    (T.W Ω)).toMinimiserUniquenessHyp.evaluationField_eq_one (T.stepSeq_Ω_eq_univ hΩ)
    (Label.stepSeq_Ω_add_two Ω) (T.stepNewData_one hΩ _) (Nat.succ_pos n) T.transportsOne n hk

/-- **The field `eq:step-field` at `A = 0` is the field `V^{(n)}_W` at `Ω_{n+1} = 𝕋`** (Core,
`thm:step-identity`), at every field `W` of `𝒲`: every bond of `T^{(n)}` is one of the coordinates
of the fluctuation. -/
theorem fibreField_eq_stepEvaluationFieldAt {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout) :
    T.fibreField Ω w (T.outField Ω Vout) =
      H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout) := by
  have hS := (T.isStepReferenceFamily Ω Vout).isCoordinateSetting w hw
  funext μ y
  have hfine : C.unitBond n hk (μ, y) ∈ (ℓ.stepCoordinateSets T.hLR Ω).fine := by
    rw [ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω, hΩ, CubeSystem.stepBonds,
      unionSites_univ, Scales.bondsMeeting_univ]
    exact mem_univ _
  have hA : H.stepScaledFluct ℓ T.hLR Ω T.g 0 = 0 := by
    funext b
    rw [stepScaledFluct_apply, Pi.zero_apply, smul_zero, Pi.zero_apply]
  rw [C.unitBond_apply] at hfine
  rw [fibreField, stepField, hA, GField.cast_apply_eq, GField.glue_of_mem hfine,
    hS.fluctCoord_zero H.cubeTest.hr C.odd_L ((by norm_num : 2 ≤ 3).trans
      (C.three_le_cellNum_succ hk)), GField.restrict_apply, H.stepReference_apply_of_mem_fine hfine,
    GField.cast_apply_eq]
  simp

/-- **The field `eq:step-field` at `A = 0` over `W = 1` is trivial at `Ω_{n+1} = 𝕋`** (Core,
`thm:step-identity`). -/
theorem fibreField_one (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    T.fibreField Ω 1 (T.outField Ω Vout) = 1 :=
  (T.fibreField_eq_stepEvaluationFieldAt hΩ (T.one_mem_regularSet hΩ Vout)).trans
    (T.stepEvaluationFieldAt_one hΩ _)

omit hΩ in
/-- **The outer weight `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` is positive at a field of `𝒲` at which
the test function `χ_{n+1}(Ω_{n+1})` does not vanish** (Core, `eq:step-identity`). -/
theorem stepOuterWeight_pos {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0) :
    0 < H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) := by
  have hS := (T.isStepReferenceFamily Ω Vout).isCoordinateSetting w hw
  exact mul_pos (mul_pos ((H.regionTest_mem_Icc ..).1.lt_of_ne' hχ) (Real.exp_pos _))
    (((IsRealCoordinateSetting.of_gField hS).isRealUnitAverage H.cubeTest.hG H.cubeTest.hr C.odd_L
      ((by norm_num : 2 ≤ 3).trans (C.three_le_cellNum_succ hk))).centralFactor_pos H.cubeTest.hG)

/-- The test function `χ_{n+1}(𝕋)` does not vanish over `W = 1` (`regionTest_one`). -/
private theorem regionTest_stepNewField_one_ne_zero (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω 1 (T.outField Ω Vout)) ≠ 0 := by
  rw [H.stepNewField_one hΩ, T.minimiserSetting.regionTest_one T.hyp.numbers.κs_pos]
  exact one_ne_zero

/-- **The outer weight `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` is positive over `W = 1` at
`Ω_{n+1} = 𝕋`** (Core, `eq:step-identity`; [WL] `sec:reference-gas`): `stepOuterWeight_pos` at the
trivial field. -/
theorem stepOuterWeight_one_pos (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    0 < H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g 1 (T.outField Ω Vout) :=
  T.stepOuterWeight_pos (T.one_mem_regularSet hΩ Vout)
    (T.regionTest_stepNewField_one_ne_zero hΩ Vout)

/-- **The step keeps the positivity of a term without large fields** (Core, `lem:step-term`,
`eq:step-operation`; [WL] `lem:background-averages`, `sec:reference-gas`): let `W` be a field of `𝒲`
at which `χ_{n+1}(𝕋)` does not vanish, and `Φ ≥ 0` a bounded Borel function of the old term which
is continuous and positive at the field `eq:step-field` of `A = 0` over `W`.  Then the function
under the operation of the new term of `(𝕋, ∅, 𝕋)` is positive over `W`: the fluctuation integral
is over a neighbourhood of `A = 0`, on which `Φ` stays positive. -/
theorem stepTermIntegrand_univ_pos (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → ℝ} (hΦm : Measurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
    (hΦ0 : ∀ V, 0 ≤ Φ V) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0)
    (hΦc : ContinuousAt Φ (T.fibreField Ω w (T.outField Ω Vout)))
    (hΦ1 : 0 < Φ (T.fibreField Ω w (T.outField Ω Vout))) (t' : ℝ≥0∞)
    (Aout : (Label.StepChoice.ofCascade Ω ∅ univ).outerBonds univ → LieSpace H.cubeTest.hG) :
    0 < T.stepTermIntegrand Ω ∅ t' univ Φ w Vout Aout := by
  have hr0 : 0 < H.stepRadius O n :=
    ENNReal.ofReal_pos.1 (T.hyp.numbers.ϑ_pos.trans_le hϑ)
  rw [stepTermIntegrand_of_mem hw
    ((T.fibreStep (.ofCascade Ω ∅ univ) w Vout).mem_outerPreDomain_univ hΩ rfl Aout)]
  refine mul_pos (mul_pos (T.stepOuterWeight_pos hw hχ) (one_pos.trans_eq
    ((T.fibreStep (.ofCascade Ω ∅ univ) w Vout).regionOuterFactor_univ hΩ rfl ..).symm)) ?_
  set D := fluctDomain (β := ℓ.regionUnitBonds Ω) H.cubeTest.hG T.g (H.stepRadius O n)
  set F := fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)
  have hb : ∃ c, ∀ A, ‖D.indicator F A‖ ≤ c := by
    obtain ⟨c, hc⟩ := T.exists_norm_fluctFactor_le hΦb Ω
    refine ⟨max c 0, fun A ↦ ?_⟩
    by_cases hA : A ∈ D
    · rw [Set.indicator_of_mem hA]
      exact (hc Vout w hw A hA).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hA, norm_zero]
      exact le_max_right _ _
  have hpos : ∀ᶠ A in 𝓝 0, 0 < D.indicator F A := by
    have hD : D ∈ 𝓝 0 := fluctDomain_mem_nhds_zero T.g hr0
    have hc : ContinuousAt (fun A ↦ H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w
        (T.outField Ω Vout)) 0 :=
      ((H.continuousOn_stepField (T.isStepReferenceFamily Ω Vout) T.hyp.mul_stepRadius_le
        T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun A hA ↦ Set.mk_mem_prod hw hA)).continuousAt hD
    have hΦ' : ∀ᶠ A in 𝓝 0, 0 < Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w
        (T.outField Ω Vout)) :=
      hc.eventually (hΦc.eventually_const_lt hΦ1)
    filter_upwards [hD, hΦ'] with A hA hΦA
    rw [Set.indicator_of_mem hA]
    refine mul_pos (mul_pos ?_ (T.stepJacobianRatio_pos Ω hw hA)) hΦA
    rw [hΩ]
    exact stepFieldWeight_univ_pos (hΩ ▸ Ω.2) ..
  exact (T.fibreStep (.ofCascade Ω ∅ univ) w Vout).regionInnerIntegral_univ_pos
    T.hyp.numbers.ϑ_pos hϑ T.hyp.g_pos
    (T.stronglyMeasurable_indicator_fluctFactor hΦm.stronglyMeasurable Ω Vout hw) hb
    (Set.indicator_nonneg fun A hA ↦ fluctFactor_nonneg hw hA hΦ0) hpos Aout

/-- **The step keeps the positivity of the trivial term at the trivial field** (Core,
`lem:step-term`, `eq:step-operation`; [WL] `sec:reference-gas`, `eq:flat-value-ratio`): for a
bounded Borel function `Φ ≥ 0` of the old term which is continuous and positive at the trivial
field, the function under the operation of the new term of `(𝕋, ∅, 𝕋)` is positive over `W = 1`.
It is `stepTermIntegrand_univ_pos` at the trivial field, where the field `eq:step-field` of `A = 0`
is trivial (`fibreField_one`). -/
theorem stepTermIntegrand_univ_one_pos (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → ℝ} (hΦm : Measurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
    (hΦ0 : ∀ V, 0 ≤ Φ V) (hΦc : ContinuousAt Φ 1) (hΦ1 : 0 < Φ 1) (t' : ℝ≥0∞)
    (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω ∅ univ).outerBonds univ → LieSpace H.cubeTest.hG) :
    0 < T.stepTermIntegrand Ω ∅ t' univ Φ 1 Vout Aout :=
  T.stepTermIntegrand_univ_pos hΩ hϑ hΦm hΦb hΦ0 (T.one_mem_regularSet hΩ Vout)
    (T.regionTest_stepNewField_one_ne_zero hΩ Vout) (by rwa [T.fibreField_one hΩ])
    (by rwa [T.fibreField_one hΩ]) t' Aout

open scoped ComplexOrder in
/-- **The step keeps the positivity of a term without large fields**, for a complex function
`Φ ≥ 0` of the old term, as the reduced integrand which `CoreTerm.stepTermIntegrand` reads
(`stepTermIntegrand_univ_pos`, through `stepTermIntegrand_ofReal`). -/
theorem stepTermIntegrand_univ_pos_of_complex
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {Φ : GField G (C.cellNum n) → ℂ}
    (hΦm : Measurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) (hΦ0 : ∀ V, 0 ≤ Φ V)
    {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0)
    (hΦc : ContinuousAt Φ (T.fibreField Ω w (T.outField Ω Vout)))
    (hΦ1 : 0 < Φ (T.fibreField Ω w (T.outField Ω Vout))) (t' : ℝ≥0∞)
    (Aout : (Label.StepChoice.ofCascade Ω ∅ univ).outerBonds univ → LieSpace H.cubeTest.hG) :
    0 < T.stepTermIntegrand Ω ∅ t' univ Φ w Vout Aout := by
  have hre : Φ = fun V ↦ ((Φ V).re : ℂ) :=
    funext fun V ↦ Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hΦ0 V)
  obtain ⟨c, hc⟩ := hΦb
  rw [hre, stepTermIntegrand_ofReal]
  exact Complex.zero_lt_real.2 (T.stepTermIntegrand_univ_pos hΩ hϑ
    (Complex.measurable_re.comp hΦm) ⟨c, fun V ↦ (Complex.abs_re_le_norm _).trans (hc V)⟩
    (fun V ↦ (Complex.nonneg_iff.1 (hΦ0 V)).1) hw hχ (Complex.continuous_re.continuousAt.comp hΦc)
    (Complex.pos_iff.1 hΦ1).1 t' Aout)

open scoped ComplexOrder in
/-- **The step keeps the positivity of the trivial term at the trivial field**, for a complex
function `Φ ≥ 0` of the old term, as the reduced integrand which `CoreTerm.stepTermIntegrand` reads
(`stepTermIntegrand_univ_pos_of_complex` at the trivial field). -/
theorem stepTermIntegrand_univ_one_pos_of_complex
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {Φ : GField G (C.cellNum n) → ℂ}
    (hΦm : Measurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (hΦc : ContinuousAt Φ 1) (hΦ1 : 0 < Φ 1) (t' : ℝ≥0∞) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω ∅ univ).outerBonds univ → LieSpace H.cubeTest.hG) :
    0 < T.stepTermIntegrand Ω ∅ t' univ Φ 1 Vout Aout :=
  T.stepTermIntegrand_univ_pos_of_complex hΩ hϑ hΦm hΦb hΦ0 (T.one_mem_regularSet hΩ Vout)
    (T.regionTest_stepNewField_one_ne_zero hΩ Vout) (by rwa [T.fibreField_one hΩ])
    (by rwa [T.fibreField_one hΩ]) t' Aout

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
