module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityMap

/-!
# The measure on a disjoint union

For a family of measure spaces `(X i, μ i)`, the sigma type `Σ i, X i` carries Mathlib's
measurable space `Sigma.instMeasurableSpace`, in which a set is measurable iff each of its slices
`Sigma.mk i ⁻¹' s` is.  This file equips it with the measure
`Measure.sigma μ = Measure.sum fun i ↦ (μ i).map (Sigma.mk i)`, whose restriction to the `i`-th
summand is `μ i`, and gives the integrals against it as sums over the summands.

## Main definitions

* `MeasureTheory.Measure.sigma μ`: the measure on `Σ i, X i` which is `μ i` on the `i`-th summand.

## Main statements

* `MeasureTheory.measurableSet_sigma_iff`, `MeasureTheory.measurable_sigma_iff`: measurability is
  checked summand by summand; `MeasureTheory.measurableEmbedding_sigmaMk`.
* `MeasureTheory.Measure.sigma_apply`, `MeasureTheory.Measure.lintegral_sigma`: the measure of a
  set and the lower integral are the sums over the summands; `sigma_eq_zero_iff`, `ae_sigma_iff`,
  `ae_eq_sigma_iff`: null sets and almost-everywhere statements are checked summand by summand.
* The measure on a countable disjoint union is s-finite, or σ-finite, if those on the summands are.
* `MeasureTheory.Measure.withDensity_sigma`, `MeasureTheory.Measure.map_sigma`,
  `MeasureTheory.Measure.restrict_sigma`: a density, an image and a restriction are taken summand
  by summand.
* `MeasurableEquiv.sigmaCongrRight`, `MeasureTheory.Measure.measurePreserving_sigmaCongrRight`:
  (measure-preserving) measurable equivalences of the summands give one of the disjoint unions.
* `MeasureTheory.Measure.aestronglyMeasurable_sigma_iff`,
  `MeasureTheory.Measure.integrable_sigma_iff`: a.e. strong measurability and integrability on a
  disjoint union.
* `MeasureTheory.Measure.hasSum_integral_sigma`: the integral of an integrable function is the sum
  of its integrals over the summands. For a finite index, `Measure.integrable_sigma_of_finite`
  and `Measure.integral_sigma_fintype` give the corresponding finite sum formulas.

## References

The measurability statements, the measure and its basic API (`sigma_apply` for every set, the
null sets, `ae_sigma_iff`, `aestronglyMeasurable_sigma_iff`) are those of upstream's library
`LEAN/Libraries/SpectralTheorem` (`SigmaMeasure.lean`, where the measure is `sigmaMeasure`), which
`CoreLean` does not build; there and here the index type may be uncountable unless stated.  Mathlib
has the measurable space of a sigma type but no measure on it.
-/

@[expose] public section

open Set

open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- A set of a sigma type is measurable iff all its slices are. -/
theorem measurableSet_sigma_iff {s : Set (Σ i, X i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

/-- The inclusion of a summand into a sigma type is measurable. -/
@[fun_prop]
theorem measurable_sigmaMk (i : ι) : Measurable (Sigma.mk i : X i → Σ i, X i) :=
  fun _ hs ↦ measurableSet_sigma_iff.1 hs i

/-- A function on a sigma type is measurable iff its restrictions to the summands are. -/
theorem measurable_sigma_iff {β : Type*} [MeasurableSpace β] {f : (Σ i, X i) → β} :
    Measurable f ↔ ∀ i, Measurable fun x : X i ↦ f ⟨i, x⟩ :=
  ⟨fun hf i ↦ hf.comp (measurable_sigmaMk i), fun hf _ ht ↦
    measurableSet_sigma_iff.2 fun i ↦ hf i ht⟩

/-- Gluing measurable sets `t i ⊆ X i` gives a measurable set of the sigma type. -/
theorem measurableSet_sigma_glue {t : ∀ i, Set (X i)} (ht : ∀ i, MeasurableSet (t i)) :
    MeasurableSet {p : Σ i, X i | p.2 ∈ t p.1} :=
  measurableSet_sigma_iff.2 ht

/-- The inclusion of a summand into a sigma type is a measurable embedding. -/
theorem measurableEmbedding_sigmaMk (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' s hs := by
    classical
    refine measurableSet_sigma_iff.2 fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rwa [preimage_image_eq _ sigma_mk_injective]
    · convert MeasurableSet.empty
      ext x
      simp [hij]

/-- **Measurable equivalences of the summands** give a measurable equivalence of the disjoint unions
(`Equiv.sigmaCongrRight`). -/
def _root_.MeasurableEquiv.sigmaCongrRight {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (e : ∀ i, X i ≃ᵐ Y i) : (Σ i, X i) ≃ᵐ Σ i, Y i where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ (e i).toEquiv
  measurable_toFun := measurable_sigma_iff.2 fun i ↦ (measurable_sigmaMk i).comp (e i).measurable
  measurable_invFun :=
    measurable_sigma_iff.2 fun i ↦ (measurable_sigmaMk i).comp (e i).symm.measurable

namespace Measure

/-- **The measure on a disjoint union** `Σ i, X i` whose restriction to the `i`-th summand is
`μ i`: the sum of the images of the `μ i` under the inclusions. -/
noncomputable def sigma (μ : ∀ i, Measure (X i)) : Measure (Σ i, X i) :=
  sum fun i ↦ (μ i).map (Sigma.mk i)

variable (μ : ∀ i, Measure (X i))

instance [Countable ι] [∀ i, SFinite (μ i)] : SFinite (sigma μ) := by
  unfold sigma
  infer_instance

/-- The image of a summand is dominated by the measure of the disjoint union. -/
theorem map_sigmaMk_le_sigma (i : ι) : (μ i).map (Sigma.mk i) ≤ sigma μ :=
  le_sum (fun i ↦ (μ i).map (Sigma.mk i)) i

/-- The measure of a measurable set is the sum of the measures of its slices (`sigma_apply` holds
for every set). -/
theorem sigma_apply_of_measurableSet {s : Set (Σ i, X i)} (hs : MeasurableSet s) :
    sigma μ s = ∑' i, μ i (Sigma.mk i ⁻¹' s) := by
  simp only [sigma, Measure.sum_apply _ hs, (measurableEmbedding_sigmaMk _).map_apply]

/-- **The measure of a set is the sum of the measures of its slices**: measurable hulls of the
slices glue to a measurable hull of the set (`measurableSet_sigma_glue`), so no measurability and
no countability of the index type is needed. -/
theorem sigma_apply (s : Set (Σ i, X i)) : sigma μ s = ∑' i, μ i (Sigma.mk i ⁻¹' s) := by
  refine le_antisymm ?_ ?_
  · have ht : MeasurableSet {p : Σ i, X i | p.2 ∈ toMeasurable (μ p.1) (Sigma.mk p.1 ⁻¹' s)} :=
      measurableSet_sigma_glue (t := fun i ↦ toMeasurable (μ i) (Sigma.mk i ⁻¹' s)) fun i ↦
        measurableSet_toMeasurable _ _
    calc sigma μ s
        ≤ sigma μ {p : Σ i, X i | p.2 ∈ toMeasurable (μ p.1) (Sigma.mk p.1 ⁻¹' s)} :=
          measure_mono fun p hp ↦ subset_toMeasurable (μ p.1) (Sigma.mk p.1 ⁻¹' s) hp
      _ = ∑' i, μ i (toMeasurable (μ i) (Sigma.mk i ⁻¹' s)) := sigma_apply_of_measurableSet μ ht
      _ = ∑' i, μ i (Sigma.mk i ⁻¹' s) := tsum_congr fun i ↦ measure_toMeasurable _
  · rw [← measure_toMeasurable (μ := sigma μ) s,
      sigma_apply_of_measurableSet μ (measurableSet_toMeasurable _ _)]
    exact tsum_le_tsum fun i ↦ measure_mono (preimage_mono (subset_toMeasurable _ _))

/-- A set is null iff all its slices are. -/
theorem sigma_eq_zero_iff {s : Set (Σ i, X i)} :
    sigma μ s = 0 ↔ ∀ i, μ i (Sigma.mk i ⁻¹' s) = 0 := by
  rw [sigma_apply, tsum_eq_zero_iff]

/-- A statement holds almost everywhere on a disjoint union iff it holds almost everywhere on every
summand. -/
theorem ae_sigma_iff {P : (Σ i, X i) → Prop} :
    (∀ᵐ p ∂sigma μ, P p) ↔ ∀ i, ∀ᵐ x ∂μ i, P ⟨i, x⟩ := by
  simp only [ae_iff]
  exact sigma_eq_zero_iff μ

/-- Two functions are almost everywhere equal on a disjoint union iff they are on every summand. -/
theorem ae_eq_sigma_iff {β : Type*} {f g : (Σ i, X i) → β} :
    f =ᵐ[sigma μ] g ↔ ∀ i, (fun x ↦ f ⟨i, x⟩) =ᵐ[μ i] fun x ↦ g ⟨i, x⟩ :=
  ae_sigma_iff μ

/-- **The measure on a countable disjoint union of σ-finite measure spaces is σ-finite**: the sets
of the first `n` spanning sets of the first `n` summands exhaust it. -/
instance [Countable ι] [∀ i, SigmaFinite (μ i)] : SigmaFinite (sigma μ) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  refine ⟨⟨{
    set := fun n ↦ {p | e p.1 ≤ n ∧ p.2 ∈ spanningSets (μ p.1) n}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_
    spanning := eq_univ_of_forall fun p ↦ mem_iUnion.2
      ⟨max (e p.1) (spanningSetsIndex (μ p.1) p.2), le_max_left _ _,
        monotone_spanningSets _ (le_max_right _ _) (mem_spanningSetsIndex _ _)⟩ }⟩⟩
  have hfin : {i | e i ≤ n}.Finite := (finite_Iic n).preimage he.injOn
  rw [sigma_apply, tsum_eq_sum (s := hfin.toFinset) fun i hi ↦ ?_]
  · refine ENNReal.sum_lt_top.2 fun i _ ↦
      lt_of_le_of_lt (measure_mono ?_) (measure_spanningSets_lt_top (μ i) n)
    exact fun _ hx ↦ hx.2
  · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
    exact hi (hfin.mem_toFinset.2 hx.1)

/-- The lower integral over a disjoint union is the sum of the lower integrals over the summands.
-/
theorem lintegral_sigma (f : (Σ i, X i) → ℝ≥0∞) :
    ∫⁻ p, f p ∂sigma μ = ∑' i, ∫⁻ x, f ⟨i, x⟩ ∂μ i := by
  simp only [sigma, lintegral_sum_measure, (measurableEmbedding_sigmaMk _).lintegral_map]

/-- **A density on a disjoint union is taken summand by summand.** -/
theorem withDensity_sigma {f : (Σ i, X i) → ℝ≥0∞} (hf : Measurable f) :
    (sigma μ).withDensity f = sigma fun i ↦ (μ i).withDensity fun x ↦ f ⟨i, x⟩ := by
  simp only [sigma, withDensity_sum]
  congr 1
  funext i
  exact (map_withDensity_comp (μ i) (measurable_sigmaMk i) hf).symm

/-- **The image of the measure of a disjoint union** is the sum of the images of the summands. -/
theorem map_sigma {β : Type*} [MeasurableSpace β] {f : (Σ i, X i) → β} (hf : Measurable f) :
    (sigma μ).map f = sum fun i ↦ (μ i).map fun x ↦ f ⟨i, x⟩ := by
  simp only [sigma, map_sum hf.aemeasurable]
  congr 1
  funext i
  exact map_map hf (measurable_sigmaMk i)

/-- **Measure-preserving equivalences of the summands** give a measure-preserving equivalence of the
disjoint unions. -/
theorem measurePreserving_sigmaCongrRight {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {μ : ∀ i, Measure (X i)} {ν : ∀ i, Measure (Y i)} {e : ∀ i, X i ≃ᵐ Y i}
    (h : ∀ i, MeasurePreserving (e i) (μ i) (ν i)) :
    MeasurePreserving (MeasurableEquiv.sigmaCongrRight e) (sigma μ) (sigma ν) := by
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  rw [map_sigma μ (MeasurableEquiv.measurable _), sigma]
  congr 1
  funext i
  rw [← (h i).map_eq, map_map (measurable_sigmaMk i) (e i).measurable]
  rfl

/-- **The restriction of the measure of a disjoint union** to a measurable set is taken summand by
summand. -/
theorem restrict_sigma {s : Set (Σ i, X i)} (hs : MeasurableSet s) :
    (sigma μ).restrict s = sigma fun i ↦ (μ i).restrict (Sigma.mk i ⁻¹' s) := by
  simp only [sigma, restrict_sum _ hs, (measurableEmbedding_sigmaMk _).restrict_map]

/-- **A function on a disjoint union is a.e. strongly measurable iff its restrictions to the
summands are**, for a second countable Borel target: strongly measurable representatives of the
restrictions glue to a measurable function. -/
theorem aestronglyMeasurable_sigma_iff {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {f : (Σ i, X i) → E} :
    AEStronglyMeasurable f (sigma μ) ↔ ∀ i, AEStronglyMeasurable (fun x ↦ f ⟨i, x⟩) (μ i) := by
  refine ⟨fun hf i ↦ ?_, fun hf ↦ ?_⟩
  · exact (hf.mono_measure (map_sigmaMk_le_sigma μ i)).comp_measurable (measurable_sigmaMk i)
  · let g : (Σ i, X i) → E := fun p ↦ (hf p.1).mk _ p.2
    have hg : Measurable g := measurable_sigma_iff.2 fun i ↦ (hf i).measurable_mk
    exact ⟨g, hg.stronglyMeasurable, (ae_eq_sigma_iff μ).2 fun i ↦ (hf i).ae_eq_mk⟩

/-- **A function is integrable on a countable disjoint union** iff its restrictions to the summands
are integrable and the integrals of their norms are summable. -/
theorem integrable_sigma_iff [Countable ι] {E : Type*} [NormedAddCommGroup E]
    {f : (Σ i, X i) → E} :
    Integrable f (sigma μ) ↔ (∀ i, Integrable (fun x ↦ f ⟨i, x⟩) (μ i)) ∧
      Summable fun i ↦ ∫ x, ‖f ⟨i, x⟩‖ ∂μ i := by
  simp only [sigma, integrable_sum_measure_iff,
    (measurableEmbedding_sigmaMk _).integrable_map_iff,
    (measurableEmbedding_sigmaMk _).integral_map]
  rfl

/-- **The integral over a disjoint union is the sum of the integrals over the summands**, for an
integrable function. -/
theorem hasSum_integral_sigma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Σ i, X i) → E} (hf : Integrable f (sigma μ)) :
    HasSum (fun i ↦ ∫ x, f ⟨i, x⟩ ∂μ i) (∫ p, f p ∂sigma μ) := by
  have h := hasSum_integral_measure (μ := fun i ↦ (μ i).map (Sigma.mk i)) hf
  simp only [(measurableEmbedding_sigmaMk _).integral_map] at h
  exact h

section

variable {E : Type*} [NormedAddCommGroup E] {f : (Σ i, X i) → E}

/-- On a finite disjoint union, integrability on each summand suffices. -/
theorem integrable_sigma_of_finite [Finite ι]
    (h : ∀ i, Integrable (fun x ↦ f ⟨i, x⟩) (μ i)) :
    Integrable f (sigma μ) :=
  (integrable_sigma_iff μ).2 ⟨h, .of_finite⟩

/-- The integral over a finite disjoint union is the sum of the integrals. -/
theorem integral_sigma_fintype [Fintype ι] [NormedSpace ℝ E]
    (h : Integrable f (sigma μ)) :
    ∫ p, f p ∂sigma μ = ∑ i, ∫ x, f ⟨i, x⟩ ∂μ i :=
  (hasSum_integral_sigma μ h).unique (hasSum_fintype _)

/-- Identify a finite sum with an integral on a disjoint union by computing each
summand as an integral on its own space. -/
theorem sum_eq_integral_sigma [Fintype ι] [NormedSpace ℝ E] {v : ι → E}
    (h : ∀ i, Integrable (fun x ↦ f ⟨i, x⟩) (μ i))
    (hv : ∀ i, v i = ∫ x, f ⟨i, x⟩ ∂μ i) :
    ∑ i, v i = ∫ p, f p ∂sigma μ := by
  rw [integral_sigma_fintype μ (integrable_sigma_of_finite μ h)]
  exact Finset.sum_congr rfl fun i _ ↦ hv i

end

end Measure

end MeasureTheory
