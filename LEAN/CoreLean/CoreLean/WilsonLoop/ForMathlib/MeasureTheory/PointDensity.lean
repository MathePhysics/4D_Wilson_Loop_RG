module

public import Mathlib.MeasureTheory.Covering.VitaliFamily
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# The density of a set function at a point

The density of a measure `ν` with respect to a measure `μ` is defined only almost everywhere
(`Measure.rnDeriv`).  Where it has a continuous representative, its value at a point `x` is the
limit of the averages `ν s / μ s` over the sets `s` which shrink to `x` (Lebesgue's
differentiation at a point of continuity).  This file defines that limit for any set function `c`
with values in a real normed space, so that it applies to complex measures and to sums of them
evaluated on sets, and proves that it is the value of a density continuous at `x`.

## Main definitions

* `MeasureTheory.Measure.shrinkingSets μ x`: the filter of the measurable sets of positive finite
  `μ`-measure which shrink to `x`, `(𝓝 x).smallSets ⊓ 𝓟 {s | MeasurableSet s ∧ 0 < μ.real s}`.
* `MeasureTheory.HasDensityAt c μ x v`: the averages `(μ s)⁻¹ • c s` tend to `v` along
  `μ.shrinkingSets x`.
* `MeasureTheory.densityAt c μ x`: their limit (`limUnder`; junk where there is none).

## Main statements

* `MeasureTheory.Measure.shrinkingSets_neBot`: the filter is proper for a locally finite measure
  which charges the open sets (an instance).
* `VitaliFamily.filterAt_le_shrinkingSets`: the sets of a Vitali family which shrink to `x` shrink
  to `x` in this sense, so a density at `x` is a limit along every Vitali family
  (`MeasureTheory.HasDensityAt.tendsto_filterAt`).
* `MeasureTheory.HasDensityAt.densityAt_eq`: `densityAt` is the density where there is one.
* `MeasureTheory.HasDensityAt.add`, `HasDensityAt.const_smul`, `HasDensityAt.finsetSum`: the
  density is linear.
* `ContinuousAt.hasDensityAt_setIntegral`, `ContinuousAt.hasDensityAt_withDensityᵥ`: the density
  at `x` of `s ↦ ∫ y in s, f y ∂μ`, and of the vector measure `μ.withDensityᵥ f`, is `f x` if `f`
  is continuous at `x` (Lebesgue's differentiation at a point of continuity).

## Implementation notes

The sets are asked to be measurable, so that a complex measure, which vanishes on the sets that are
not measurable, has the density of its Radon–Nikodym derivative.  The neighbourhoods of `x` are
those of a topology, so no metric is needed; for a Vitali family of a metric space the sets of the
family which shrink to `x` are among the sets here (`VitaliFamily.filterAt_le_shrinkingSets`), and
the density at `x` is then also the limit along the family.

Mathlib candidate, for `Mathlib/MeasureTheory/Integral/Bochner/FundThmCalculus.lean` or a file of
its own next to `Mathlib/MeasureTheory/Covering/Differentiation.lean`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace MeasureTheory

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-! ### The sets which shrink to a point -/

/-- **The sets which shrink to a point**: the measurable sets of positive finite `μ`-measure in the
small sets of the neighbourhoods of `x`. -/
def Measure.shrinkingSets (μ : Measure X) (x : X) : Filter (Set X) :=
  (𝓝 x).smallSets ⊓ 𝓟 {s | MeasurableSet s ∧ 0 < μ.real s}

theorem Measure.shrinkingSets_le_smallSets (μ : Measure X) (x : X) :
    μ.shrinkingSets x ≤ (𝓝 x).smallSets :=
  inf_le_left

theorem Measure.eventually_shrinkingSets (μ : Measure X) (x : X) :
    ∀ᶠ s in μ.shrinkingSets x, MeasurableSet s ∧ 0 < μ.real s :=
  mem_inf_of_right (mem_principal_self _)

/-- **The sets which shrink to a point form a proper filter** for a locally finite measure which
charges the nonempty open sets: the interior of a neighbourhood of finite measure is one of them. -/
instance Measure.shrinkingSets_neBot [OpensMeasurableSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (x : X) : (μ.shrinkingSets x).NeBot := by
  refine inf_principal_neBot_iff.2 fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨t, ht, hts⟩ := eventually_smallSets.1 h𝒰
  obtain ⟨u, hu, hμu⟩ := μ.finiteAt_nhds x
  have hx : x ∈ interior (t ∩ u) := mem_interior_iff_mem_nhds.2 (inter_mem ht hu)
  refine ⟨interior (t ∩ u), hts _ (interior_subset.trans Set.inter_subset_left),
    isOpen_interior.measurableSet, ?_⟩
  exact ENNReal.toReal_pos (isOpen_interior.measure_ne_zero μ ⟨x, hx⟩)
    ((measure_mono (interior_subset.trans Set.inter_subset_right)).trans_lt hμu).ne

/-- **The sets of a Vitali family which shrink to a point shrink to it among the sets of positive
finite measure**, for a locally finite measure which charges the open sets: they are measurable,
have nonempty interior, and eventually lie in a neighbourhood of finite measure. -/
theorem _root_.VitaliFamily.filterAt_le_shrinkingSets {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (v : VitaliFamily μ) (x : X) : v.filterAt x ≤ μ.shrinkingSets x := by
  refine le_inf inf_le_left (le_principal_iff.2 ?_)
  obtain ⟨u, hu, hμu⟩ := μ.finiteAt_nhds x
  filter_upwards [v.eventually_filterAt_mem_setsAt x, v.eventually_filterAt_subset_of_nhds hu]
    with t ht htu
  exact ⟨v.measurableSet x t ht, ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior μ (v.nonempty_interior x t ht)).ne'
    ((measure_mono htu).trans_lt hμu).ne⟩

/-! ### The density at a point -/

/-- **A set function has the density `v` at a point** with respect to a measure: the averages
`(μ s)⁻¹ • c s` tend to `v` over the measurable sets of positive finite measure which shrink to `x`
(`Measure.shrinkingSets`). -/
def HasDensityAt (c : Set X → E) (μ : Measure X) (x : X) (v : E) : Prop :=
  Tendsto (fun s ↦ (μ.real s)⁻¹ • c s) (μ.shrinkingSets x) (𝓝 v)

/-- **The density of a set function at a point** with respect to a measure: the limit of the
averages `(μ s)⁻¹ • c s` over the measurable sets of positive finite measure which shrink to `x`.
It is the density where there is one (`HasDensityAt.densityAt_eq`), and junk (`limUnder`)
elsewhere. -/
noncomputable def densityAt (c : Set X → E) (μ : Measure X) (x : X) : E :=
  limUnder (μ.shrinkingSets x) fun s ↦ (μ.real s)⁻¹ • c s

variable {c c' : Set X → E} {μ : Measure X} {x : X} {v w : E}

theorem HasDensityAt.densityAt_eq [(μ.shrinkingSets x).NeBot] (h : HasDensityAt c μ x v) :
    densityAt c μ x = v :=
  h.limUnder_eq

theorem HasDensityAt.unique [(μ.shrinkingSets x).NeBot] (h : HasDensityAt c μ x v)
    (h' : HasDensityAt c μ x w) : v = w :=
  tendsto_nhds_unique h h'

/-- The averages of two set functions which agree on the measurable sets agree eventually along
the sets which shrink to a point. -/
theorem eventuallyEq_inv_smul_shrinkingSets (h : ∀ s, MeasurableSet s → c s = c' s) :
    (fun s ↦ (μ.real s)⁻¹ • c s) =ᶠ[μ.shrinkingSets x] fun s ↦ (μ.real s)⁻¹ • c' s :=
  (μ.eventually_shrinkingSets x).mono fun s hs ↦ by simp only [h s hs.1]

/-- The density at a point depends on the set function only on the measurable sets. -/
theorem hasDensityAt_congr (h : ∀ s, MeasurableSet s → c s = c' s) :
    HasDensityAt c μ x v ↔ HasDensityAt c' μ x v :=
  tendsto_congr' (eventuallyEq_inv_smul_shrinkingSets h)

/-- The density at a point depends on the set function only on the measurable sets. -/
theorem densityAt_congr (h : ∀ s, MeasurableSet s → c s = c' s) :
    densityAt c μ x = densityAt c' μ x := by
  rw [densityAt, densityAt, limUnder, limUnder, map_congr (eventuallyEq_inv_smul_shrinkingSets h)]

/-- A density at a point is a limit along every Vitali family. -/
theorem HasDensityAt.tendsto_filterAt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {c : Set X → E} {x : X}
    (h : HasDensityAt c μ x v) (w : VitaliFamily μ) :
    Tendsto (fun s ↦ (μ.real s)⁻¹ • c s) (w.filterAt x) (𝓝 v) :=
  h.mono_left (w.filterAt_le_shrinkingSets x)

theorem hasDensityAt_zero : HasDensityAt (0 : Set X → E) μ x 0 := by
  simpa [HasDensityAt] using tendsto_const_nhds (x := (0 : E))

theorem HasDensityAt.add (h : HasDensityAt c μ x v) (h' : HasDensityAt c' μ x w) :
    HasDensityAt (c + c') μ x (v + w) := by
  simpa only [HasDensityAt, Pi.add_apply, smul_add] using Tendsto.add h h'

theorem HasDensityAt.neg (h : HasDensityAt c μ x v) : HasDensityAt (-c) μ x (-v) := by
  simpa only [HasDensityAt, Pi.neg_apply, smul_neg] using Tendsto.neg h

theorem HasDensityAt.sub (h : HasDensityAt c μ x v) (h' : HasDensityAt c' μ x w) :
    HasDensityAt (c - c') μ x (v - w) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem HasDensityAt.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (h : HasDensityAt c μ x v) (a : 𝕜) :
    HasDensityAt (a • c) μ x (a • v) := by
  simpa only [HasDensityAt, Pi.smul_apply, smul_comm _ a] using Tendsto.const_smul h a

theorem HasDensityAt.finsetSum {ι : Type*} {t : Finset ι} {c : ι → Set X → E} {v : ι → E}
    (h : ∀ i ∈ t, HasDensityAt (c i) μ x (v i)) :
    HasDensityAt (fun s ↦ ∑ i ∈ t, c i s) μ x (∑ i ∈ t, v i) := by
  simpa only [HasDensityAt, Finset.smul_sum] using tendsto_finsetSum t h

/-! ### The density of an integral at a point of continuity -/

/-- **The averages of a function continuous at a point tend to its value there** (Lebesgue's
differentiation at a point of continuity), along the sets which shrink to the point. -/
theorem _root_.ContinuousAt.hasDensityAt_setIntegral [CompleteSpace E] [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] {f : X → E} (hf : ContinuousAt f x)
    (hfm : StronglyMeasurableAtFilter f (𝓝 x) μ) :
    HasDensityAt (fun s ↦ ∫ y in s, f y ∂μ) μ x (f x) := by
  have ho : (fun s ↦ (∫ y in s, f y ∂μ) - μ.real s • f x) =o[μ.shrinkingSets x]
      fun s ↦ μ.real s :=
    (hf.integral_sub_linear_isLittleO_ae hfm (s := id) tendsto_id).mono
      (μ.shrinkingSets_le_smallSets x)
  have h0 := ho.tendsto_inv_smul_nhds_zero.add_const (f x)
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [μ.eventually_shrinkingSets x] with s hs
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.2.ne', one_smul, sub_add_cancel]

/-- **The density of a vector measure with a density continuous at a point is its value there.** -/
theorem _root_.ContinuousAt.hasDensityAt_withDensityᵥ [CompleteSpace E] [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] {f : X → E} (hf : ContinuousAt f x) (hfi : Integrable f μ) :
    HasDensityAt (μ.withDensityᵥ f) μ x (f x) :=
  (hasDensityAt_congr fun _ hs ↦ (withDensityᵥ_apply hfi hs).symm).1
    (hf.hasDensityAt_setIntegral hfi.aestronglyMeasurable.stronglyMeasurableAtFilter)

/-- **The density at a point of the integrals of a function continuous there is its value.** -/
theorem densityAt_setIntegral [CompleteSpace E] [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {f : X → E} (hf : ContinuousAt f x)
    (hfm : StronglyMeasurableAtFilter f (𝓝 x) μ) :
    densityAt (fun s ↦ ∫ y in s, f y ∂μ) μ x = f x :=
  (hf.hasDensityAt_setIntegral hfm).densityAt_eq

end MeasureTheory
