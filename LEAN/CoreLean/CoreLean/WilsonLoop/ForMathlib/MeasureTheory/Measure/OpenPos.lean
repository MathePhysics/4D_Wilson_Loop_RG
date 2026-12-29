module

public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Almost everywhere properties at a point of continuity

For a measure which charges the nonempty open sets, a property which holds almost everywhere holds
on a dense set (`MeasureTheory.Measure.dense_of_ae`).  So a function continuous at a point takes
its value there in every closed set in which it lies almost everywhere, and two functions equal
almost everywhere agree at every point at which both are continuous.  Mathlib has the second for
functions continuous everywhere (`MeasureTheory.Measure.eq_of_ae_eq`) or on an open set
(`MeasureTheory.Measure.eqOn_open_of_ae_eq`); here it is at a single point.

## Main statements

* `ContinuousAt.mem_of_ae_mem`: a function continuous at `x` which lies almost everywhere in a
  closed set lies in it at `x`.
* `ContinuousAt.eq_of_ae_eq`: two functions equal almost everywhere and continuous at `x` agree
  at `x`.

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/OpenPos.lean`, next to
`MeasureTheory.Measure.eq_of_ae_eq`.
-/

@[expose] public section

open Filter MeasureTheory Measure Topology

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {μ : Measure X} [μ.IsOpenPosMeasure] {f g : X → Y} {x : X}

/-- **A function continuous at a point lies there in every closed set in which it lies almost
everywhere**, for a measure which charges the nonempty open sets: it lies in the set on a dense
set (`MeasureTheory.Measure.dense_of_ae`), hence frequently near the point. -/
theorem ContinuousAt.mem_of_ae_mem (hf : ContinuousAt f x) {s : Set Y} (hs : IsClosed s)
    (h : ∀ᵐ y ∂μ, f y ∈ s) : f x ∈ s := by
  have hfr : ∃ᶠ y in 𝓝 x, f y ∈ s := mem_closure_iff_frequently.1 (dense_of_ae h x)
  exact hs.mem_of_frequently_of_tendsto hfr hf

/-- **Two functions equal almost everywhere agree at every point at which both are continuous**,
for a measure which charges the nonempty open sets and values in a Hausdorff space
(`MeasureTheory.Measure.eq_of_ae_eq` at a point). -/
theorem ContinuousAt.eq_of_ae_eq [T2Space Y] (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : f =ᵐ[μ] g) : f x = g x :=
  (hf.prodMk hg).mem_of_ae_mem (μ := μ) isClosed_diagonal h
