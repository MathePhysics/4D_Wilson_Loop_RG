module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

/-!
# Maps measurable on a set, and maps continuous on a set, composed

A map `g : α → X` which is measurable on a set `t` (that is, `t.domRestrict g` is measurable) and
sends `t` into a set `s`, followed by a map `f : X → Y` measurable on `s`, is measurable on `t`.
If `f` is only continuous on `s`, it is measurable on `s` for the Borel σ-algebras, and so the
composition is measurable on `t`.  This is how a map defined everywhere but meaningful only on a
domain (a chart, a fixed point, a minimiser read off its domain) is shown measurable on it, without
any statement about its junk values off the domain.

Mathlib has the case `g = id` (`ContinuousOn.domRestrict` with `Continuous.measurable`, and
`ContinuousOn.aemeasurable` for the restricted measure).

## Main statements

* `Measurable.domRestrict_comp`: a map measurable on `s` after a map measurable on `t` with values
  in `s` is measurable on `t`; `Measurable.aemeasurable_restrict_comp`: its form for the measure
  restricted to a measurable `t`.
* `ContinuousOn.measurable_domRestrict_comp`: the same, for a map continuous on `s`.
* `ContinuousOn.aemeasurable_comp`: its form for the measure restricted to a measurable `t`.
-/

open MeasureTheory Set

variable {α X Y : Type*} [MeasurableSpace α] [MeasurableSpace X] [MeasurableSpace Y]
  {f : X → Y} {s : Set X} {g : α → X} {t : Set α}

/-- **A map measurable on `s` after a map measurable on `t` with values in `s` is measurable on
`t`.** -/
theorem Measurable.domRestrict_comp (hf : Measurable (s.domRestrict f))
    (hg : Measurable (t.domRestrict g)) (hgt : MapsTo g t s) :
    Measurable (t.domRestrict (f ∘ g)) :=
  hf.comp (f := hgt.restrict g t s) hg.subtype_mk

/-- **A map measurable on `s` after a map measurable on a measurable set `t` with values in `s` is
a.e.-measurable for the measure restricted to `t`.** -/
theorem Measurable.aemeasurable_restrict_comp {μ : Measure α} (hf : Measurable (s.domRestrict f))
    (ht : MeasurableSet t) (hg : Measurable (t.domRestrict g)) (hgt : MapsTo g t s) :
    AEMeasurable (f ∘ g) (μ.restrict t) :=
  aemeasurable_restrict_of_measurable_subtype ht (hf.domRestrict_comp hg hgt)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [BorelSpace Y]

/-- **A map continuous on `s` after a map measurable on `t` with values in `s` is measurable on
`t`**, for the Borel σ-algebras. -/
theorem ContinuousOn.measurable_domRestrict_comp (hf : ContinuousOn f s)
    (hg : Measurable (t.domRestrict g)) (hgt : MapsTo g t s) :
    Measurable (t.domRestrict (f ∘ g)) :=
  hf.domRestrict.measurable.domRestrict_comp hg hgt

/-- **A map continuous on `s` after a map measurable on a measurable set `t` with values in `s`
is a.e.-measurable for the measure restricted to `t`.**  The case `g = id` is Mathlib's
`ContinuousOn.aemeasurable`. -/
theorem ContinuousOn.aemeasurable_comp {μ : Measure α} (hf : ContinuousOn f s)
    (ht : MeasurableSet t) (hg : Measurable (t.domRestrict g)) (hgt : MapsTo g t s) :
    AEMeasurable (f ∘ g) (μ.restrict t) :=
  hf.domRestrict.measurable.aemeasurable_restrict_comp ht hg hgt
