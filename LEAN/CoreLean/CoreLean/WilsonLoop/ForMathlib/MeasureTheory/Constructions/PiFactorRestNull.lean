module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiFactor

/-!
# The rests of a set of positive measure are not null

A product factor `F` of a measure `μ` on `α` (`MeasureTheory.Measure.PiFactor`) splits `α` as the
coordinates `κ → β` times a rest with its own measure.  If a set `s` of points is not a null set,
neither is the set of the rests of its points; for a σ-finite rest measure it meets a measurable set
of finite measure in a set which is not null.  The set `s` need not be measurable.

## Main statements

* `MeasureTheory.Measure.PiFactor.measure_image_rest_ne_zero`
* `MeasureTheory.Measure.PiFactor.exists_measurableSet_inter_image_rest_ne_zero`

## Implementation notes

Mathlib candidate, with `MeasureTheory.Measure.PiFactor`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure.PiFactor

universe w u v x

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {β : Type v} [MeasurableSpace β]
  {ν : Measure β} {κ : Type x} [Fintype κ] {s : Set α}

/-- **The rests of the points of a set which is not null are not a null set.** -/
theorem measure_image_rest_ne_zero (F : PiFactor.{w} μ ν κ) (hs : μ s ≠ 0) :
    F.restMeasure ((fun a ↦ (F.equiv a).2) '' s) ≠ 0 :=
  have hF := quasiMeasurePreserving_snd.comp F.measurePreserving_equiv.quasiMeasurePreserving
  mt (fun h ↦ measure_mono_null (Set.subset_preimage_image _ s) (hF.preimage_null h)) hs

/-- **The rests of the points of a set which is not null meet some measurable set of finite measure
in a set which is not null**, for a σ-finite rest measure. -/
theorem exists_measurableSet_inter_image_rest_ne_zero (F : PiFactor.{w} μ ν κ)
    [SigmaFinite F.restMeasure] (hs : μ s ≠ 0) :
    ∃ R, MeasurableSet R ∧ F.restMeasure R < ∞ ∧
      F.restMeasure (R ∩ (fun a ↦ (F.equiv a).2) '' s) ≠ 0 := by
  obtain ⟨n, hn⟩ := (exists_measure_inter_spanningSets_pos _).2
    (pos_iff_ne_zero.2 (F.measure_image_rest_ne_zero hs))
  exact ⟨_, measurableSet_spanningSets _ n, measure_spanningSets_lt_top _ n,
    (Set.inter_comm _ _).subst (motive := fun t ↦ F.restMeasure t ≠ 0) hn.ne'⟩

end MeasureTheory.Measure.PiFactor
