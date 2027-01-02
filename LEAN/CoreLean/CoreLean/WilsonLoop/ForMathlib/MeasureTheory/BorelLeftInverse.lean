module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Borel left inverses of injective Borel maps

* `MeasurableSet.exists_measurable_leftInvOn`: a measurable map of a standard Borel space which is
  injective on a measurable set has a measurable left inverse there, defined everywhere. This is
  the Lusin–Souslin theorem (`Measurable.measurableEmbedding`) in the form of a reading map.

## References

* [A. S. Kechris, *Classical descriptive set theory*][kechris1995], Corollary 15.2.
-/

public section

open Set

/-- **The Borel left inverse of an injective Borel map** (the Lusin–Souslin theorem): a measurable
map `f` which is injective on a measurable set `s` of a standard Borel space has a measurable left
inverse on `s`, defined on the whole target. -/
theorem MeasurableSet.exists_measurable_leftInvOn {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y} (hf : Measurable f) (hinj : InjOn f s) :
    ∃ r : Y → X, Measurable r ∧ LeftInvOn r f s := by
  have : StandardBorelSpace s := hs.standardBorel
  obtain ⟨r, hr, h⟩ := ((hf.comp measurable_subtype_coe).measurableEmbedding
    (injOn_iff_injective.1 hinj)).exists_measurable_extend measurable_subtype_coe
      fun _ ↦ inferInstance
  exact ⟨r, hr, fun x hx ↦ congrFun h ⟨x, hx⟩⟩
