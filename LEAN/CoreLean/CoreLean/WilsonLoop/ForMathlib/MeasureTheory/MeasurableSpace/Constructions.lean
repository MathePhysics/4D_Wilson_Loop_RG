module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable sets given by a condition on a measurable set

* `MeasurableSet.setOf_mem_and`: `{a | a ∈ s ∧ p a}` is measurable if `s` is and `p` is a measurable
  condition on the points of `s`.
-/

public section

/-- The points of a measurable set `s` at which `p` holds form a measurable set, if they form one in
the subtype of `s`: the measurability of `p` is needed on `s` only. -/
theorem MeasurableSet.setOf_mem_and {α : Type*} [MeasurableSpace α] {s : Set α} {p : α → Prop}
    (hs : MeasurableSet s) (hp : MeasurableSet {a : s | p a}) : MeasurableSet {a | a ∈ s ∧ p a} :=
  (congrArg MeasurableSet (Subtype.image_preimage_coe s {a | p a})).mp (hs.subtype_image hp)
