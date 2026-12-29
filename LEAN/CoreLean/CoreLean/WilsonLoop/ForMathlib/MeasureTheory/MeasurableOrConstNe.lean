module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConst

/-!
# The values of the measurable form of a map

`measurableOrConst f b` is `f` if `f` is measurable and the constant map `b` otherwise.  So at each
point its value is that of `f` or `b`, and where it is not `b`, neither is `f`, with no
measurability of `f`.

## Main statements

* `measurableOrConst_apply_eq_or`: `measurableOrConst f b x` is `f x` or `b`.
* `apply_ne_of_measurableOrConst_ne`: if `measurableOrConst f b x ≠ b`, then `f x ≠ b`.

## Implementation notes

The lemmas belong to `ForMathlib/MeasureTheory/MeasurableOrConst.lean`; they are here to spare the
many dependents of that file a rebuild.
-/

@[expose] public section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **The value of `measurableOrConst f b` at a point is that of `f` or `b`**, with no measurability
hypothesis on `f`. -/
theorem measurableOrConst_apply_eq_or (f : α → β) (b : β) (x : α) :
    measurableOrConst f b x = f x ∨ measurableOrConst f b x = b := by
  by_cases hf : Measurable f
  · exact .inl (congrFun (measurableOrConst_of_measurable hf b) x)
  · exact .inr (congrFun (measurableOrConst_of_not_measurable hf b) x)

/-- **Where `measurableOrConst f b` is not `b`, neither is `f`**, with no measurability hypothesis
on `f`.  For `b = 0`: `f` does not vanish where its measurable form does not. -/
theorem apply_ne_of_measurableOrConst_ne {f : α → β} {b : β} {x : α}
    (h : measurableOrConst f b x ≠ b) : f x ≠ b :=
  (measurableOrConst_apply_eq_or f b x).resolve_right h ▸ h
