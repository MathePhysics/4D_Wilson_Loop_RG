module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# A map made measurable by a junk value

For a map `f : α → β` between measurable spaces and a value `b : β`, `measurableOrConst f b` is
`f` if `f` is measurable and the constant map `b` otherwise.  It is measurable without any
hypothesis (`measurable_measurableOrConst`), and it is `f` whenever `f` is measurable
(`measurableOrConst_of_measurable`).

This is the device by which a structure with a measurability field can be built from a map whose
measurability is a theorem with hypotheses (for instance a map which picks a unique minimiser,
whose uniqueness is a theorem): the structure takes `measurableOrConst f b`, its measurability
field is proved outright, and the identification with `f` is a separate statement which carries
the hypotheses.  It is the pattern of Mathlib's `MeasureTheory.integral`, which is defined as the
Bochner integral for an integrable function and as `0` otherwise.

## Main definitions

* `measurableOrConst f b`: `f` if `f` is measurable, the constant map `b` otherwise.

## Main statements

* `measurable_measurableOrConst`: `measurableOrConst f b` is measurable.
* `measurableOrConst_of_measurable`: it is `f` if `f` is measurable.
* `measurableOrConst_of_not_measurable`: it is the constant map `b` otherwise.
* `measurableOrConst_mem`: its values lie in a set which contains the values of `f` and `b`.
* `measurableOrConst_apply_eq_of_comp`: it is invariant under a map `φ` under which `f` is, with
  no measurability of `φ`.
* `measurableOrConst_apply_congr`: it takes equal values where `f` does.
-/

@[expose] public section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

open Classical in
/-- **`f` if it is measurable, the constant map `b` otherwise**: a measurable map
(`measurable_measurableOrConst`) which is `f` whenever `f` is measurable
(`measurableOrConst_of_measurable`). -/
noncomputable def measurableOrConst (f : α → β) (b : β) : α → β :=
  if Measurable f then f else fun _ ↦ b

/-- `measurableOrConst f b` is `f` if `f` is measurable. -/
theorem measurableOrConst_of_measurable {f : α → β} (hf : Measurable f) (b : β) :
    measurableOrConst f b = f := by
  simp [measurableOrConst, hf]

/-- `measurableOrConst f b` is the constant map `b` if `f` is not measurable. -/
theorem measurableOrConst_of_not_measurable {f : α → β} (hf : ¬Measurable f) (b : β) :
    measurableOrConst f b = fun _ ↦ b := by
  simp [measurableOrConst, hf]

/-- **`measurableOrConst f b` is measurable**, with no hypothesis on `f`. -/
@[fun_prop]
theorem measurable_measurableOrConst (f : α → β) (b : β) : Measurable (measurableOrConst f b) := by
  by_cases hf : Measurable f
  · rwa [measurableOrConst_of_measurable hf]
  · rw [measurableOrConst_of_not_measurable hf]
    exact measurable_const

/-- `measurableOrConst f b` is `f` iff `f` is measurable. -/
theorem measurableOrConst_eq_self_iff {f : α → β} {b : β} :
    measurableOrConst f b = f ↔ Measurable f :=
  ⟨fun h ↦ h ▸ measurable_measurableOrConst f b, fun hf ↦ measurableOrConst_of_measurable hf b⟩

/-- **The values of `measurableOrConst f b` lie in a set `s`** which contains the values of `f`
and `b`. -/
theorem measurableOrConst_mem {f : α → β} {b : β} {s : Set β} (hf : ∀ x, f x ∈ s) (hb : b ∈ s)
    (x : α) : measurableOrConst f b x ∈ s := by
  by_cases h : Measurable f
  · rw [measurableOrConst_of_measurable h]
    exact hf x
  · rw [measurableOrConst_of_not_measurable h]
    exact hb

/-- **`measurableOrConst f b` is invariant under a map `φ` under which `f` is invariant**, with no
measurability hypothesis on `f` or `φ`. -/
theorem measurableOrConst_apply_eq_of_comp {f : α → β} {b : β} {φ : α → α}
    (h : ∀ x, f (φ x) = f x) (x : α) :
    measurableOrConst f b (φ x) = measurableOrConst f b x := by
  by_cases hf : Measurable f
  · simp only [measurableOrConst_of_measurable hf, h]
  · simp only [measurableOrConst_of_not_measurable hf]

/-- **`measurableOrConst f b` takes equal values where `f` does**, with no measurability
hypothesis on `f`. -/
theorem measurableOrConst_apply_congr {f : α → β} {b : β} {x y : α} (h : f x = f y) :
    measurableOrConst f b x = measurableOrConst f b y := by
  by_cases hf : Measurable f
  · simp only [measurableOrConst_of_measurable hf, h]
  · simp only [measurableOrConst_of_not_measurable hf]
