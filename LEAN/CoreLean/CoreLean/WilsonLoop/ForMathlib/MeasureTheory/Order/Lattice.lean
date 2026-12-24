module

public import Mathlib.MeasureTheory.Order.Lattice

@[expose] public section

/-!
# Measurability of the supremum of a finite family

Mathlib proves the measurability of `Finset.sup'` over a nonempty finset
(`Finset.measurable_sup'`).  In a lattice with a bottom element the supremum `Finset.sup` over any
finset is measurable as well: the supremum over the empty finset is the constant `⊥`.

## Main results

* `Finset.measurable_sup`: `s.sup f` is measurable when every `f i`, `i ∈ s`, is.
* `Finset.measurable_sup_apply`: the same for `x ↦ s.sup fun i ↦ f i x`.

A Mathlib candidate, for `Mathlib/MeasureTheory/Order/Lattice.lean`, after
`Finset.measurable_sup'`.
-/

variable {α δ ι : Type*} [MeasurableSpace α] [MeasurableSpace δ] [SemilatticeSup α] [OrderBot α]
  [MeasurableSup₂ α] {s : Finset ι} {f : ι → δ → α}

/-- The supremum of finitely many measurable functions is measurable. -/
@[fun_prop]
theorem Finset.measurable_sup (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (s.sup f) :=
  Finset.sup_induction (p := Measurable) measurable_const (fun _ h _ h' ↦ h.sup h') hf

/-- The supremum of finitely many measurable functions is measurable, pointwise. -/
@[fun_prop]
theorem Finset.measurable_sup_apply (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup fun i ↦ f i x := by
  convert Finset.measurable_sup hf using 1
  ext x
  rw [Finset.sup_apply]
