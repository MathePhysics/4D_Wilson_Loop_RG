module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exchanging two almost everywhere quantifiers for an equation

`MeasureTheory.Measure.ae_ae_comm` exchanges `∀ᵐ x, ∀ᵐ y` and `∀ᵐ y, ∀ᵐ x` for a measurable
relation.  This file has it for a relation whose set is only null measurable, and so for the
equality of two almost everywhere strongly measurable functions on the product.

## Main statements

* `MeasureTheory.NullMeasurableSet.ae_ae_comm`: the exchange for a null measurable relation.
* `MeasureTheory.AEStronglyMeasurable.ae_ae_eq_comm`: the exchange for `f (x, y) = g (x, y)`.

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Prod.lean`, next to
`MeasureTheory.Measure.ae_ae_comm`.
-/

@[expose] public section

namespace MeasureTheory

open Measure Filter

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν]

/-- **Two almost everywhere quantifiers over a null measurable relation can be exchanged**
(`MeasureTheory.Measure.ae_ae_comm` for a measurable relation). -/
theorem NullMeasurableSet.ae_ae_comm {p : α → β → Prop}
    (h : NullMeasurableSet {x : α × β | p x.1 x.2} (μ.prod ν)) :
    (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p x y) ↔ ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p x y := by
  obtain ⟨t, ht, hpt⟩ := h
  have hpt' : ∀ᵐ z ∂μ.prod ν, p z.1 z.2 ↔ z ∈ t := hpt.mem_iff
  have h₁ := ae_ae_of_ae_prod hpt'
  have h₂ := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hpt')
  calc (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p x y)
      ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ t :=
        eventually_congr (h₁.mono fun _ hx ↦ eventually_congr hx)
    _ ↔ ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∈ t := Measure.ae_ae_comm ht
    _ ↔ ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p x y :=
        eventually_congr (h₂.mono fun _ hy ↦ eventually_congr (hy.mono fun _ h ↦ h.symm))

/-- **Two almost everywhere quantifiers over an equation can be exchanged**, if both sides are
almost everywhere strongly measurable on the product. -/
theorem AEStronglyMeasurable.ae_ae_eq_comm [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    {f g : α → β → E} (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν))
    (hg : AEStronglyMeasurable (Function.uncurry g) (μ.prod ν)) :
    (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f x y = g x y) ↔ ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f x y = g x y :=
  (hf.nullMeasurableSet_eq_fun hg).ae_ae_comm

end MeasureTheory
