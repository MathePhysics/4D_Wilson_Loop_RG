module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exchanging the first two factors of a triple product of measures

The map `(a, b, c) ↦ (b, a, c)` carries `μ ⊗ ν ⊗ ρ` to `ν ⊗ μ ⊗ ρ`.

## Main definitions

* `MeasurableEquiv.prodLeftComm`: the map, as a measurable equivalence.

## Main statements

* `MeasureTheory.measurePreserving_prodLeftComm`: it is measure preserving.

## Implementation notes

A Mathlib candidate: the equivalence for `Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean`,
after `MeasurableEquiv.prodAssoc`, and the statement for `Mathlib/MeasureTheory/Measure/Prod.lean`,
after `MeasureTheory.measurePreserving_prodAssoc`.  Both are composed of Mathlib's exchange
(`MeasurableEquiv.prodComm`) and reassociation (`MeasurableEquiv.prodAssoc`) of a product.
-/

@[expose] public section

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- **The exchange of the first two factors of a triple product**, `(a, b, c) ↦ (b, a, c)`. -/
def MeasurableEquiv.prodLeftComm : α × β × γ ≃ᵐ β × α × γ :=
  (prodAssoc.symm.trans (prodComm.prodCongr (.refl γ))).trans prodAssoc

@[simp]
theorem MeasurableEquiv.prodLeftComm_apply (p : α × β × γ) :
    prodLeftComm p = (p.2.1, p.1, p.2.2) :=
  rfl

@[simp]
theorem MeasurableEquiv.symm_prodLeftComm :
    (prodLeftComm : α × β × γ ≃ᵐ β × α × γ).symm = prodLeftComm :=
  rfl

namespace MeasureTheory

/-- **The exchange of the first two factors of a triple product preserves the product measures.** -/
theorem measurePreserving_prodLeftComm (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving MeasurableEquiv.prodLeftComm (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  ((measurePreserving_prodAssoc ν μ ρ).comp
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (.id ρ))).comp
      (measurePreserving_prodAssoc μ ν ρ).symm

end MeasureTheory
