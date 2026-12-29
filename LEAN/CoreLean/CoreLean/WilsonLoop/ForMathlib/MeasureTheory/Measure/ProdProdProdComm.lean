module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdLeftComm

/-!
# Exchanging the middle factors of a product of two pairs of measures

The map `((a, b), (c, d)) ↦ ((a, c), (b, d))` carries `(μ ⊗ ν) ⊗ (ρ ⊗ σ)` to `(μ ⊗ ρ) ⊗ (ν ⊗ σ)`.

## Main definitions

* `MeasurableEquiv.prodProdProdComm`: the map, as a measurable equivalence.

## Main statements

* `MeasureTheory.measurePreserving_prodProdProdComm`: it is measure preserving.

## Implementation notes

A Mathlib candidate: the equivalence for `Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean`,
the measurable form of `Equiv.prodProdProdComm`, and the statement for
`Mathlib/MeasureTheory/Measure/Prod.lean`, whose proof composes the reassociation
`MeasurableEquiv.prodAssoc` and the exchange `MeasurableEquiv.prodLeftComm`.
-/

@[expose] public section

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- **The exchange of the middle factors**, `((a, b), (c, d)) ↦ ((a, c), (b, d))`. -/
def MeasurableEquiv.prodProdProdComm : (α × β) × γ × δ ≃ᵐ (α × γ) × β × δ where
  toEquiv := Equiv.prodProdProdComm α β γ δ
  measurable_toFun := by
    dsimp [Equiv.prodProdProdComm]
    fun_prop
  measurable_invFun := by
    dsimp [Equiv.prodProdProdComm]
    fun_prop

@[simp]
theorem MeasurableEquiv.prodProdProdComm_apply (p : (α × β) × γ × δ) :
    prodProdProdComm p = ((p.1.1, p.2.1), p.1.2, p.2.2) :=
  rfl

namespace MeasureTheory

/-- **The exchange of the middle factors preserves the product measures.** -/
theorem measurePreserving_prodProdProdComm (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    (σ : Measure δ) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving MeasurableEquiv.prodProdProdComm ((μ.prod ν).prod (ρ.prod σ))
      ((μ.prod ρ).prod (ν.prod σ)) :=
  (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm.comp
    (((MeasurePreserving.id μ).prod (measurePreserving_prodLeftComm ν ρ σ)).comp
      (measurePreserving_prodAssoc μ ν (ρ.prod σ)))

end MeasureTheory
