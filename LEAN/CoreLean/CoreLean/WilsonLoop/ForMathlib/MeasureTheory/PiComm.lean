module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

/-!
# Exchanging the two factors of an iterated finite product of measures

The order of the two factors of an iterated finite product of measures does not matter:
`Function.swap` carries `∏_a ∏_b μ a b` to `∏_b ∏_a μ a b`
(`MeasureTheory.measurePreserving_piComm`).  The proof goes through the product over the sigma
type, by currying (`MeasureTheory.measurePreserving_piCurry`, `ForMathlib/MeasureTheory/ProductPi`)
and reindexing.

## Main definitions

* `MeasurableEquiv.piComm Y`: `Function.swap` as a measurable equivalence
  `(∀ a b, Y a b) ≃ᵐ (∀ b a, Y a b)`, the measurable form of `Equiv.piComm`.

## Main statements

* `MeasureTheory.measurePreserving_piComm`: `Function.swap` carries `∏_a ∏_b μ a b` to
  `∏_b ∏_a μ a b`.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Constructions/Pi.lean` next to
`measurePreserving_piCongrLeft`.
-/

@[expose] public section

namespace MeasurableEquiv

variable {α β : Type*} (Y : α → β → Type*) [∀ a b, MeasurableSpace (Y a b)]

/-- Swapping the two arguments of a function of two variables (`Function.swap`), as a measurable
equivalence. -/
def piComm : (∀ a b, Y a b) ≃ᵐ (∀ b a, Y a b) where
  toEquiv := Equiv.piComm Y
  measurable_toFun := measurable_pi_iff.2 fun b ↦ measurable_pi_iff.2 fun a ↦
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  measurable_invFun := measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
    (measurable_pi_apply a).comp (measurable_pi_apply b)

@[simp]
theorem coe_piComm : ⇑(piComm Y) = Function.swap :=
  rfl

@[simp]
theorem piComm_symm : (piComm Y).symm = piComm (Function.swap Y) :=
  rfl

end MeasurableEquiv

namespace MeasureTheory

variable {α β : Type*} [Fintype α] [Fintype β] {Y : α → β → Type*}
  [∀ a b, MeasurableSpace (Y a b)]

/-- **The factors of an iterated finite product of measures commute**: `Function.swap` carries
`∏_a ∏_b μ a b` to `∏_b ∏_a μ a b`. -/
theorem measurePreserving_piComm (μ : ∀ a b, Measure (Y a b)) [∀ a b, SigmaFinite (μ a b)] :
    MeasurePreserving (MeasurableEquiv.piComm Y)
      (Measure.pi fun a ↦ Measure.pi fun b ↦ μ a b)
      (Measure.pi fun b ↦ Measure.pi fun a ↦ μ a b) := by
  -- the exchange of the two coordinates of the sigma type
  let e : (Σ _ : α, β) ≃ Σ _ : β, α :=
    (Equiv.sigmaEquivProd α β).trans ((Equiv.prodComm α β).trans (Equiv.sigmaEquivProd β α).symm)
  exact (measurePreserving_piCurry fun b a ↦ μ a b).comp
    ((measurePreserving_piCongrLeft (α := fun q : Σ _ : β, α ↦ Y q.2 q.1)
      (fun q ↦ μ q.2 q.1) e).comp ((measurePreserving_piCurry μ).symm _))

end MeasureTheory
