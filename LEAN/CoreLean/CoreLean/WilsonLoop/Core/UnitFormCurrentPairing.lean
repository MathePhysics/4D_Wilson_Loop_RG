module

public import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The pairing with the current of a unit lattice

The second term of the form of the unit lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`, `eq:unit-form`) and the term of the first order of `eq:action-fluctuation` are the
same linear form `B ↦ ⟨H₁ B, 𝐉⟩` of the forms of the unit lattice, read on the bonds of the layers,
taken at `h C̃^{(2)}(B)` and at the constraint field respectively.  This file names it and writes
`eq:unit-form` with it.

## Main definitions

* `UnitFormData.currentPairing`: the linear form `B ↦ ⟨H₁ B, 𝐉⟩` of a unit lattice.

## Main statements

* `UnitFormData.unitFormCurrent_apply_eq_currentPairing`: the second term of the form of the unit
  lattice is `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩`.
* `UnitFormData.unitForm_self_eq_currentPairing`: `eq:unit-form` with the pairing with the current.

## References

* Core, `def:unit-form`, `eq:unit-form`, `eq:action-fluctuation`, `def:landau-operators`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace UnitFormData

open SequenceAverages ConcretePairing PairConcrete

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} (d : UnitFormData N L m)

/-- **The pairing `B ↦ ⟨H₁ B, 𝐉⟩`** (Core, `eq:action-fluctuation`, `eq:unit-form`) of a form
`B` of the unit lattice, read on the bonds of the layers (`d.embed`, `a_n⁻¹ B` on the layer `n`),
with the operator `H₁ = G₁Q^*(QG₁Q^*)⁻¹` and the current `𝐉` of the pair of the data. -/
def currentPairing : Form1 N (L * m) →ₗ[ℂ] ℂ :=
  (pairForm1 (aC d.S)).flip d.J ∘ₗ H1 d.S hG d.pair ∘ₗ d.embed

variable {hG d}

theorem currentPairing_apply (B : Form1 N (L * m)) :
    d.currentPairing hG B = pairForm1 (aC d.S) (H1 d.S hG d.pair (d.embed B)) d.J :=
  rfl

variable [NeZero (L * m)]

/-- **The second term of the form of the unit lattice is a pairing with the current**:
`⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` (`unitFormCurrent`). -/
theorem unitFormCurrent_apply_eq_currentPairing (B B' : Form1 N (L * m)) :
    unitFormCurrent hG d B B' =
      d.currentPairing hG (unitH d.r L d.config d.sets.coarse (unitC2Bilin d.r L d.config B B')) :=
  rfl

/-- **`eq:unit-form` with the pairing with the current**:
`⟨B, Δ^{(n)} B⟩ = ⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩ - 2 ⟨H_1 h C̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)`. -/
theorem unitForm_self_eq_currentPairing (B : Form1 N (L * m)) :
    unitForm hG d B B =
      unitFormBlock hG d B B -
        2 * d.currentPairing hG (unitH d.r L d.config d.sets.coarse (unitC2 d.r L d.config B)) +
        unitGaugeForm L d.config d.gaugeSites B B := by
  rw [unitForm_self, unitFormBlock_apply, currentPairing_apply]

end UnitFormData

end CoreLean.WilsonLoop
