module

public import CoreLean.WilsonLoop.Core.UnitFormWith

/-!
# The form of the unit lattice at the current `0`

At the current `j = 0` the second term `⟨H₁ h C̃^{(2)}(B, B'), j⟩` of the form `eq:unit-form` of the
unit lattice (Core `def:unit-form`(ii)) vanishes, whatever the operator `H₁`, so that the sum of
the terms is the block term plus the gauge-fixing term.

## Main statements

* `unitFormCurrentWith_zero`: the current term vanishes at `j = 0`.
* `unitFormSumWith_zero`: `β = ⟨B, Bop B'⟩ + 𝐆^{(2)}(B, B')` at `j = 0`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open SequenceIndex SequenceAverages

variable {N L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)
  (Bop : Module.End ℂ (LBond d.S → Matrix (Fin N) (Fin N) ℂ))
  (H₁ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S))

/-- **The current term vanishes at the current `0`** (Core `eq:unit-form`):
`⟨H₁ h C̃^{(2)}(B, B'), 0⟩ = 0`. -/
@[simp]
theorem unitFormCurrentWith_zero : unitFormCurrentWith d H₁ 0 = 0 := by
  ext B B'
  simp [unitFormCurrentWith_apply]

/-- **At the current `0` the sum of the terms is the block term plus the gauge-fixing term**
(Core `eq:unit-form`). -/
@[simp]
theorem unitFormSumWith_zero :
    unitFormSumWith d Bop H₁ 0 =
      unitFormBlockWith d Bop + unitGaugeForm L d.config d.gaugeSites := by
  simp [unitFormSumWith]

end CoreLean.WilsonLoop
