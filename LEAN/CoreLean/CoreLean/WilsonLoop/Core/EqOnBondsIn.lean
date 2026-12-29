module

public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# Circulation of forms agreeing on the bonds of a set

## Main statements

* `EqOnBondsIn.circG_eq` localises the circulation to the corners of a plaquette.

## Implementation notes

Keeping this part of the `EqOnBondsIn` API here leaves the definition in
`RegularFields` independent of the unit form.

## References

Core, `lem:averaged-plaquettes`, `lem:free-hessian`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedUnit

/-- The circulation only reads the four bonds of the plaquette (Core
`lem:averaged-plaquettes`, `lem:free-hessian`). -/
theorem EqOnBondsIn.circG_eq {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    {A B : Fin 4 → Site n → E} {X : Finset (Site n)} (h : EqOnBondsIn X A B)
    {x : Site n} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) :
    circG A μ ν x = circG B μ ν x := by
  obtain ⟨hx, hμ, hν, hμν⟩ := plaqCorners_subset_iff.mp hp
  have hνμ : x + unit n ν + unit n μ ∈ X := by rwa [add_right_comm]
  rw [circG, circG, h (μ, x) (mem_bondsIn.mpr ⟨hx, hμ⟩),
    h (ν, x) (mem_bondsIn.mpr ⟨hx, hν⟩),
    h (ν, x + unit _ μ) (mem_bondsIn.mpr ⟨hμ, hμν⟩),
    h (μ, x + unit _ ν) (mem_bondsIn.mpr ⟨hν, hνμ⟩)]

end CoreLean.WilsonLoop
