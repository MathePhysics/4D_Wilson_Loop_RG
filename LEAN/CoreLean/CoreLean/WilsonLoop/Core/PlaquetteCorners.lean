module

public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The corners of a plaquette and its bonds

A plaquette is a condition on the domains of a sequence at its corners, and on the fields at its
bonds.  Every corner is an end of a bond, so that a statement on the bonds of a plaquette is one on
its corners.

## Main statements

* `CoreLean.WilsonLoop.exists_mem_bondsIn_plaqCorners`: every corner is an end of a bond.

## References

* Core, `def:regular-data`, `lem:layer-bonds`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- Every corner of a plaquette is an end of one of its bonds. -/
theorem exists_mem_bondsIn_plaqCorners {n : ℕ} [NeZero n] {y : Site n} {μ ν : Fin 4} {q : Site n}
    (hq : q ∈ plaqCorners y μ ν) :
    ∃ b ∈ bondsIn (plaqCorners y μ ν), q = b.2 ∨ q = b.2 + unit _ b.1 := by
  simp only [plaqCorners, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(μ, q), mem_bondsIn.2 (by simp [plaqCorners]), .inl rfl⟩
  · exact ⟨(μ, y), mem_bondsIn.2 (by simp [plaqCorners]), .inr rfl⟩
  · exact ⟨(ν, y), mem_bondsIn.2 (by simp [plaqCorners]), .inr rfl⟩
  · exact ⟨(ν, y + unit _ μ), mem_bondsIn.2 (by simp [plaqCorners]), .inr rfl⟩

end CoreLean.WilsonLoop
