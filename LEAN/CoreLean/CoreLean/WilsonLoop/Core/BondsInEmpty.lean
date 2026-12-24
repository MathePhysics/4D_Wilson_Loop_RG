module

public import CoreLean.WilsonLoop.Core.RegularFields

@[expose] public section

/-!
# No bonds or plaquettes in the empty set

The empty set of sites contains no bond (`bondsIn_empty`) and no plaquette
(`plaquettesIn_empty`).  The conditions of the regular fields (Core, `def:regular-fields`) on the
domain `Ω_j` of a scale beyond the last are therefore vacuous.

## Main statements

* `CoreLean.WilsonLoop.bondsIn_empty`, `CoreLean.WilsonLoop.plaquettesIn_empty`.
-/

namespace CoreLean.WilsonLoop

variable {n : ℕ} [NeZero n]

/-- The empty set of sites contains no bond. -/
@[simp]
theorem bondsIn_empty : bondsIn (∅ : Finset (Site n)) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hb ↦ Finset.notMem_empty _ (mem_bondsIn.1 hb).1

/-- The empty set of sites contains no plaquette. -/
@[simp]
theorem plaquettesIn_empty : plaquettesIn (∅ : Finset (Site n)) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hp ↦
    Finset.notMem_empty _ ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _))

end CoreLean.WilsonLoop
