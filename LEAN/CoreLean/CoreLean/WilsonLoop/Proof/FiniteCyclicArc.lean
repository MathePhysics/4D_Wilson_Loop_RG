module

public import CoreLean.WilsonLoop.Core.InsertionGroups

/-!
# Finiteness of cyclic arcs — [WL] `def:groups-of-step`
-/

@[expose] public section

namespace CoreLean.WilsonLoop

instance CyclicArc.instFinite (P : ℕ) : Finite (CyclicArc P) :=
  Finite.of_injective (fun a : CyclicArc P ↦ (a.start, (⟨a.len, Nat.lt_succ_of_le a.len_le⟩ :
    Fin (P + 1)))) fun _ _ h ↦ by
      obtain ⟨hs, hl⟩ := Prod.mk.inj h
      exact CyclicArc.ext hs (Fin.mk.inj hl)

end CoreLean.WilsonLoop
