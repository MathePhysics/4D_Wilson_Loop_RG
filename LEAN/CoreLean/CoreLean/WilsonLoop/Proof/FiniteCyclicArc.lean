module

public import CoreLean.WilsonLoop.Core.InsertionGroups

/-!
# Finiteness of cyclic arcs — [WL] `def:groups-of-step`
-/

@[expose] public section

namespace CoreLean.WilsonLoop

instance CyclicArc.instFinite (P : ℕ) : Finite (CyclicArc P) :=
  Finite.of_injective (fun a : CyclicArc P ↦ (a.start, (⟨a.len, Nat.lt_succ_of_le a.len_le⟩ :
    Fin (P + 1)))) fun a b h ↦ by
      cases a
      cases b
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

end CoreLean.WilsonLoop
