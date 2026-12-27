module

public import CoreLean.BlockPartition

/-!
# The scale of a site in the last domain

In Core `def:sequence`, `eq:layers`, the last domain of a sequence is itself a layer.
`Blocks.DomSeq.sc_eq_of_mem_of_succ_eq_empty` applies both to the fine points of a
torus sequence and to the domains of a localised sequence.
-/

@[expose] public section

namespace CoreLean.Blocks.DomSeq

/-- A site in `Ω_n` has scale `n` if the next domain is empty (Core, `eq:layers`). -/
theorem sc_eq_of_mem_of_succ_eq_empty {N : ℕ} [NeZero N] (D : DomSeq N) {n : ℕ} {x : Pt N}
    (hx : x ∈ D.Ω n) (hΩ : D.Ω (n + 1) = ∅) : D.sc x = n := by
  refine le_antisymm (not_lt.1 fun h ↦ ?_) ((D.mem_iff x n).1 hx)
  exact Set.notMem_empty x (hΩ ▸ (D.mem_iff x (n + 1)).2 h)

end CoreLean.Blocks.DomSeq
