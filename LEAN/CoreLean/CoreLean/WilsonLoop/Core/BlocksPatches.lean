import CoreLean.BlockPartition

/-!
# Additions to upstream's lattice model of the sequences of domains

Lemmas in upstream's namespace `CoreLean.Blocks` (`CoreLean/BlockLattice.lean`,
`CoreLean/BlockPartition.lean`) which upstream does not state and which our bridge to
`CoreLean.Blocks.DomSeq` uses.  They are kept together, with no dependency on our folder, so
that they can be offered upstream (to `BlockPartition.lean`) as they are.

## Main results

* `CoreLean.Blocks.inLat_cen`: the point `cen L j x` whose cell contains `x` is a point of
  `T^{(j)}` (`def:lattices`(ii), (iii)).
* `CoreLean.Blocks.cen_eq_self_iff`: a fine point is the centre of its cell of scale `j` if and
  only if it is a point of `T^{(j)}`.
* `CoreLean.Blocks.DomSeq.mem_B`: the determining set `𝐁` (`def:sequence`, `eq:layers`) consists
  of the points `y ∈ T^{(j(y))}`.
-/

open Finset

namespace CoreLean

namespace Blocks

variable {N : ℕ} [NeZero N]

/-- The point `cen L j x` of the cell of scale `j` containing `x` is a point of `T^{(j)}`
(Core, `def:lattices`(ii), (iii)). -/
theorem inLat_cen (L j : ℕ) (x : Pt N) : InLat L j (cen L j x) :=
  fun ν => cen1_isMul j (x ν)

/-- A fine point is the centre of its cell of scale `j` if and only if it is a point of `T^{(j)}`
(Core, `def:lattices`(ii), (iii)). -/
theorem cen_eq_self_iff {L j : ℕ} (hL : Odd L) (hj : L ^ j ∣ N) {x : Pt N} :
    cen L j x = x ↔ InLat L j x :=
  ⟨fun h => h ▸ inLat_cen L j x, fun h => funext fun ν =>
    (eq_cen1 hL hj (h ν) (by rw [sub_self, cd_zero]; exact Nat.zero_le _)).symm⟩

namespace DomSeq

/-- A point lies in the determining set `𝐁 = ⨆_j Γ_j` of a sequence of domains if and only if it
is a point of `T^{(j)}` for its scale `j` (Core, `def:sequence`, `eq:layers`). -/
theorem mem_B {T : DomSeq N} {y : Pt N} : y ∈ T.B ↔ InLat T.L (T.sc y) y := by
  simp [B]

end DomSeq

end Blocks

end CoreLean
