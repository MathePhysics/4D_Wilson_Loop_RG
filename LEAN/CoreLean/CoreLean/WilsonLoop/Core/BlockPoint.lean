module

public import CoreLean.LocalUnitsSource
public import CoreLean.RetainedAdmissibleSize
public import CoreLean.SFFarTerm

/-!
# The point of `𝐁` whose block contains a site

Every site `x` of the fine lattice of a sequence of domains lies in the block `Δ(y)` of exactly one
point `y` of `𝐁` (Core, the remark after `def:sequence`; the blocks `Δ(y)` of `eq:cells`): the
centre `bc(x)` of its block.  The bounds of the Core which are stated at a site through its block,
such as `eq:comparison`, read this point.

## Main definitions

* `CoreLean.WalkFamilies.blockPoint`: the point of `𝐁` whose block contains a site.

## Main statements

* `CoreLean.WalkFamilies.mem_blockOf_blockPoint`, `….mem_blockTilde_blockPoint`: a site lies in
  the block and in the enlarged block of its point of `𝐁`.
* `CoreLean.WalkFamilies.exists_mem_Δy_blockPoint`: the same block in upstream's enumeration
  `SequenceIndex.BPt` of the points of `𝐁`.

## References

* Core, `def:sequence`, `eq:cells`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices

namespace WalkFamilies

open SeqDom SequenceAverages WalkLocal Transports SmallFieldBlocks SFBounds

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The point of `𝐁` whose block contains a site** (Core, the remark after `def:sequence`: the
point `y(x)` of `𝐁` with `x ∈ Δ(y(x))`, the blocks `Δ(y)` of `eq:cells`): its block centre
`bc(x)`. -/
def blockPoint (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩

@[simp]
theorem blockPoint_coe (x : Fine) : (blockPoint x).1 = bc S.toDomSeq x :=
  rfl

/-- A site lies in the block `Δ(y)` of its point `y` of `𝐁`. -/
theorem mem_blockOf_blockPoint (x : Fine) : x ∈ blockOf (blockPoint x) :=
  mem_blk_bc S x

/-- A site lies in the enlarged block `Δ̃(y)` of its point `y` of `𝐁`. -/
theorem mem_blockTilde_blockPoint (x : Fine) : x ∈ blockTilde (blockPoint x) := by
  change Blocks.dinf x (bc S.toDomSeq x) < S.L ^ S.toDomSeq.sc (bc S.toDomSeq x)
  rw [sc_bc]
  exact dinf_bc_lt x

/-- **The point of `𝐁` of a site in the enumeration `BPt`** (Core, the remark after `def:sequence`):
the site lies in the cell of a point `p` of the enumeration of its scale, and `blockPoint x` is the
point of `𝐁` at the centre of that cell. -/
theorem exists_mem_Δy_blockPoint (x : Fine) : ∃ p : SequenceIndex.BPt S, S.ef x ∈ S.Δy p.val ∧
    p.val.1 = S.toDomSeq.sc x ∧ ∀ y : Bp S, S.ef y.val = p.val.2 → y = blockPoint x := by
  obtain ⟨y, hy, hsc, hx⟩ :=
    RetainedGauge.determiningBlock_fine_centre S (RetainedGauge.determiningBlockOfFine S x)
  have hxy := hx x (RetainedGauge.mem_determiningBlockOfFine S x)
  refine ⟨_, RetainedGauge.mem_determiningBlockOfFine S x, ?_, fun y' hy' ↦ Subtype.ext ?_⟩
  · rw [← hsc, ← hxy, sc_bc]
  · exact ((crd_zero_emb S _).symm.trans ((congrArg (crd S 0) (hy'.trans hy.symm)).trans
      (crd_zero_emb S _))).trans hxy.symm

end WalkFamilies

end CoreLean
