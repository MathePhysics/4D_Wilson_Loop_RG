module

public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.SitesWithBlocksIn
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# Blocks of a domain sequence and cells of the grid

For a run of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`, `def:grids`),
the fine sites of the closed cube of side `a_n` about a level point are the sites of its cell.

## Main definitions

* `CoreLean.WilsonLoop.Scales.torusSeqDom` has the whole torus as its only domain.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.cast_mem_blockN_iff` identifies the blocks of a domain
  sequence with grid cells.
* `CoreLean.WilsonLoop.Scales.cOf_cast` identifies the integer coordinates of a transported site.
* `CoreLean.WilsonLoop.Scales.baseOf_val_self` recovers the site from these coordinates at
  its own level.
* `CoreLean.WilsonLoop.Scales.cast_mem_sitesWithBlocksIn_iff` transfers containment of a block
  to cell inclusion.
* `CoreLean.WilsonLoop.Scales.cast_mem_bondsIn_sitesWithBlocksIn_iff` gives the corresponding
  criterion for both ends of a bond in terms of `bondCells`.

## Implementation notes

The block of a level point is defined by a distance on the torus. We use
`DomainSeq.levelPoint_cast` and `DomainSeq.ef_eq_emb` to identify the two embeddings and
`Scales.emb_mem_cell_centre_iff` for the distance criterion on the grid.

## References

* Core, `def:lattices`, `def:grids`, `def:bonds`, `prop:relative-average-order`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages LevelsBridge RetainedUnit

/-- The block of a level point in a domain sequence is the grid cell of that point
(Core, `def:lattices`, `def:grids`). Both are cut out by the closed cube of side `a_n`. -/
theorem DomainSeq.cast_mem_blockN_iff {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) [NeZero R] {n : ℕ} (hn : n ≤ S.k) {x : Site S.size}
    {y : Site (S.cellNum n)} :
    x.cast D.size_eq_N0 ∈ blockN D.toSeqDom n (y.cast (D.cellNum_eq_nn hn)) ↔
      (S.cells n hn).cubeOf x = y := by
  rw [blockN, Set.mem_ofPred_eq, D.ef_eq_emb, Site.cast_symm_cast, D.levelPoint_cast hn]
  exact (Scales.emb_mem_cell_centre_iff (S := S) (e := n) (by omega)).trans CubeGrid.mem_sites

namespace Scales

variable (S : Scales) {n : ℕ}

/-- **Upstream's sequence of domains on the lattices of a run with trivial domains**: the torus
sequence of length `0`.  Its half-width, exponents and lattices are those of `S` by definition, so
that upstream's theorems for the lattices of a sequence, in which the domains do not enter, apply
to `S`. -/
abbrev torusSeqDom : Lattices.SeqDom :=
  (DomainSeq.torus S 0 (Nat.zero_le _) 1 0 (Nat.zero_le _)).toSeqDom

/-- The integer coordinates of a level point are unchanged by transport to the sequence
(Core, `def:lattices`). -/
theorem cOf_cast (hn : n ≤ S.k) (y : Site (S.cellNum n)) :
    cOf S.blockRadius S.mT S.k (y.cast (cellNum_eq_nn hn)) = fun σ ↦ ((y σ).val : ℤ) :=
  funext fun σ ↦ congrArg Nat.cast (Site.val_cast_apply _ y σ)

/-- The base point of the level `n` over a point of `T^{(n)}` is the point
(`RetainedUnit.baseOf_top` on the lattices of a run). -/
theorem baseOf_val_self (hn : n ≤ S.k) (y : Site (S.cellNum n)) :
    baseOf S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n n = y.cast (cellNum_eq_nn hn) := by
  rw [← S.cOf_cast hn y, baseOf_top]

variable {S}

/-- A site belongs to the family with blocks in `W` exactly when its grid cell lies in `W`
(Core, `def:lattices`, `def:grids`). -/
theorem cast_mem_sitesWithBlocksIn_iff (hn : n ≤ S.k) (y : Site (S.cellNum n))
    {W : Finset (Site S.size)} :
    y.cast (cellNum_eq_nn hn) ∈ sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W) n ↔
      (S.cells n hn).sites y ⊆ W := by
  let D := DomainSeq.torus S 0 (Nat.zero_le _) 1 0 (Nat.zero_le _)
  change y.cast (D.cellNum_eq_nn hn) ∈ sitesWithBlocksIn D.toSeqDom
    (Site.cast D.size_eq_N0 '' ↑W) n ↔ _
  rw [mem_sitesWithBlocksIn, and_iff_right (show n ≤ D.toSeqDom.k from hn), ← Finset.coe_subset,
    Set.subset_def, Site.forall_cast D.size_eq_N0, Set.subset_def]
  refine forall_congr' fun x ↦ imp_congr ?_ Site.cast_mem_image_cast
  exact (D.cast_mem_blockN_iff hn).trans CubeGrid.mem_sites.symm

/-- A bond belongs to the family with blocks in `W` exactly when its two cells lie in `W`
(Core, `def:bonds`, `prop:relative-average-order`). The set `W` need not be a union of cells. -/
theorem cast_mem_bondsIn_sitesWithBlocksIn_iff (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n))
    {W : Finset (Site S.size)} :
    (b.1, b.2.cast (cellNum_eq_nn hn)) ∈ Form1.bondsIn
        (· ∈ sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W) n) ↔
      S.bondCells hn b ⊆ W := by
  have he := cast_mem_sitesWithBlocksIn_iff (W := W) hn (b.2 + unit _ b.1)
  rw [Site.cast_add_unit] at he
  refine (and_congr (cast_mem_sitesWithBlocksIn_iff hn b.2) he).trans ?_
  have hm {x : Site S.size} {z : Site (S.cellNum n)} :
      x ∈ (S.cells n hn).sites z ↔ (S.cells n hn).cubeOf x = z := CubeGrid.mem_sites
  simp only [Finset.subset_iff, hm, mem_bondCells, or_imp, forall_and]

end Scales

end CoreLean.WilsonLoop
