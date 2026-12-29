module

public import CoreLean.WilsonLoop.Core.AxialGauge
public import CoreLean.WilsonLoop.Core.RegularDataBridge

/-!
# The sites of the blocks of the determining set

The blocks `Δ(y)`, `y ∈ 𝐁`, of a sequence of domains (Core, `eq:cells`) partition the fine lattice.
Upstream states what is local on a block at the fine sites `x` with `S.ef x ∈ S.Δy p.val`.  Here
these are the sites of a cell of the layer of the block, and a set of sites which is a union of
blocks is described on both lattices.

* `CoreLean.WilsonLoop.DomainSeq.sc_eq_and_mem_sites_of_ef_mem_Δy`: a site of the block of `p` has
  the layer of `p` and lies in its cell.
* `CoreLean.RetainedGauge.IsBlockUnion`: a set of fine sites of upstream's lattice is a union of
  blocks; `CoreLean.WilsonLoop.DomainSeq.IsBlockUnion`: the same for our sequences;
  `DomainSeq.isBlockUnion_image_cast_iff`: the two agree.
* `CoreLean.WilsonLoop.DomainSeq.isBlockUnion_of_isUnion`: a union of cells of `T^{(j)}` which meets
  only layers of index at most `j` is a union of blocks; `isBlockUnion_of_Ω_one_subset`: so is
  every set which contains `Ω₁`, in particular a support; `IsBlockUnion.inter`,
  `IsBlockUnion.compl`: so are intersections and complements of unions of blocks.

## References

* Core, `def:sequence`, `eq:cells`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge

/-- A set of fine sites is a **union of blocks** `Δ(y)` of the determining set (Core, `eq:cells`):
with a site of a block it contains the block. -/
def RetainedGauge.IsBlockUnion (S : SeqDom) (X : Set (Site (SequenceAverages.N0 S))) : Prop :=
  ∀ (p : BPt S) x y, S.ef x ∈ S.Δy p.val → S.ef y ∈ S.Δy p.val → x ∈ X → y ∈ X

namespace WilsonLoop.DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **A site in a determining block lies in the cell of the block**, and the block has the index of
the layer of the site (Core, `eq:cells`). -/
theorem sc_eq_and_mem_sites_of_ef_mem_Δy (p : BPt D.toSeqDom) {x : Site S.size}
    (hx : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) :
    D.toDomSeq.sc x = p.val.1 ∧ x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p) := by
  let z : Site (S.cellNum 0) := (S.cells 0 (Nat.zero_le _)).cubeOf x
  have e : (S.cells 0 (Nat.zero_le _)).centre z = x := S.centre_cubeOf_zero x
  have hz : levelPoint D.toSeqDom 0 (z.cast (D.cellNum_eq_nn (Nat.zero_le _))) ∈
      D.toSeqDom.Δy p.val := by
    rw [ef_eq_emb, Site.cast_cast, Site.cast_rfl] at hx
    rwa [D.levelPoint_cast (Nat.zero_le _), e]
  have h₁ := D.sc_centre_of_levelPoint_mem_Δy p (Nat.zero_le _) z hz
  have h₂ := D.centre_mem_sites_of_levelPoint_mem_Δy p (Nat.zero_le _) z hz
  rw [e] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **The sites of a determining block are the sites of the cell of the block** (Core,
`eq:cells`). -/
theorem ef_mem_Δy_iff (p : BPt D.toSeqDom) {x : Site S.size} :
    D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val ↔
      x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p) := by
  refine ⟨fun h ↦ (D.sc_eq_and_mem_sites_of_ef_mem_Δy p h).2, fun h ↦ ?_⟩
  have h' := (S.emb_mem_cell_centre_iff (he := by have : p.val.1 ≤ S.k := p.2.1; omega)).2 h
  rw [show S.emb ((S.grid p.val.1 _).centre (D.bptSite p)) = p.val.2 from
    D.emb_centre_bptSite p] at h'
  exact (Lattices.SeqDom.mem_Δy _).2 ⟨by rwa [ef_eq_emb, Site.cast_cast, Site.cast_rfl],
    D.toSeqDom.ef_mem_TL0 _⟩

/-- A set of sites is a **union of blocks** of the sequence (Core, `eq:cells`): with a site `x` of
the layer `j` it contains the cell of `T^{(j)}` of `x`. -/
def IsBlockUnion (Y : Finset (Site S.size)) : Prop :=
  ∀ x ∈ Y, (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites
    ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x) ⊆ Y

variable {D}

omit [NeZero R] in
/-- The intersection of two unions of blocks is a union of blocks. -/
theorem IsBlockUnion.inter {Y Y' : Finset (Site S.size)} (h : D.IsBlockUnion Y)
    (h' : D.IsBlockUnion Y') : D.IsBlockUnion (Y ∩ Y') := fun x hx ↦
  Finset.subset_inter (h x (Finset.mem_inter.1 hx).1) (h' x (Finset.mem_inter.1 hx).2)

omit [NeZero R] in
/-- The complement of a union of blocks is a union of blocks. -/
theorem IsBlockUnion.compl {Y : Finset (Site S.size)} (h : D.IsBlockUnion Y) :
    D.IsBlockUnion Yᶜ := by
  intro x hx y hy
  refine Finset.mem_compl.2 fun hyY ↦ Finset.mem_compl.1 hx (h y hyY ?_)
  have hxy := CubeGrid.mem_sites.1 hy
  have hle : D.toDomSeq.sc x ≤ D.toDomSeq.sc y := (D.toDomSeq.mem_iff y _).1 (D.mem_toDomSeq_Ω.2
    (D.isUnion_cells (D.toDomSeq.sc_le x) x (D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc x)) hy))
  have hsc : D.toDomSeq.sc y = D.toDomSeq.sc x := by
    rw [← D.sc_centre_cubeOf hle, hxy, D.sc_centre_cubeOf le_rfl]
  have key : ∀ i (hi : i ≤ S.k), i = D.toDomSeq.sc x → x ∈ (S.cells i hi).sites
      ((S.cells i hi).cubeOf y) := by
    rintro i hi rfl
    exact CubeGrid.mem_sites.2 hxy.symm
  exact key _ _ hsc

/-- **The two notions of a union of blocks agree**: the one of the sequence and the one on
upstream's lattice. -/
theorem isBlockUnion_image_cast_iff {Y : Finset (Site S.size)} :
    RetainedGauge.IsBlockUnion D.toSeqDom (Site.cast D.size_eq_N0 '' (Y : Set (Site S.size))) ↔
      D.IsBlockUnion Y := by
  have key : ∀ (p : BPt D.toSeqDom) {x : Site S.size} (i) (hi : i ≤ S.k), i = p.val.1 →
      x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p) → ∀ y,
        y ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p) ↔
          y ∈ (S.cells i hi).sites ((S.cells i hi).cubeOf x) := by
    rintro p x i hi rfl hx y
    rw [CubeGrid.mem_sites.1 hx]
  constructor
  · intro h x hx y hy
    have hp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
    obtain ⟨hs, hxp⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy _ hp
    exact Site.cast_mem_image_cast.1 (h _ _ _ hp
      ((D.ef_mem_Δy_iff _).2 ((key _ _ (D.toDomSeq.sc_le x) hs hxp y).2 hy)) ⟨x, hx, rfl⟩)
  · rintro hY p _ y hx hy ⟨x, hxY, rfl⟩
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    obtain ⟨hs, hxp⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hx
    exact ⟨y, hY x hxY ((key p _ (D.toDomSeq.sc_le x) hs hxp y).1 ((D.ef_mem_Δy_iff p).1 hy)), rfl⟩

omit [NeZero R] in
/-- **A union of cells of `T^{(j)}` which meets only layers of index at most `j` is a union of
blocks** of the sequence. -/
theorem isBlockUnion_of_isUnion {j : ℕ} (hj : j ≤ S.k) {Y : Finset (Site S.size)}
    (hY : (S.cells j hj).IsUnion Y) (hsc : ∀ x ∈ Y, D.toDomSeq.sc x ≤ j) : D.IsBlockUnion Y := by
  intro x hx y hy
  refine hY x hx (CubeGrid.mem_sites.2 ?_)
  have hd := S.cells_side_dvd_cells (D.toDomSeq.sc_le x) hj (hsc x hx)
  rw [← CubeGrid.parent_cubeOf hd, CubeGrid.mem_sites.1 hy, CubeGrid.parent_cubeOf hd]

omit [NeZero R] in
/-- **A set which contains `Ω₁` is a union of blocks**: the blocks of the layer `0` are points, and
those of the layers `j ≥ 1` are cells of `Ω_j ⊆ Ω₁`.  In particular every support `W` of a sequence
(Core, `def:support`) is one. -/
theorem isBlockUnion_of_Ω_one_subset {Y : Finset (Site S.size)} (hY : D.Ω 1 ⊆ Y) :
    D.IsBlockUnion Y := by
  intro x hx y hy
  rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h0 | hpos
  · have key : ∀ i (hi : i ≤ S.k), i = 0 → y ∈ (S.cells i hi).sites ((S.cells i hi).cubeOf x) →
        y = x := by
      rintro i hi rfl h
      rw [← S.centre_cubeOf_zero y, ← S.centre_cubeOf_zero x, CubeGrid.mem_sites.1 h]
    rwa [key _ _ h0 hy]
  · exact hY (D.Ω_anti hpos (D.isUnion_cells (D.toDomSeq.sc_le x) x (D.toDomSeq.mem_sc x) hy))

end WilsonLoop.DomainSeq

end CoreLean
