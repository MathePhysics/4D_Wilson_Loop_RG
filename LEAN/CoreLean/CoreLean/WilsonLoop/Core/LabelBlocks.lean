module

public import CoreLean.WilsonLoop.Core.LabelBoundaryTerm
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-!
# The blocks which meet the support of a term

The set `X_τ` of `prop:boundary-potentials` (Core, `BALABAN_CORE.tex`): the union of the blocks of the points of the old sequence, the
sequence up to the order `n`, which contain a site of the support `X^♮` of a term.

* `DomainSeq.blockHull`: the set; `subset_blockHull`, `blockHull_mono`.
* `cubeOf_eq_of_mem_blockHull`, `dinf_le_of_mem_blockHull`: its sites lie in the cubes of `π_n` which meet the support, within the
  distance `a_n` of it.
* `mem_blockHull_of_mem_Δy`: it contains the blocks of upstream's old sequence which meet the support.
* `DomainSeq.topLayer`: the largest index of a layer which meets the support, the number `i(τ)`; `oldScale_le_topLayer`.
-/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField Cubes Blocks SequenceIndex WalkLocal

variable {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀] (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀)

/-- The old sequence of upstream is the truncation at the order `n`. -/
theorem oldSeq_toSeqDom (n : ℕ) : oldSeq D.toSeqDom n = (D.truncate n).toSeqDom := by
  rw [D.toSeqDom_truncate]
  rfl

namespace DomainSeq

/-- The index of the layer of the old sequence at a site. -/
def oldLayer (n : ℕ) (x : Site C.size) : ℕ := (D.truncate n).toDomSeq.sc x

theorem oldLayer_le_k (x : Site C.size) : D.oldLayer n x ≤ C.k := (D.truncate n).toDomSeq.sc_le x

/-- **The set `X_τ`**: the union of the blocks of the old sequence which meet the set `A`. -/
def blockHull (n : ℕ) (A : Finset (Site C.size)) : Finset (Site C.size) :=
  univ.filter fun x => ∃ y ∈ A, (C.cells (D.oldLayer n y) (D.oldLayer_le_k y)).cubeOf x =
    (C.cells (D.oldLayer n y) (D.oldLayer_le_k y)).cubeOf y

/-- The largest index of a layer which meets a set: the number `i(τ)`. -/
def topLayer (n : ℕ) (A : Finset (Site C.size)) : ℕ := A.sup (D.oldLayer n)

variable {D}

theorem blockHull_mono {A A' : Finset (Site C.size)} (h : A ⊆ A') : D.blockHull n A ⊆ D.blockHull n A' := fun x hx =>
  have ⟨_, y, hy, e⟩ := Finset.mem_filter.1 hx
  Finset.mem_filter.2 ⟨Finset.mem_univ _, y, h hy, e⟩

theorem subset_blockHull (A : Finset (Site C.size)) : A ⊆ D.blockHull n A := fun x hx =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩

theorem oldLayer_le (x : Site C.size) : D.oldLayer n x ≤ n := by
  by_contra h
  have h1 : x ∈ (D.truncate n).Ω (D.oldLayer n x) := (D.truncate n).toDomSeq.mem_sc x
  rw [truncate_Ω_of_lt (not_le.1 h)] at h1
  exact absurd h1 (Finset.notMem_empty _)

theorem topLayer_le (A : Finset (Site C.size)) : D.topLayer n A ≤ n := Finset.sup_le fun x _ => oldLayer_le x

/-- The sites of the set lie in the cubes of `π_n` which meet `A`. -/
theorem cubeOf_eq_of_mem_blockHull (hn : n ≤ C.k) {A : Finset (Site C.size)} {x : Site C.size} (hx : x ∈ D.blockHull n A) :
    ∃ y ∈ A, (C.pi n hn).cubeOf x = (C.pi n hn).cubeOf y := by
  obtain ⟨-, y, hy, h⟩ := Finset.mem_filter.1 hx
  refine ⟨y, hy, ?_⟩
  have hd : (C.cells (D.oldLayer n y) (D.oldLayer_le_k y)).side ∣ (C.pi n hn).side :=
    pow_dvd_pow _ ((oldLayer_le y).trans (Nat.le_add_left _ _))
  rw [← CubeGrid.parent_cubeOf hd, h, CubeGrid.parent_cubeOf hd]

/-- The sites of the set lie within the distance `a_n` of `A`. -/
theorem dinf_le_of_mem_blockHull {A : Finset (Site C.size)} {x : Site C.size} (hx : x ∈ D.blockHull n A) :
    ∃ y ∈ A, dinf x y ≤ C.L ^ n := by
  obtain ⟨-, y, hy, h⟩ := Finset.mem_filter.1 hx
  refine ⟨y, hy, ?_⟩
  have h1 := CubeGrid.dinf_le_of_near (g := C.cells (D.oldLayer n y) (D.oldLayer_le_k y)) (r := 0) (x := x) (y := y)
    (by rw [h]; exact near_refl _ _)
  rw [zero_add, one_mul] at h1
  exact h1.trans (Nat.pow_le_pow_right C.L_pos (oldLayer_le y))

/-- A site in a determining block lies in the cell of the block, and the block has the index of the layer of the site. -/
theorem cell_of_mem_Δy (D' : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (p : BPt D'.toSeqDom) {x : Site C.size}
    (hx : D'.toSeqDom.ef (x.cast D'.size_eq_N0) ∈ D'.toSeqDom.Δy p.val) :
    D'.toDomSeq.sc x = p.val.1 ∧ x ∈ (C.cells p.val.1 p.2.1).sites (D'.bptSite p) := by
  let z : Site (C.toScales.cellNum 0) := (C.cells 0 (Nat.zero_le _)).cubeOf x
  have e : (C.cells 0 (Nat.zero_le _)).centre z = x := C.toScales.centre_cubeOf_zero x
  have hz : levelPoint D'.toSeqDom 0 (z.cast (D'.cellNum_eq_nn (Nat.zero_le _))) ∈ D'.toSeqDom.Δy p.val := by
    rw [D'.levelPoint_cast (Nat.zero_le _), e, ← ef_cast D' x]
    exact hx
  have h1 := D'.sc_centre_of_levelPoint_mem_Δy p (Nat.zero_le _) z hz
  have h2 := D'.centre_mem_sites_of_levelPoint_mem_Δy p (Nat.zero_le _) z hz
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- **The blocks of upstream's old sequence** which meet `A` lie in the set. -/
theorem mem_blockHull_of_mem_Δy (p : BPt (oldSeq D.toSeqDom n)) {A : Finset (Site C.size)} {x y : Site C.size} (hy : y ∈ A)
    (hyp : D.toSeqDom.ef (y.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Δy p.val)
    (hxp : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Δy p.val) : x ∈ D.blockHull n A := by
  have key : ∀ T : SeqDom, T = (D.truncate n).toSeqDom → ∀ (h0 : C.size = SequenceAverages.N0 T) (p : BPt T),
      T.ef (y.cast h0) ∈ T.Δy p.val → T.ef (x.cast h0) ∈ T.Δy p.val → x ∈ D.blockHull n A := by
    rintro T rfl h0 p h1 h2
    obtain ⟨a1, a2⟩ := cell_of_mem_Δy (D.truncate n) p h1
    obtain ⟨b1, b2⟩ := cell_of_mem_Δy (D.truncate n) p h2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, ?_⟩
    have e : D.oldLayer n y = p.val.1 := a1
    have h3 : ∀ i (hi : i ≤ C.k), i = p.val.1 → (C.cells i hi).cubeOf x = (C.cells i hi).cubeOf y := by
      rintro i hi rfl
      rw [CubeGrid.mem_sites.1 a2, CubeGrid.mem_sites.1 b2]
    exact h3 _ _ e
  exact key _ (oldSeq_toSeqDom D n) D.size_eq_N0 p hyp hxp

/-- **The layers of the sites of the set** have an index of at most `i(τ)`. -/
theorem oldScale_le_topLayer {mw : ℕ} (hmw' : mw ≤ (oldSeq D.toSeqDom n).mM) (hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw)
    {A : Finset (Site C.size)} {x : Site C.size} (hx : x ∈ D.blockHull n A) :
    oldScale D.toSeqDom n mw hmw' hC (x.cast D.size_eq_N0) ≤ D.topLayer n A := by
  obtain ⟨-, y, hy, h⟩ := Finset.mem_filter.1 hx
  have h1 : D.oldLayer n y = D.oldLayer n x := by
    refine ((D.truncate n).cubeOf_mem_layer_iff (hj := D.oldLayer_le_k y)).1 ?_
    rw [show (C.cells (D.oldLayer n y) (D.oldLayer_le_k y)).cubeOf x = _ from h]
    exact ((D.truncate n).cubeOf_mem_layer_iff (hj := D.oldLayer_le_k y)).2 rfl
  have h2 : D.oldLayer n x ≤ D.topLayer n A := h1 ▸ Finset.le_sup (f := D.oldLayer n) hy
  refine le_trans ?_ h2
  set i := oldScale D.toSeqDom n mw hmw' hC (x.cast D.size_eq_N0) with hi
  have h3 : x.cast D.size_eq_N0 ∈ (oldSeq D.toSeqDom n).toDomSeq.Ω i := (oldSeq D.toSeqDom n).toDomSeq.mem_sc _
  have h4 : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Ω i := h3
  refine ((D.truncate n).toDomSeq.mem_iff x i).1 ?_
  show x ∈ (D.truncate n).Ω i
  by_cases hin : i ≤ n
  · rw [truncate_Ω_of_le hin]
    have h5 : (oldSeq D.toSeqDom n).Ω i = D.toSeqDom.Ω i := ite_eq_left hin
    rw [h5, ef_cast] at h4
    exact D.emb_mem_toSeqDom_Ω.1 h4
  · have h5 : (oldSeq D.toSeqDom n).Ω i = ∅ := ite_eq_right hin
    rw [h5] at h4
    exact absurd h4 (Set.notMem_empty _)

end DomainSeq

end CoreLean.WilsonLoop

end
