module

public import CoreLean.WilsonLoop.Core.FlowStepCurve
public import CoreLean.WilsonLoop.Core.LayerChains

/-!
# The ends of the bonds of the layers on the fine lattice

The bonds of the layers of a sequence of domains are pairs of neighbouring centres of cells, and on the lattice of the
operators they are bonds of a `SeqDom`.  The ends of the two agree, and a bond one of whose ends lies in `Ω₁` is a
bond of every support.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_lbond_eq`
* `CoreLean.WilsonLoop.DomainSeq.HasCollar.mem_bondsWithin_of_sc_ne_zero`

## References

* Core `def:bonds`, `def:support`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal Blocks SmallFieldBlocks BlockFormDirichlet

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- The first end of a bond of a layer is the centre of its cell. -/
theorem bondStart_eq [NeZero R] (D : DomainSeq S e he R) (c : LBond D.toSeqDom) :
    bondStart c = ((S.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0 := by
  have h₂ := D.ef_eq_emb (((S.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0)
  rw [Site.cast_cast, Site.cast_rfl] at h₂
  have h₃ : bondStart c = crd D.toSeqDom 0 (S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c))) :=
    (congrArg (crd D.toSeqDom 0) (D.emb_centre_lbondSite c)).symm
  rw [h₃, ← h₂]
  exact GridMaps.crd_ef0 _

/-- The second end of a bond of a layer is the centre of its cell. -/
theorem bondEnd_eq [NeZero R] (D : DomainSeq S e he R) (c : LBond D.toSeqDom) :
    bondEnd c = ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)).cast D.size_eq_N0 := by
  have h₂ := D.ef_eq_emb (((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)).cast D.size_eq_N0)
  have h₃ : S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) =
      D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2 :=
    (Scales.emb_centre_add_unit c.2.1 _ _).trans (congrArg (· + _) (D.emb_centre_lbondSite c))
  rw [Site.cast_cast, Site.cast_rfl] at h₂
  have h₄ : bondEnd c = crd D.toSeqDom 0
      (S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2))) :=
    (congrArg (crd D.toSeqDom 0) h₃).symm
  rw [h₄, ← h₂]
  exact GridMaps.crd_ef0 _

/-- **The bond of the sequence on the lattice of the operators** which corresponds to a bond of a layer. -/
theorem exists_lbond_eq [NeZero R] {D : DomainSeq S e he R} {S₁ : SeqDom} (hS₁ : S₁ = D.toSeqDom)
    (hn : S.size = SequenceAverages.N0 S₁) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D.layerBonds i hi) :
    ∃ c : LBond S₁, bondStart c = ((S.cells i hi).centre b.2).cast hn ∧
      bondEnd c = ((S.cells i hi).centre (b.2 + unit _ b.1)).cast hn := by
  subst hS₁
  have h₁ := D.lbondSite_toLBond hi b hb
  refine ⟨D.toLBond hi b hb, (D.bondStart_eq (D.toLBond hi b hb)).trans ?_,
    (D.bondEnd_eq (D.toLBond hi b hb)).trans ?_⟩
  · exact congrArg (fun y : Site (S.cellNum i) ↦ ((S.cells i hi).centre y).cast hn) h₁
  · exact congrArg (fun y : Site (S.cellNum i) ↦ ((S.cells i hi).centre (y + unit (S.cellNum i) b.1)).cast hn) h₁

/-- A bond of the sequence on the lattice of the operators is the bond of a layer with the same ends. -/
theorem exists_layerBonds_eq [NeZero R] {D : DomainSeq S e he R} {S₁ : SeqDom} (hS₁ : S₁ = D.toSeqDom)
    (hn : S.size = SequenceAverages.N0 S₁) (c : LBond S₁) :
    ∃ i, ∃ hi : i ≤ S.k, ∃ b ∈ D.layerBonds i hi, bondStart c = ((S.cells i hi).centre b.2).cast hn ∧
      bondEnd c = ((S.cells i hi).centre (b.2 + unit _ b.1)).cast hn := by
  subst hS₁
  exact ⟨c.scale, c.2.1, (c.1.2.2, D.lbondSite c), D.mem_layerBonds_lbondSite c, D.bondStart_eq c, D.bondEnd_eq c⟩

/-- A bond of the sequence is retained by a domain if both ends lie in it. -/
theorem mem_retainedLayerBonds_iff_ends [NeZero R] {D : DomainSeq S e he R} {S₁ : SeqDom}
    (hS₁ : S₁ = D.toSeqDom) {Ω : Set (Tor (ellT S₁.L S₁.mT))} (c : LBond S₁) :
    c ∈ retainedLayerBonds S₁ Ω ↔ S₁.ef (bondStart c) ∈ Ω ∧ S₁.ef (bondEnd c) ∈ Ω := by
  subst hS₁
  have h₁ : D.toSeqDom.ef (bondStart c) = c.1.2.1 := by
    rw [D.bondStart_eq c, D.ef_eq_emb, Site.cast_cast, Site.cast_rfl]
    exact D.emb_centre_lbondSite c
  have h₂ : D.toSeqDom.ef (bondEnd c) = D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2 := by
    rw [D.bondEnd_eq c, D.ef_eq_emb, Site.cast_cast, Site.cast_rfl]
    exact (Scales.emb_centre_add_unit c.2.1 _ _).trans (congrArg (· + _) (D.emb_centre_lbondSite c))
  rw [h₁, h₂]
  exact Iff.rfl

/-- **A bond of a layer with an end in `Ω₁` is a bond of every set with the collar** (Core, the remark after
`def:support`). -/
theorem HasCollar.mem_bondsWithin_of_sc_ne_zero {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hW : D.HasCollar W) (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi)
    (h : D.toDomSeq.sc ((S.cells i hi).centre b.2) ≠ 0 ∨
      D.toDomSeq.sc ((S.cells i hi).centre (b.2 + unit _ b.1)) ≠ 0) : b ∈ S.bondsWithin i hi W := by
  refine Scales.mem_bondsWithin.2 ?_
  rcases Nat.eq_zero_or_pos i with h₀ | h₀
  · subst h₀
    obtain ⟨μ, y⟩ := b
    obtain ⟨x, rfl⟩ : ∃ x : Site S.size, x.cast S.cellNum_zero.symm = y := ⟨y.cast S.cellNum_zero, by
      rw [Site.cast_cast, Site.cast_rfl]⟩
    have h₁ : (S.cells 0 hi).centre (x.cast S.cellNum_zero.symm) = x := S.centre_cells_zero_cast x
    have h₂ : (S.cells 0 hi).centre (x.cast S.cellNum_zero.symm + unit (S.cellNum 0) μ) = x + unit _ μ :=
      S.centre_cells_zero_cast_add_unit x μ
    have hL := S.L_pos
    have hmem {z : Site S.size} (hz : D.toDomSeq.sc z ≠ 0) : z ∈ D.Ω 1 :=
      D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff z 1).2 (Nat.one_le_iff_ne_zero.2 hz))
    have h₃ : dinf x (x + unit _ μ) ≤ 1 := dinf_self_add_unit x μ
    have h₄ : dinf (x + unit _ μ) x ≤ 1 := by rw [dinf_comm]; exact h₃
    have h' : D.toDomSeq.sc x ≠ 0 ∨ D.toDomSeq.sc (x + unit _ μ) ≠ 0 :=
      h.imp (fun h hx ↦ h ((congrArg D.toDomSeq.sc h₁).trans hx)) fun h hx ↦ h ((congrArg D.toDomSeq.sc h₂).trans hx)
    suffices hh : x ∈ W ∧ x + unit _ μ ∈ W from
      ⟨(congrArg (· ∈ W) h₁).mpr hh.1, (congrArg (· ∈ W) h₂).mpr hh.2⟩
    rcases h' with h | h
    · exact ⟨hW x x (hmem h) (by rw [dinf_self]; exact Nat.zero_le _), hW _ x (hmem h) (by omega)⟩
    · exact ⟨hW x _ (hmem h) (by omega), hW _ _ (hmem h) (by rw [dinf_self]; exact Nat.zero_le _)⟩
  · have h₁ := hW.bondCells_subset hRM hi h₀ le_rfl (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)
    exact ⟨h₁ (Scales.mem_bondCells.2 (Or.inl (CubeGrid.cubeOf_centre _))),
      h₁ (Scales.mem_bondCells.2 (Or.inr (CubeGrid.cubeOf_centre _)))⟩

end CoreLean.WilsonLoop.DomainSeq

end

end
