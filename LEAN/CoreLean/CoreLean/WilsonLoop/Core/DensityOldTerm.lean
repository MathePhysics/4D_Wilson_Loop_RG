module

public import CoreLean.WilsonLoop.Core.OldTermShape
public import CoreLean.WilsonLoop.Core.OldTermFunctions
public import CoreLean.WilsonLoop.Core.StepBoundaryPart
public import CoreLean.WilsonLoop.Core.StepPending

@[expose] public section

/-!
# The boundary terms and the relic terms of a density as old terms of a step

Core, `prop:boundary-potentials-pairs` with `def:other-terms`(ii), (iii), `def:label`, and `def:density`(iii). A step reads the boundary terms and the relic terms of a term of the
density on the support `W` of its label, at the rotations of the layers of the new sequence, on the lattice of that sequence.

* `CoreTerm.oldRegions`: the relic regions on whose pending variables an old term may depend.
* `CoreTerm.oldTerm`: the old term of an index of `TermAction.bdSet`.
* `CoreTerm.IsDensityTerm.cutFam_hasShapeAt`: its family has the properties of `def:other-terms` for the layers of the term.
* `CoreTerm.IsDensityTerm.oldTerm_hasShapeAt`: it has the properties of `def:other-terms`.
* `CoreTerm.IsDensityTerm.oldTerm_norm_le`, `CoreTerm.IsDensityTerm.oldTerm_variesBy`: the bound of a boundary term, and the variation of a relic term.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages RetainedSmallField Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace CoreTerm

variable (t : CoreTerm C G n) (c : DensityConstants C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k)

/-- The relic regions on whose pending variables an old term may depend: those near its set for a boundary term, and its own region for a relic term. -/
def oldRegions : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics} → Finset (ℕ × Finset (Site C.size))
  | .inl i => t.label.nearRelics i.1 ((C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).unionSites (enlargeIter (t.action.B i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).width i.2))
  | .inr r => {r.1}

/-- **An old term of a step** (Core, `prop:boundary-potentials-pairs`): the boundary term or the relic term of the index `i`, on the support of the label, at the rotations of the layers
`Ωb` with the margin `lam`, on the lattice of the sequence `D`. The blocks of its move are those which meet its support, its anchors are those of the regions `oldRegions` in the
support of the label, and its rotations satisfy the bound `eq:anchor-rotation` there. -/
def oldTerm (lam : ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))) (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) : OldTerm N D.toSeqDom n t.Pending where
  j := (t.action.bdIdx t.label D hn i).1
  π := FinerIdx.grid (S := D.toSeqDom) hn (t.action.bdIdx t.label D hn i).1
  B := ((t.action.cut t.label.support).bdFam t.label D hn i).onRotations G Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
  X := (t.action.bdIdx t.label D hn i).2
  geo := ((t.label.boundaryGeometry _ ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn)).cut t.label.support).castGrid D.size_eq_N0
    (FinerIdx.grid (S := D.toSeqDom) hn (t.action.bdIdx t.label D hn i).1) rfl
  Sd l := {b | (b.1, b.2.cast D.size_eq_N0.symm) ∈ t.formation.boundaryBonds l}
  𝔅 := {p | ∃ x ∈ ((t.action.cut t.label.support).bdFam t.label D hn i).support (t.action.bdIdx t.label D hn i).2, (oldSeq D.toSeqDom n).ef x ∈ (oldSeq D.toSeqDom n).Δy p.val}
  An := (((t.oldRegions D hn i).biUnion C.relicAnchors) ∩ t.label.support).image (Site.cast D.size_eq_N0)
  ad := {r | ∀ q ∈ t.oldRegions D hn i, ∀ y ∈ C.relicAnchors q, y ∈ t.label.support →
    AnchorBound (r (y.cast D.size_eq_N0)) (lam * (C.anchorConst * c.collection.ρ₂ q.1) * 2⁻¹ ^ (((t.action.bdIdx t.label D hn i).1 : ℕ) - q.1))}
  relic := i.isRight

variable {t c D hn} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The index of a boundary term is a pair `(j + 1, X)` with a boundary domain `X`. -/
theorem exists_of_mem_bdSet_inl {i : FinerIdx (S := D.toSeqDom) hn} (hi : .inl i ∈ TermAction.bdSet t.label D hn) : ∃ (j : Fin n), ∃ X ∈ t.label.boundaryDomains j, i = ⟨j.succ, X⟩ := by
  have h1 : i ∈ TermAction.bIdx t.label D hn := Finset.inl_mem_disjSum.1 hi
  obtain ⟨l, X⟩ := i
  have h2 := (Finset.mem_sigma.1 h1).2
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
  · exact absurd h2 (Finset.notMem_empty _)
  · exact ⟨j, X, h2, rfl⟩

/-- **The family of an old term of a step, on the support of the label, has the properties of `def:other-terms`**, with the radii of the density and one of the two margins, for the
layers of the rotations of the term (`Label.rotationLayers`). -/
theorem IsDensityTerm.cutFam_hasShapeAt (h : t.IsDensityTerm c Dc Sp) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))) {i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}}
    (hi : i ∈ TermAction.bdSet t.label D hn) :
    ∃ lam, (lam = 7 / 8 ∨ lam = 1) ∧ ((t.action.cut t.label.support).bdFam t.label D hn i).HasShapeAt G (t.oldTerm c D hn lam Ωb i).X
      (fun l => (t.label.rotationLayers (t.action.bdIdx t.label D hn i).1 ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn) l).image (Site.cast D.size_eq_N0))
      ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (t.oldTerm c D hn lam Ωb i).geo (t.oldTerm c D hn lam Ωb i).Sd (t.oldTerm c D hn lam Ωb i).ad (t.oldTerm c D hn lam Ωb i).An := by
  have hcast : ∀ x : Site C.size, (x.cast D.size_eq_N0).cast D.size_eq_N0.symm = x := fun x => Site.cast_cast_symm _ x
  have himg : ∀ (A : Finset (Site C.size)) (x : Site C.size), x.cast D.size_eq_N0 ∈ (A.image (Site.cast D.size_eq_N0) : Finset (Site (SequenceAverages.N0 D.toSeqDom))) ↔ x ∈ A := fun A x =>
    ⟨fun hx => by
      obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hx
      have := congrArg (Site.cast D.size_eq_N0.symm) he
      simp only [hcast] at this
      exact this ▸ hy, fun hx => Finset.mem_image_of_mem _ hx⟩
  have hSb : ∀ l μ (x : Site C.size), ((μ, x.cast D.size_eq_N0) ∈ {b : Fin 4 × Site (SequenceAverages.N0 D.toSeqDom) | (b.1, b.2.cast D.size_eq_N0.symm) ∈ t.formation.boundaryBonds l}) ↔
      (μ, x) ∈ t.formation.boundaryBonds l := fun l μ x => by
    change (μ, (x.cast D.size_eq_N0).cast D.size_eq_N0.symm) ∈ t.formation.boundaryBonds l ↔ _
    rw [hcast]
  have hone : ∀ {a : ℝ}, 0 ≤ a → ∀ {r : Site C.size → GLN} {y : Site C.size}, (y ∈ t.label.support → AnchorBound (r y) a) → AnchorBound (cutRot t.label.support r y) a := fun ha r y hr => by
    unfold cutRot
    split_ifs with hy
    exacts [hr hy, anchorBound_one ha]
  have hrad : ∀ {lam : ℝ}, (lam = 7 / 8 ∨ lam = 1) → ∀ (m k : ℕ), 0 ≤ lam * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ k := fun hl m k =>
    mul_nonneg (mul_nonneg (by rcases hl with e | e <;> rw [e] <;> norm_num) (mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos m).le)) (by positivity)
  rcases i with i | r
  · obtain ⟨j, X, hX, rfl⟩ := exists_of_mem_bdSet_inl hi
    obtain ⟨⟨ρr, ρm, ρf⟩, hb, -, hO, hr1, hr2⟩ := h.boundary j
    obtain rfl : ρr = c.rotationRadius := hr1
    obtain rfl : ρf = c.boundaryFieldRadius := hr2
    have hm := hb.radii_valid.margin_eq
    refine ⟨ρm, hm, ?_⟩
    have hA : (t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (enlargeIter (t.bFamily j).width X))).biUnion C.relicAnchors ⊆ (t.bFamily j).support X := by
      rw [hb.support_eq X hX]
      exact Finset.biUnion_subset.2 fun q hq => t.label.relicAnchors_subset_boundarySupport hq
    have k1 := BoundaryFamily.IsBoundaryShape.hasShapeAt_cut (W := t.label.support) hb.toIsBoundaryShape hO hX (h.boundary_rotated j) hA (h.boundary_readsOn j)
      fun l l1 _ b hbd => t.formation.ends_mem_support hbd
    exact ((k1.castGrid D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn j.succ) rfl (TermAction.sameCubes_grid D hn ⟨j.succ, X⟩) (fun l x => himg _ x) (fun l μ x => hSb l μ x)
      (ad' := {r | (fun x : Site C.size => r (x.cast D.size_eq_N0)) ∈ cutRot t.label.support ⁻¹' t.boundaryRotations c ⟨c.rotationRadius, ρm, c.boundaryFieldRadius⟩ j X})
      (fun r => Iff.rfl) (fun x => himg _ x))).mono fun r hr q hq y hy => hone (hrad hm _ _) fun hW => hr q hq y hy hW
  · obtain ⟨⟨ρr, ρm, ρf⟩, hb, hO, hr1, hr2⟩ := h.relic r.1 r.2
    obtain rfl : ρr = c.rotationRadius := hr1
    obtain rfl : ρf = c.boundaryFieldRadius := hr2
    have hm := hb.radii_valid.margin_eq
    refine ⟨ρm, hm, ?_⟩
    have hA : C.relicAnchors r.1 ⊆ (t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube} := by
      rw [hb.support_eq _ (Set.mem_singleton _)]
      have hq := h.relic_cube r.1 r.2
      have hx := (C.pi r.1.1 (t.label.relic_scale_le_k r.2)).centre_mem_sites (t.relicTerm r.1 r.2).cube
      exact t.label.relicAnchors_subset_boundarySupport (t.label.mem_nearRelics_of_mem r.2 le_rfl
        (CubeGrid.mem_unionSites.2 (subset_enlargeIter _ _ (Finset.mem_singleton.2 (CubeGrid.mem_sites.1 hx))))
          (CubeSystem.subset_relicPlus (t.label.relic_box r.1 r.2) (CubeGrid.mem_inner.1 hq.1 hx)))
    have k1 := BoundaryFamily.IsBoundaryShape.hasShapeAt_cut (W := t.label.support) hb.toIsBoundaryShape hO (Set.mem_singleton _) (h.relic_rotated r.1 r.2) hA (h.relic_readsOn r.1 r.2)
      fun l l1 _ b hbd => t.formation.ends_mem_support hbd
    refine ((k1.castGrid D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn (t.action.relicIdx t.label D hn r).1) rfl (TermAction.sameCubes_grid D hn (t.action.relicIdx t.label D hn r))
      (fun l x => himg _ x) (fun l μ x => hSb l μ x)
      (ad' := {r' | (fun x : Site C.size => r' (x.cast D.size_eq_N0)) ∈ cutRot t.label.support ⁻¹' (t.relicTerm r.1 r.2).term.anchoredRotations {(t.relicTerm r.1 r.2).cube}
        (C.relicAnchors r.1) (ρm * (C.anchorConst * c.collection.ρ₂ r.1.1))})
      (fun r => Iff.rfl) (An' := ((({r.1} : Finset (ℕ × Finset (Site C.size))).biUnion C.relicAnchors) ∩ t.label.support).image (Site.cast D.size_eq_N0)) (fun x => ?_))).mono fun r' hr => Or.inr fun y hy => ?_
    · rw [himg, Finset.singleton_biUnion]
    · refine hone (by simpa only [pow_zero, mul_one] using hrad hm r.1.1 0) fun hW => ?_
      have k2 := hr r.1 (Finset.mem_singleton_self _) y hy hW
      rwa [show (((t.action.bdIdx t.label D hn (Sum.inr r)).1 : ℕ) - r.1.1) = 0 from Nat.sub_self _, pow_zero, mul_one] at k2

/-- **The old terms of a step have the properties of `def:other-terms`**, with the radii of the density and one of the two margins, for the layers of the sequence of the step. -/
theorem IsDensityTerm.oldTerm_hasShapeAt (h : t.IsDensityTerm c Dc Sp) (hle : G.carrier ≤ G.complexified) (hD : ∀ l ≤ n, D.Ω l = t.label.Ω l)
    (hΛ : ∀ l (hl : l ≤ n), D.Ω (l + 1) ⊆ t.label.innerΛ l (hl.trans t.label.ord_le)) {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
    (hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast D.size_eq_N0 ∈ Ωb l ↔ x ∈ D.Ω l) {i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}}
    (hi : i ∈ TermAction.bdSet t.label D hn) :
    ∃ lam, (lam = 7 / 8 ∨ lam = 1) ∧ (t.oldTerm c D hn lam Ωb i).B.HasShapeAt G (t.oldTerm c D hn lam Ωb i).X Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
      (t.oldTerm c D hn lam Ωb i).geo (t.oldTerm c D hn lam Ωb i).Sd (t.oldTerm c D hn lam Ωb i).ad (t.oldTerm c D hn lam Ωb i).An := by
  have hlay : ∀ (m : ℕ) (hm : m ≤ n), ∀ l, 1 ≤ l → l ≤ m → ((t.label.rotationLayers m (hm.trans t.label.ord_le) l).image (Site.cast D.size_eq_N0) : Finset (Site (SequenceAverages.N0 D.toSeqDom))) ⊆ Ωb l ∧
      Ωb (l + 1) ⊆ (t.label.rotationLayers m (hm.trans t.label.ord_le) (l + 1)).image (Site.cast D.size_eq_N0) := by
    intro m hm l l1 l2
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hx' : x ∈ t.label.Ω l := by rwa [Label.rotationLayers, ite_eq_left l2] at hx
      exact (hΩb l (by omega) x).2 (hD l (l2.trans hm) ▸ hx')
    · intro y hy
      obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
      have hx := (hΩb (l + 1) (by omega) x).1 hy
      refine Finset.mem_image_of_mem _ ?_
      unfold Label.rotationLayers
      split_ifs with hl
      · exact hD (l + 1) (hl.trans hm) ▸ hx
      · obtain rfl : l = m := by omega
        exact hΛ l hm hx
  obtain ⟨lam, hlam, h1⟩ := h.cutFam_hasShapeAt Ωb hi
  exact ⟨lam, hlam, h1.onRotations hle (hlay _ (Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2))⟩

/-- **The bound of an old boundary term.** -/
theorem IsDensityTerm.oldTerm_norm_le (h : t.IsDensityTerm c Dc Sp) (lam : ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))) (j : Fin n)
    {X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx} (hX : X ∈ t.label.boundaryDomains j) :
    ∀ F p, ∀ s ∈ (t.oldTerm c D hn lam Ωb (.inl ⟨j.succ, X⟩)).B.domain X F p, ‖(t.oldTerm c D hn lam Ωb (.inl ⟨j.succ, X⟩)).B X s.1 F p s.2.1 s.2.2‖ ≤
      c.B₀ * Real.exp (-c.κ * (C.pi (j + 1) (t.label.succ_le_k j)).linSize X) := by
  obtain ⟨ρ, hb, -⟩ := h.boundary j
  have k1 : ∀ F p, ∀ s ∈ ((t.bFamily j).cut t.label.support).domain X F p, ‖(t.bFamily j).cut t.label.support X s.1 F p s.2.1 s.2.2‖ ≤
      c.B₀ * Real.exp (-c.κ * (C.pi (j + 1) (t.label.succ_le_k j)).linSize X) := fun F p s hs => hb.norm_le X hX F p _ hs
  exact fun F p s hs => BoundaryFamily.castGrid_norm_le k1 D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn j.succ) rfl (TermAction.sameCubes_grid D hn ⟨j.succ, X⟩) F p s hs.1

/-- **The variation of an old relic term** along the families whose pull-back to the lattice of the density, extended to the support of the term, is in the class of its families. -/
theorem IsDensityTerm.oldTerm_variesBy (h : t.IsDensityTerm c Dc Sp) (lam : ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))) (r : {r // r ∈ t.label.relics}) :
    (t.oldTerm c D hn lam Ωb (.inr r)).B.VariesBy (t.oldTerm c D hn lam Ωb (.inr r)).X
      {φ | (φ.map (pullArgs D.size_eq_N0 fun x hx => (((t.relicTerm r.1 r.2).term.cut t.label.support).castGrid_support D.size_eq_N0
        (FinerIdx.grid (S := D.toSeqDom) hn (t.action.relicIdx t.label D hn r).1) rfl (TermAction.sameCubes_grid D hn (t.action.relicIdx t.label D hn r)) x).2 hx)).map
          (BdArgs.cut (X := (t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})) ∈
            Sp.relicFamiliesIn r.1.1 t.label.support ((t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})} (c.B₀ * Sp.relicNumber r.1) := by
  obtain ⟨ρ, hb, -⟩ := h.relic r.1 r.2
  have k1 : (t.relicTerm r.1 r.2).term.VariesBy {(t.relicTerm r.1 r.2).cube} _ _ := hb.dist_le
  exact ((k1.cut (W := t.label.support)).castGrid D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn (t.action.relicIdx t.label D hn r).1) rfl
    (TermAction.sameCubes_grid D hn (t.action.relicIdx t.label D hn r))).onRotations Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩

end CoreTerm

end CoreLean.WilsonLoop

end
