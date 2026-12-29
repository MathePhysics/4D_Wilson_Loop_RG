module

public import CoreLean.WilsonLoop.Core.DensityTermData
public import CoreLean.WilsonLoop.Core.BoundaryBondBlocks
public import CoreLean.WilsonLoop.Core.JoinedRead

@[expose] public section

/-!
# The sets of an old boundary or relic term in a step

Core, `lem:boundary-geometry`, `lem:boundary-transport`, `prop:boundary-potentials`(i). The blocks of the move of an old term of the density, which meet its support in the support `W` of
the label, lie in `W`; at each bond of its boundary field two of them contain the ends, and these lie in the part of the blocks near the region of the large fields.

* `Label.mem_support_of_block`: a block of the sequence of the label which meets `W` lies in `W`.
* `CoreTerm.IsDensityTerm.oldTerm_isShaped`.
* `CoreTerm.oldTerm_support_blocks`, `CoreTerm.IsDensityTerm.mem_bdTerm_dom`: the blocks of an old term.
* `CoreTerm.IsDensityTerm.oldTerm_bondBlocks`: the two blocks at a bond of its boundary field.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {C : CubeSystem} {n : ℕ}

/-- **A block of the sequence of a label which meets the support of the label lies in it**: outside `Ω₁` the blocks are points. -/
theorem Label.mem_support_of_block (ℓ : Label C n) {T : SeqDom} (hT : T = ℓ.toDomainSeq.toSeqDom) (e₀ : C.size = SequenceAverages.N0 T) (p : BPt T) {x y : Site C.size}
    (hx : T.ef (x.cast e₀) ∈ T.Δy p.val) (hy : T.ef (y.cast e₀) ∈ T.Δy p.val) (hW : x ∈ ℓ.support) : y ∈ ℓ.support := by
  subst hT
  have h1 := (ℓ.toDomainSeq.ef_mem_Δy_iff_cubeOf_eq p x).1 hx
  have h2 := (ℓ.toDomainSeq.ef_mem_Δy_iff_cubeOf_eq p y).1 hy
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | h0
  · have key : ∀ (m : ℕ) (hm : m ≤ C.k), m = 0 → (C.cells m hm).cubeOf y = (C.cells m hm).cubeOf x → y = x := by
      rintro m hm rfl h
      rw [← C.centre_cubeOf_zero y, ← C.centre_cubeOf_zero x]
      exact congrArg _ h
    exact key _ _ h0 (h2.trans h1.symm) ▸ hW
  · have h3 : ℓ.toDomainSeq.toSeqDom.ef (y.cast e₀) ∈ ℓ.toDomainSeq.toSeqDom.Ω p.val.1 := RetainedSmallField.Δy_subset_Ω_of_det ℓ.toDomainSeq.toSeqDom _ hy
    have h4 : y ∈ ℓ.Ω p.val.1 := by
      rw [ℓ.toDomainSeq.ef_eq_emb, Site.cast_symm_cast] at h3
      exact ℓ.toDomainSeq.emb_mem_toSeqDom_Ω.1 h3
    have hn : p.val.1 ≤ n := by
      by_contra h
      rw [ℓ.Ω_of_lt _ (not_le.1 h)] at h4
      exact Finset.notMem_empty _ h4
    exact ℓ.Ω_one_subset_support (h0.trans_le hn) (ℓ.toDomainSeq.Ω_anti h0 h4)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- A term with the properties of `def:other-terms` is an old term of a step. -/
theorem OldTerm.isShaped_of_hasShapeAt {S : SeqDom} {P : Type*} {o : OldTerm N S n P} {Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {ρ : BoundaryRadii}
    (h : o.B.HasShapeAt G o.X Ω ρ o.geo o.Sd o.ad o.An) : o.IsShaped G := by
  obtain ⟨𝒟, 𝔘, adm, anchors, h1, -, h3, h4, h5, h6⟩ := h.shape
  exact ⟨⟨𝒟, 𝔘, Ω, ρ, adm, anchors, h1, h3, h4, h5, h6⟩, h.interiorLocal, h.anchors_subset⟩

variable [CompactSpace G.carrier] {R₀ : ℕ} [NeZero R₀]

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn1 : n + 1 ≤ C.k}
  {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}}

/-- The support of an old term lies in its blocks. -/
theorem oldTerm_support_blocks : ∀ y ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X,
    y ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := fun y hy =>
  ⟨y, hy, mem_determiningBlockOfFine (oldSeq D.toSeqDom n) y⟩

/-- **The blocks of an old term** are the set `X_τ` of the term with links, and they lie in the support of the label. -/
theorem IsDensityTerm.mem_bdTerm_dom (h : t.IsDensityTerm c Dc Sp) {hL : 15 ≤ C.L} {hR : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)} (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) {y : Site C.size}
    (hy : (y.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅) :
    D.toSeqDom.ef (y.cast D.size_eq_N0) ∈ (h.bdTerm hn1 hL hR hΩ i).dom := by
  rw [h.bdTerm_eq hi]
  obtain ⟨x, hx, hxp⟩ := hy
  obtain ⟨x, rfl⟩ := exists_cast_eq D x
  have h1 := (mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) x).1 hx
  have h2 := DomainSeq.mem_blockHull_of_mem_Δy (determiningBlockOfFine (oldSeq D.toSeqDom n) (y.cast D.size_eq_N0)) (Finset.mem_inter.2 h1) hxp
    (mem_determiningBlockOfFine (oldSeq D.toSeqDom n) (y.cast D.size_eq_N0))
  rw [DomainSeq.ef_cast_eq_emb]
  refine Scales.emb_mem_toTorus.2 ?_
  change y ∈ D.blockHull n ((h.termData hn1 hi).supp ∩ t.label.support)
  rw [h.termData_supp hi]
  exact h2

/-- The blocks of an old term lie in the support of the label. -/
theorem oldTerm_blocks_subset (hT : oldSeq D.toSeqDom n = t.label.toDomainSeq.toSeqDom) {y : Site C.size}
    (hy : (y.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅) : y ∈ t.label.support := by
  obtain ⟨x, hx, hxp⟩ := hy
  obtain ⟨x, rfl⟩ := exists_cast_eq D x
  exact t.label.mem_support_of_block hT D.size_eq_N0 _ hxp (mem_determiningBlockOfFine (oldSeq D.toSeqDom n) (y.cast D.size_eq_N0)) ((mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) x).1 hx).2

/-- **The bonds of the boundary field of an old term.** -/
theorem mem_oldTerm_bonds {l : ℕ} {μ : Fin 4} {x : Site C.size} :
    (μ, x.cast D.size_eq_N0) ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).geo.boundaryBondsIn (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).Sd
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X) l ↔
        (μ, x) ∈ t.formation.boundaryBonds l ∧ x ∈ t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support ∧
          x + C.L ^ (l - 1) • unit _ μ ∈ t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support := by
  refine (BoundaryFamily.castGrid_boundaryBondsIn (S := t.formation.boundaryBonds) (Y := t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support) _ D.size_eq_N0 _ rfl
    (fun l μ x => ?_) (fun x => (mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) x).trans Finset.mem_inter.symm) l μ x).trans Iff.rfl
  change (μ, (x.cast D.size_eq_N0).cast D.size_eq_N0.symm) ∈ t.formation.boundaryBonds l ↔ _
  rw [Site.cast_cast_symm]

/-- **The two blocks at a bond of the boundary field of an old term** (`lem:boundary-transport`): they are blocks of the term, they lie in the support of the label, and they belong to
the part `inner` of its set. -/
theorem IsDensityTerm.oldTerm_bondBlocks (h : t.IsDensityTerm c Dc Sp) (hM : (C.L + 9) * C.M₂ ≤ C.M) (hT : oldSeq D.toSeqDom n = t.label.toDomainSeq.toSeqDom) {hL : 15 ≤ C.L}
    {hR : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)} (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1))
    {l : ℕ} (hl : l < (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j) {μ : Fin 4} {y : Site (SequenceAverages.N0 D.toSeqDom)}
    (hy : (μ, y) ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).geo.boundaryBondsIn (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).Sd
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X) (l + 1)) :
    SFCov.ups (hS (oldSeq D.toSeqDom n)) (oldSeq D.toSeqDom n).mT (oldSeq D.toSeqDom n).k l (crd (oldSeq D.toSeqDom n) l ((oldSeq D.toSeqDom n).ef y)) = y ∧
      ∃ p₁ p₂ : BPt (oldSeq D.toSeqDom n), BondBlocks (oldSeq D.toSeqDom n) l p₁ p₂ μ (crd (oldSeq D.toSeqDom n) l ((oldSeq D.toSeqDom n).ef y)) ∧
        p₁ ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 ∧ p₂ ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 ∧
          ∀ z : Site C.size, z.cast D.size_eq_N0 ∈ twoBlocks (oldSeq D.toSeqDom n) p₁ p₂ →
            z ∈ t.label.support ∧ D.toSeqDom.ef (z.cast D.size_eq_N0) ∈ (h.bdTerm hn1 hL hR hΩ i).inner := by
  obtain ⟨x, rfl⟩ := exists_cast_eq D y
  obtain ⟨hb, h1, h2⟩ := (mem_oldTerm_bonds (hn1 := hn1)).1 hy
  obtain ⟨k1, p₁, p₂, k2, k3, k4, k5⟩ := t.formation.exists_bondBlocks hM hT D.size_eq_N0 hb
  have m1 : p₁ ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := ⟨_, (mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) x).2 (Finset.mem_inter.1 h1), k3⟩
  have m2 : p₂ ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := ⟨_, (mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) _).2 (Finset.mem_inter.1 h2), k4⟩
  refine ⟨k1, p₁, p₂, k2, m1, m2, fun z hz => ⟨k5 z hz, ?_⟩⟩
  -- the sites of the blocks lie near the ends, which do not lie in `Λ_n`
  obtain ⟨n1, n2⟩ := t.formation.ends_notMem_Λ hM hb
  have hln : l + 1 ≤ n := (Nat.succ_le_of_lt hl).trans (Nat.lt_succ_iff.1 (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).1.2)
  have hZ : ∀ {q : Site C.size}, q ∉ t.label.Λ (l + 1) → q ∈ t.label.Z n := fun hq => Finset.mem_compl.2 fun hq' => hq (t.label.Λ_anti hln hq')
  have key : ∀ (p : BPt (oldSeq D.toSeqDom n)) (q : Site C.size), q ∈ t.label.Z n → p ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 →
      (oldSeq D.toSeqDom n).ef (q.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Δy p.val → (oldSeq D.toSeqDom n).ef (z.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Δy p.val →
        D.toSeqDom.ef (z.cast D.size_eq_N0) ∈ (h.bdTerm hn1 hL hR hΩ i).inner := fun p q hq hp a1 a2 => by
    have b1 := h.mem_bdTerm_dom (hn1 := hn1) (hL := hL) (hR := hR) (hΩ := hΩ) (lam := lam) (Ωb := Ωb) hi (y := z) (mem_blockSet hp a2)
    obtain ⟨q', hq', b2⟩ := DomainSeq.dinf_le_of_mem_blockHull (DomainSeq.mem_blockHull_of_mem_Δy p (Finset.mem_singleton_self q) a1 a2)
    obtain rfl := Finset.mem_singleton.1 hq'
    rw [h.bdTerm_eq hi] at b1 ⊢
    rw [DomainSeq.ef_cast_eq_emb] at b1 ⊢
    exact Scales.emb_mem_toTorus.2 (Finset.mem_filter.2 ⟨Scales.emb_mem_toTorus.1 b1, q', ⟨q', hq, by rw [dinf_self]; exact Nat.zero_le _⟩, b2⟩)
  exact hz.elim (key p₁ x (hZ n1) m1 k3) (key p₂ _ (hZ n2) m2 k4)

end CoreTerm

end CoreLean.WilsonLoop

end
