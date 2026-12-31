module

public import CoreLean.WilsonLoop.Proof.OperationLetters

/-!
# Removing distant components from the domains of a letter

## Main definitions

* `Cubes.pieceSet` is the four-layer set of Supplement `eq:piece-set`.
* `CubeSystem.BodyDistance` expresses the two separations of `eq:body-distance` on the coarse grid.

## Main statements

* `Cubes.pieceDomain_indexDomain_eq_of_disjoint` restricts a family for any number of expansions.
* `DressedLoopForm.Letter.domains_eq_of_bodyDistance` identifies the chain regions, final domain
  and index domain for three expansions.
* `DressedLoopForm.Letter.piece_empty_eq_of_bodyDistance` compares the exceptional values.

## Implementation notes

The reading set already includes the layer of `def:letters`(i). The bound on intermediate domains
in terms of the index domain includes components admitted at the base. After three expansions a
discarded inner set could meet the domain only within six fine layers of the reading or parameter
cubes, or nine of a retained component. General readings still require the comparison of chains.

## References

* Supplement `def:letters`, `lem:letter-pieces`, `lem:piece-locality`, `eq:piece-set`,
  `eq:body-distance`.
* Core `def:term-pieces`, `lem:term-pieces`, `def:treated-components`, `lem:local-density-seeds`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Label.TermPieceChain

namespace Cubes

variable {m : ℕ}

/-- Restrict the union in Core `def:term-pieces` to indices containing every successful test
(Supplement `lem:piece-locality`). The sets contributed may differ from the sets tested. -/
theorem meetingUnion_eq_of_disjoint {α : Type*} [DecidableEq α] {F F' : Finset α}
    (T A : α → Finset (Fin 4 → ZMod m)) (B : Finset (Fin 4 → ZMod m))
    (hF : F' ⊆ F) (hmiss : ∀ X ∈ F \ F', Disjoint (T X) B) :
    meetingUnion (fun X : F ↦ T X.val) (fun X : F ↦ A X.val) B =
      meetingUnion (fun X : F' ↦ T X.val) (fun X : F' ↦ A X.val) B := by
  ext p
  simp only [mem_meetingUnion]
  constructor
  · rintro ⟨X, hX, hp⟩
    have hx : X.val ∈ F' := by
      by_contra hn
      exact not_disjoint_iff_nonempty_inter.2 hX (hmiss X.val (mem_sdiff.2 ⟨X.prop, hn⟩))
    exact ⟨⟨X.val, hx⟩, hX, hp⟩
  · rintro ⟨X, hX, hp⟩
    exact ⟨⟨X.val, hF X.prop⟩, hX, hp⟩

variable [NeZero m]

/-- Supplement `lem:piece-locality`, the domains for any expansion count. The base test against
`D^∼` is separate because the last domain need not contain this layer at count zero. -/
theorem pieceDomain_indexDomain_eq_of_disjoint (F F' : Finset (Finset (Fin 4 → ZMod m)))
    (D : Finset (Fin 4 → ZMod m)) (σ : ℕ → Finset (Fin 4 → ZMod m)) (r : ℕ)
    (hF : F' ⊆ F) (hbase : ∀ X ∈ F \ F', Disjoint X (enlarge D))
    (hmiss : ∀ X ∈ F \ F', Disjoint (enlargeIter 3 X)
      (pieceDomain (fun Y : F' ↦ Y.val) D σ r)) :
    (∀ j ≤ r, pieceDomain (fun Y : F ↦ Y.val) D σ j =
      pieceDomain (fun Y : F' ↦ Y.val) D σ j) ∧
    indexDomain (fun Y : F ↦ Y.val) D σ r = indexDomain (fun Y : F' ↦ Y.val) D σ r := by
  have hdom : ∀ j ≤ r, pieceDomain (fun Y : F ↦ Y.val) D σ j =
      pieceDomain (fun Y : F' ↦ Y.val) D σ j := by
    intro j hj
    induction j with
    | zero =>
      exact congrArg (D ∪ ·) (meetingUnion_eq_of_disjoint id id _ hF hbase)
    | succ j ih =>
      rw [pieceDomain_succ, pieceDomain_succ, ih (Nat.le_of_succ_le hj)]
      congr 1
      refine meetingUnion_eq_of_disjoint (enlargeIter 3)
        (fun X ↦ enlarge (enlargeIter 3 X)) _ hF ?_
      intro X hX
      apply (hmiss X hX).mono_right
      exact Subset.trans subset_union_left (pieceDomain_mono hj)
  refine ⟨hdom, ?_⟩
  rw [indexDomain, indexDomain, hdom r le_rfl]
  congr 1
  exact meetingUnion_eq_of_disjoint id (enlargeIter 3) _ hF
    fun X hX ↦ (hmiss X hX).mono_left (subset_enlargeIter 3 X)

/-- The set of Supplement `eq:piece-set`, with `D` the reading set of `def:letters`(i). -/
def pieceSet (D : Finset (Fin 4 → ZMod m)) (σ : Fin 3 → Finset (Fin 4 → ZMod m)) :
    Finset (Fin 4 → ZMod m) :=
  enlargeIter 4 (D ∪ univ.biUnion σ)

theorem mem_pieceSet {D : Finset (Fin 4 → ZMod m)} {σ : Fin 3 → Finset (Fin 4 → ZMod m)}
    {p : Fin 4 → ZMod m} :
    p ∈ pieceSet D σ ↔ ∃ q ∈ D ∪ univ.biUnion σ, Near 4 q p :=
  mem_enlargeIter

@[simp]
theorem pieceSet_empty (D : Finset (Fin 4 → ZMod m)) :
    pieceSet D (fun _ ↦ ∅) = enlargeIter 4 D := by
  simp [pieceSet]

/-- The domain bound of Supplement `lem:piece-locality` at any stage of a triple. The index
domain of Core `lem:term-pieces`(ii) at stage `j` only uses components meeting that stage,
including those admitted at the base. -/
theorem near_of_mem_pieceDomain {α : Type*} [Fintype α] {X : α → Finset (Fin 4 → ZMod m)}
    {D : Finset (Fin 4 → ZMod m)} {σ : Fin 3 → Finset (Fin 4 → ZMod m)}
    {j : ℕ} (hj : j ≤ 3) {p : Fin 4 → ZMod m}
    (hp : p ∈ pieceDomain X D (pieceTriple (σ 0) (σ 1) (σ 2)) j) :
    (∃ q ∈ D ∪ univ.biUnion σ, Near j q p) ∨
      ∃ a, (X a ∩ pieceDomain X D (pieceTriple (σ 0) (σ 1) (σ 2)) j).Nonempty ∧
        ∃ q ∈ X a, Near (3 + j) q p := by
  obtain ⟨q, hq, hqp⟩ := mem_enlargeIter.1 (pieceDomain_subset_enlargeIter_indexDomain le_rfl hp)
  obtain hq | ⟨i, hi, hq⟩ | ⟨a, ha, hq⟩ := mem_indexDomain.1 hq
  · exact .inl ⟨q, mem_union_left _ hq, hqp⟩
  · have hσ (l : Fin 3) : pieceTriple (σ 0) (σ 1) (σ 2) l.val = σ l := by
      fin_cases l <;> rfl
    have hi' := hi.trans_le hj
    rw [hσ ⟨i, hi'⟩] at hq
    exact .inl ⟨q, mem_union_right _ (mem_biUnion.2 ⟨⟨i, hi'⟩, mem_univ _, hq⟩), hqp⟩
  · obtain ⟨x, hx, hxq⟩ := mem_enlargeIter.1 hq
    exact .inr ⟨a, ha, x, hx, hxq.trans hqp⟩

end Cubes

open Cubes CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {k c : ℕ} {hk : k ≤ C.k}

local notation "g" => C.pi k hk
local notation "G" => C.r k hk

/-- Supplement `eq:body-distance`. The piece set `S` misses the coarse `c + 1` layers of every
discarded component, which in turn misses the `c + 2` layers of each retained component.
Both families include the common components of the second class. -/
def BodyDistance (C : CubeSystem) (k : ℕ) (hk : k ≤ C.k) (c : ℕ)
    (F F' : Finset (Finset (C.pi k hk).Idx)) (S : Finset (C.pi k hk).Idx) : Prop :=
  ∀ X ∈ F \ F',
    Disjoint (cover (C.pi k hk) (C.r k hk) S)
      (enlargeIter (c + 1) (cover (C.pi k hk) (C.r k hk) X)) ∧
    ∀ Y ∈ F', Disjoint (enlargeIter (c + 2) (cover (C.pi k hk) (C.r k hk) Y))
      (cover (C.pi k hk) (C.r k hk) X)

variable {F F' : Finset (Finset (C.pi k hk).Idx)} {S D : Finset (C.pi k hk).Idx}
  {σ : Fin 3 → Finset (C.pi k hk).Idx}

@[simp]
theorem bodyDistance_self : C.BodyDistance k hk c F F S := by
  simp [BodyDistance]

/-- The separations of Supplement `eq:body-distance` for removing a family of seeds. Freeness
in Core `def:treated-components`(v) applies to the common components of either class. -/
theorem bodyDistance_of_not_notSim {A : Type*} {ℓ : Label C k} {P : OperationParams}
    {E : Finset (C.HistorySeed k hk A)}
    (hsmall : ℓ.AreSmallOld P (F' ∪ E.image HistorySeed.component))
    (hsep : ∀ s ∈ E, ¬PolymerGrid.NotSim S (s.body P.width)) :
    C.BodyDistance k hk P.width (F' ∪ E.image HistorySeed.component) F' S := by
  intro X hX
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hX
  constructor
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 ((mem_union.1 hx).resolve_left hx')
    rw [HistorySeed.cover_component]
    exact (HistorySeed.disjoint_cover_of_not_notSim (hsep s hs)).mono_right
      (enlargeIter_mono_left (by omega) _)
  · intro Y hY
    have hfree := (hsmall Y (mem_union_left _ hY)).free X (hsmall X hx).mem_largeComponents
      (fun he ↦ hx' (he.symm ▸ hY))
    exact hfree.mono (enlargeIter_mono_left (by omega) _) (subset_enlargeIter _ _)

/-- The inner set of a discarded component misses the last reduced domain
(Supplement `lem:piece-locality`, `eq:body-distance`). -/
theorem BodyDistance.disjoint_pieceDomain (h : C.BodyDistance k hk c F F' (pieceSet D σ))
    (hR : 7 ≤ C.R k) {X : Finset (g).Idx} (hX : X ∈ F \ F') :
    Disjoint (enlargeIter 3 X)
      (pieceDomain (fun Y : F' ↦ Y.val) D (pieceTriple (σ 0) (σ 1) (σ 2)) 3) := by
  have hratio : 7 ≤ (G).side / (g).side := by
    have hpos : 0 < C.M * C.L ^ k := C.pi_side hk ▸ (g).side_pos
    rw [C.r_side, C.pi_side, mul_right_comm, Nat.mul_div_cancel_left _ hpos]
    exact hR
  obtain ⟨hS, hret⟩ := h X hX
  refine disjoint_left.2 fun p hp hp' ↦ ?_
  obtain ⟨x, hx, hxp⟩ := mem_enlargeIter.1 hp
  have hparent : parent g G x ∈ cover g G X := mem_cover.2 ⟨x, hx, rfl⟩
  obtain ⟨q, hq, hqp⟩ | ⟨Y, -, q, hq, hqp⟩ := near_of_mem_pieceDomain le_rfl hp'
  · have hn := CubeGrid.Near.parent_of_le (C.pi_side_dvd_r hk) (r' := 1)
      (by omega) (hxp.trans hqp.symm)
    have hqS : q ∈ pieceSet D σ := mem_pieceSet.2 ⟨q, hq, near_refl 4 q⟩
    exact disjoint_left.1 hS (mem_cover.2 ⟨q, hqS, rfl⟩)
      (mem_enlargeIter.2 ⟨_, hparent, hn.mono (Nat.le_add_left _ c)⟩)
  · have hn := CubeGrid.Near.parent_of_le (C.pi_side_dvd_r hk) (r' := 2)
      (by omega) (hqp.trans hxp.symm)
    exact disjoint_left.1 (hret Y.val Y.prop)
      (mem_enlargeIter.2 ⟨_, mem_cover.2 ⟨q, hq, rfl⟩, hn.mono (Nat.le_add_left _ c)⟩) hparent

/-- Supplement `lem:piece-locality`, the domain comparison for a triple from
`eq:body-distance`, including `D_*` and the index domain of `def:letters`(iii). For this
comparison `Rₖ ≥ 7` suffices at every width `c`. -/
theorem BodyDistance.pieceDomain_indexDomain_eq
    (h : C.BodyDistance k hk c F F' (pieceSet D σ)) (hR : 7 ≤ C.R k)
    (hF : F' ⊆ F) :
    (∀ j ≤ 3, pieceDomain (fun Y : F ↦ Y.val) D (pieceTriple (σ 0) (σ 1) (σ 2)) j =
      pieceDomain (fun Y : F' ↦ Y.val) D (pieceTriple (σ 0) (σ 1) (σ 2)) j) ∧
    indexDomain (fun Y : F ↦ Y.val) D (pieceTriple (σ 0) (σ 1) (σ 2)) 3 =
      indexDomain (fun Y : F' ↦ Y.val) D (pieceTriple (σ 0) (σ 1) (σ 2)) 3 := by
  refine pieceDomain_indexDomain_eq_of_disjoint _ _ _ _ _ hF ?_
    (fun _ hX ↦ h.disjoint_pieceDomain hR hX)
  intro X hX
  refine (h.disjoint_pieceDomain hR hX).mono (subset_enlargeIter 3 X) ?_
  exact (enlarge_mono subset_pieceBase).trans
    ((enlarge_pieceDomain_subset 0).trans (pieceDomain_mono (by decide : 1 ≤ 3)))

end CubeSystem

/-- Equality of the four stages gives equality of the actual chain regions of Core
`def:term-pieces`, including the finer enlargement at the first stage (Supplement
`lem:piece-locality`). -/
theorem Label.letterDomains_eq_of_pieceDomain_eq {C : CubeSystem} {k : ℕ} (ℓ : Label C k)
    {F F' : Finset (Finset (C.pi k ℓ.ord_le).Idx)} {D : Finset (C.pi k ℓ.ord_le).Idx}
    {σ : Fin 3 → Finset (C.pi k ℓ.ord_le).Idx}
    (h : ∀ j ≤ 3, pieceDomain (fun Y : F ↦ Y.val) D (pieceTriple (σ 0) (σ 1) (σ 2)) j =
      pieceDomain (fun Y : F' ↦ Y.val) D (pieceTriple (σ 0) (σ 1) (σ 2)) j) :
    ℓ.letterDomains F D σ = ℓ.letterDomains F' D σ := by
  simp only [letterDomains, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 le_rfl]

namespace DressedLoopForm.Letter

variable {N k c : ℕ} {C : CubeSystem} {G : GaugeGroup N} {t : CoreTerm C G k}
  {κ : Type} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}
  {W : DressedLoopForm t γ (d := d)} {E : Type} (L : Letter W E)

variable {F F' : Finset (Finset (C.pi k t.label.ord_le).Idx)}
  {σ : Fin 3 → Finset (C.pi k t.label.ord_le).Idx}

/-- Supplement `lem:piece-locality` for the domains of a letter of `def:letters`(iii).
The comparison holds for every triple, including the exceptional one. -/
theorem domains_eq_of_bodyDistance (hR : 7 ≤ C.R k) (hF : F' ⊆ F)
    (h : C.BodyDistance k t.label.ord_le c F F' (pieceSet L.readingSet σ)) :
    L.domain F σ = L.domain F' σ ∧ L.indexDomain F σ = L.indexDomain F' σ ∧
      t.label.letterDomains F L.readingSet σ = t.label.letterDomains F' L.readingSet σ := by
  obtain ⟨hd, hi⟩ := h.pieceDomain_indexDomain_eq hR hF
  exact ⟨hd 3 le_rfl, hi, t.label.letterDomains_eq_of_pieceDomain_eq hd⟩

/-- No outer cube on the common domain becomes inner when the discarded components are
restored (Supplement `lem:piece-locality`, Core `def:term-pieces`). -/
theorem mem_innerCubes_iff_of_bodyDistance (hR : 7 ≤ C.R k) (hF : F' ⊆ F)
    (h : C.BodyDistance k t.label.ord_le c F F' (pieceSet L.readingSet σ))
    {p : (C.pi k t.label.ord_le).Idx} (hp : p ∈ L.domain F' σ) :
    p ∈ innerCubes (fun X : F ↦ X.val) ↔ p ∈ innerCubes (fun X : F' ↦ X.val) := by
  rw [mem_innerCubes, mem_innerCubes]
  constructor
  · rintro ⟨X, hx⟩
    have hmem : X.val ∈ F' := by
      by_contra hnot
      have hd := h.disjoint_pieceDomain hR (mem_sdiff.2 ⟨X.prop, hnot⟩)
      exact disjoint_left.1 hd hx hp
    exact ⟨⟨X.val, hmem⟩, hx⟩
  · rintro ⟨X, hx⟩
    exact ⟨⟨X.val, hF X.prop⟩, hx⟩

/-- Removing seeds whose bodies share neither a cube nor a wall with the piece set preserves
the domains of a letter (Supplement `lem:piece-locality`, `eq:piece-set`). The family `F'`
contains the retained components of both classes. -/
theorem domains_eq_of_not_notSim {A : Type*} {P : OperationParams}
    {B : Finset (C.HistorySeed k t.label.ord_le A)} (hR : 7 ≤ C.R k)
    (hsmall : t.label.AreSmallOld P (F' ∪ B.image CubeSystem.HistorySeed.component))
    (hsep : ∀ s ∈ B, ¬PolymerGrid.NotSim (pieceSet L.readingSet σ) (s.body P.width)) :
    L.domain (F' ∪ B.image CubeSystem.HistorySeed.component) σ = L.domain F' σ ∧
    L.indexDomain (F' ∪ B.image CubeSystem.HistorySeed.component) σ = L.indexDomain F' σ ∧
    t.label.letterDomains (F' ∪ B.image CubeSystem.HistorySeed.component) L.readingSet σ =
      t.label.letterDomains F' L.readingSet σ := by
  exact L.domains_eq_of_bodyDistance hR subset_union_left
    (CubeSystem.bodyDistance_of_not_notSim hsmall hsep)

/-- The exceptional test of Supplement `def:letters`(iii) is unchanged by the removal in
`lem:piece-locality`. At the empty triple only the reading set needs four layers. -/
theorem away_iff_of_bodyDistance (hR : 7 ≤ C.R k) (hF : F' ⊆ F)
    (h : C.BodyDistance k t.label.ord_le c F F' (enlargeIter 4 L.readingSet)) :
    L.Away F ↔ L.Away F' := by
  rw [← pieceSet_empty] at h
  have hd := (L.domains_eq_of_bodyDistance hR hF h).1
  unfold Away
  rw [hd]
  refine ⟨fun ha X hX ↦ ha X (hF hX), fun ha X hX ↦ ?_⟩
  by_cases hx : X ∈ F'
  · exact ha X hx
  · exact (h.disjoint_pieceDomain hR (mem_sdiff.2 ⟨hX, hx⟩)).mono_left
      (subset_enlargeIter 3 X)

/-- In the exceptional case of Supplement `def:letters`(iii), the pieces agree at the same
argument value even for different readings (`lem:letter-pieces`(i), `lem:piece-locality`). -/
theorem piece_empty_eq_of_bodyDistance [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hR : 7 ≤ C.R k) (hF : F' ⊆ F)
    (h : C.BodyDistance k t.label.ord_le c F F' (enlargeIter 4 L.readingSet))
    (ha : L.Away F') (Φ Ψ : t.label.ChainDomains → t.label.ChainParameters → E) (a : E) :
    L.piece F Φ a (fun _ ↦ ∅) = L.piece F' Ψ a (fun _ ↦ ∅) := by
  rw [L.piece_empty_of_away F Φ a ((L.away_iff_of_bodyDistance hR hF h).2 ha),
    L.piece_empty_of_away F' Ψ a ha]

end DressedLoopForm.Letter

end CoreLean.WilsonLoop
