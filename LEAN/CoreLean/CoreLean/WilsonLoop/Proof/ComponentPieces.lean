module

public import CoreLean.WilsonLoop.Core.LocalisationLocality
public import CoreLean.WilsonLoop.Proof.MaximalArcs
public import CoreLean.WilsonLoop.Proof.TermValidity

/-!
# Pieces of linked components — [WL] `sec:localisation-expansion`, `def:groups-of-step`

A group of components carries one tensor factor per maximal arc of its own occupied
places. The hull used to merge constituents need not have the same pieces.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}
  {P Q : Finset (Finset (C.pi k hk).Idx)} {p : Σ c, Fin (γ c).length}
  {I J : Σ c, CyclicArc (γ c).length} {W V : TermGroup C γ hk}

namespace MarkedConstituent

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- The set `I(G)` of [WL] `sec:localisation-expansion` for one linked class. -/
def groupPlaces (P : Finset (Finset (C.pi k hk).Idx)) : Set (Σ c, Fin (γ c).length) :=
  {p | ∃ Y ∈ P, (C.pi k hk).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ Y ∨
    ∃ W ∈ M.touched, (C.pi k hk).TouchesSites Y W.body ∧ p ∈ W.2.places}

/-- The pieces of `I(G)` in [WL] `sec:localisation-expansion`. On a full loop prefer
the start of a touched interval. In its absence every bond is a possible cut. -/
def groupPieces (P : Finset (Finset (C.pi k hk).Idx)) : Set (Σ c, CyclicArc (γ c).length) :=
  CyclicArc.maximalArcSet (M.groupPlaces P)
    (⋃ W ∈ M.touched, CyclicArc.head '' (W.2.intervals : Set _))

variable {M}

/-- Each linked class contributes to the marked polymer ([WL] `def:groups-of-step`). -/
theorem groupPlaces_subset (hP : P ∈ (M.groups TermGroup.body).parts) :
    M.groupPlaces P ⊆ M.occupied := by
  rintro p ⟨Y, hy, h | ⟨W, hw, -, h⟩⟩
  · exact .inl ⟨Y, (M.groups _).le hP hy, h⟩
  · exact .inr (Set.mem_iUnion₂.2 ⟨W, hw, h⟩)

/-- Membership in the family of pieces ([WL] `sec:localisation-expansion`). -/
theorem mem_groupPieces : I ∈ M.groupPieces P ↔
    I ∈ CyclicArc.maximalArcSet (M.groupPlaces P)
      (⋃ W ∈ M.touched, CyclicArc.head '' (W.2.intervals : Set _)) := Iff.rfl

/-- Places of a factor belong to its class ([WL] `sec:localisation-expansion`). -/
theorem places_subset_groupPlaces (hi : I ∈ M.groupPieces P) :
    (CyclicArc.places I : Set _) ⊆ M.groupPlaces P := by
  exact hi.2.1

end MarkedConstituent

namespace TermConstituent

variable {s : Finset (TermConstituent γ hk hk')}
  {M M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
  {Inc : TermGroup C γ hk → TermGroup C γ hk → Prop}
  {IsOld : Multiset (TermGroup C γ hk) → Prop}
  {IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop}

/-- Every occupied bond lies in an actual tensor piece ([WL] `lem:word-expansion`). -/
theorem TouchingValid.exists_groupPiece (ht : TouchingValid s)
    (hm : .inr M ∈ s) (hp : p ∈ M.occupied) :
    ∃ P ∈ (M.groups TermGroup.body).parts, ∃ I ∈ M.groupPieces P, p ∈ CyclicArc.places I := by
  obtain ⟨P, hP, h⟩ : ∃ P ∈ (M.groups TermGroup.body).parts, p ∈ M.groupPlaces P := by
    rcases hp with ⟨Y, hy, h⟩ | h
    · obtain ⟨P, hP, hY⟩ := (M.groups TermGroup.body).exists_mem hy
      exact ⟨P, hP, Y, hY, .inl h⟩
    obtain ⟨W, hw, hw'⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨Y, hy, h⟩ := ht.touchesSites_of_mem_touched M hm W hw
    obtain ⟨P, hP, hY⟩ := (M.groups TermGroup.body).exists_mem hy
    exact ⟨P, hP, Y, hY, .inr ⟨W, hw, h, hw'⟩⟩
  obtain ⟨I, hi, hp⟩ := CyclicArc.exists_mem_maximalArcSet
    (E := ⋃ W ∈ M.touched, CyclicArc.head '' (W.2.intervals : Set _)) h
  exact ⟨P, hP, I, MarkedConstituent.mem_groupPieces.2 hi, hp⟩

variable (ha : (s : Set _).Pairwise (Admissible fun W V ↦ ¬Inc W V))
  (hd : ∀ W V, ¬Disjoint W.2.places V.2.places → Inc W V)

include ha hd

private theorem member_eq (hw : .inl (.inl W) ∈ s) (hv : .inl (.inl V) ∈ s)
    (hp : p ∈ W.2.places) (hq : p ∈ V.2.places) : W = V := by
  by_contra h
  have h' : ¬Inc W V := ha hw hv (by simpa using h)
  exact h' (hd W V (not_disjoint_iff.2 ⟨p, hp, hq⟩))

/-- Distinct member intervals cannot overlap ([WL] `def:dressed-loop`(a)). -/
theorem eq_of_mem_member_intervals (hw : .inl (.inl W) ∈ s) (hv : .inl (.inl V) ∈ s)
    (hi : I ∈ W.2.intervals) (hj : J ∈ V.2.intervals) (hp : p ∈ CyclicArc.places I)
    (hq : p ∈ CyclicArc.places J) : I = J := by
  obtain rfl := member_eq ha hd hw hv (W.2.places_subset_of_mem hi hp)
    (V.2.places_subset_of_mem hj hq)
  by_contra h
  exact (not_disjoint_iff.2 ⟨p, hp, hq⟩) (W.2.pairwiseDisjoint_places hi hj h)

/-- A class meeting a member interval contains it in full ([WL] `lem:word-expansion`). -/
theorem TouchingValid.member_of_mem_groupPlaces (ht : TouchingValid s)
    (hm : .inr M ∈ s) (hP : P ∈ (M.groups TermGroup.body).parts)
    (hw : .inl (.inl W) ∈ s) (hp : p ∈ M.groupPlaces P) (hq : p ∈ W.2.places) :
    W ∈ M.touched ∧ ∃ Y ∈ P, (C.pi k hk).TouchesSites Y W.body := by
  obtain ⟨Y, hy, h | ⟨V, hv, ht', hv'⟩⟩ := hp
  · have hY : (C.pi k hk).TouchesSites Y W.body := by
      refine not_disjoint_iff.2 ⟨_, h, CubeGrid.meeting_mono (subset_siteNbhd W.body 1) ?_⟩
      exact W.2.bondCubes_subset_meeting_dependenceSet _ hq _
        ((C.pi k hk).cubeOf_posCoord_mem_bondCubes _)
    exact ⟨ht.mem_touched M hm W hw ⟨Y, (M.groups _).le hP hy, hY⟩, Y, hy, hY⟩
  · obtain rfl := member_eq ha hd hw (ht.mem_of_mem_touched M hm V hv) hq hv'
    exact ⟨hv, Y, hy, ht'⟩

/-- A bond belongs to at most one linked class ([WL] `lem:word-expansion`). -/
theorem IsTerm.eq_of_mem_groupPlaces (ht : IsTerm Inc IsOld IsVac s)
    (hm : .inr M ∈ s) (hn : .inr M' ∈ s) (hP : P ∈ (M.groups TermGroup.body).parts)
    (hQ : Q ∈ (M'.groups TermGroup.body).parts) (hp : p ∈ M.groupPlaces P)
    (hq : p ∈ M'.groupPlaces Q) : M = M' ∧ P = Q := by
  have tv := ht.touchingValid
  by_cases h : ∃ W : TermGroup C γ hk, .inl (.inl W) ∈ s ∧ p ∈ W.2.places
  · obtain ⟨W, hw, hw'⟩ := h
    obtain ⟨hmw, Y, hy, hY⟩ := tv.member_of_mem_groupPlaces ha hd hm hP hw hp hw'
    obtain ⟨hnw, Z, hz, hZ⟩ := tv.member_of_mem_groupPlaces ha hd hn hQ hw hq hw'
    obtain rfl := tv.eq_of_mem_touched M M' hm hn W hmw hnw
    have hy' := (M.groups _).le hP hy
    have hz' := (M.groups _).le hQ hz
    have hzP : Z ∈ P := by
      by_cases e : Y = Z
      · exact e ▸ hy
      rw [← (M.groups _).part_eq_of_mem hP hy, MarkedConstituent.groups,
        SimpleGraph.mem_part_componentsIn]
      exact ⟨hy', hz', (MarkedConstituent.componentLinks_adj _ _ |>.2
        ⟨e, W, hmw, hY, hZ⟩).reachableIn hy' hz'⟩
    exact ⟨rfl, ((M.groups _).part_eq_of_mem hP hzP).symm.trans
      ((M.groups _).part_eq_of_mem hQ hz)⟩
  obtain ⟨Y, hy, hY | ⟨W, hw, -, hw'⟩⟩ := hp
  · obtain ⟨Z, hz, hZ | ⟨W, hw, -, hw'⟩⟩ := hq
    · have hy' := (M.groups _).le hP hy
      have hz' := (M'.groups _).le hQ hz
      obtain rfl := eq_of_not_disjoint_polymer ha hm hn (not_disjoint_iff.2
        ⟨_, (ht.isMarked hm).cover_subset hy' (CubeGrid.mem_cover.2 ⟨_, hY, rfl⟩),
          (ht.isMarked hn).cover_subset hz' (CubeGrid.mem_cover.2 ⟨_, hZ, rfl⟩)⟩)
      have e : Y = Z := by
        by_contra hne
        exact ((ht.isMarked hm).isComponentFamily.2 hy' hz' hne _ hY _ hZ).1 rfl
      subst Z
      exact ⟨rfl, ((M.groups _).part_eq_of_mem hP hy).symm.trans
        ((M.groups _).part_eq_of_mem hQ hz)⟩
    · exact (h ⟨W, tv.mem_of_mem_touched M' hn W hw, hw'⟩).elim
  · exact (h ⟨W, tv.mem_of_mem_touched M hm W hw, hw'⟩).elim

end TermConstituent
end CoreLean.WilsonLoop
