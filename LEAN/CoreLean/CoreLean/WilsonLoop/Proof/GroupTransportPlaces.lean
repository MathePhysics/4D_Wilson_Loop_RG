module

public import CoreLean.WilsonLoop.Proof.StepGroup

/-!
# The transports left by a step group — [WL] `def:groups-of-step`, `eq:group-product`

The insertion of a group of the step contracts, along the intervals of the group, the insertions
of its untouched members, the tensors of its marked polymers and the transports between them. We
locate the transports: they are the places of the intervals which no tensor factor covers. Each
such place is one arc of one bond.

## Main definitions

* `CyclicArc.single`: the arc of one position at a place.
* `StepGroup.transportArcs`: the one-bond arcs of the transports of a group of the step.

## Main statements

* `Bond.posCoord_mem_bondsIn`: a bond of either orientation is carried by a positive bond of `X`
  iff both its ends lie in `X`.
* `InsertionGroup.posCoord_mem_bondsIn_of_mem_elems`: the bonds of an arc inside the intervals of
  a group are carried by bonds of its dependence set.
* `StepGroup.exists_mem_factors_iff`: the tensor factors cover the places of the untouched members
  and the places occupied by the marked polymers.
* `StepGroup.mem_biUnion_places_transportArcs`: the transports are the complement of the factors.
* `StepGroup.exists_transport_arcs`: the family of arcs for the contraction of the group.

## Implementation notes

One arc per place permits a cut of the ordered product at the head of any factor, also when an
interval is a whole loop. Two traversals of one fine bond are distinct places, hence distinct arcs.
An old occurrence contributes a scalar and no factor (`StepGroup.factors`), so that the places
which only it brings into the group carry transports. So do the arcs added between tied
constituents and the gaps filled within a traversal, also in the group of a single member. The set
of arcs may be empty.

## References

[WL] `eq:old-occurrences`, `def:groups-of-step`, `eq:group-product`, `eq:group-sup`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

/-- The positive bond which carries `b` is a bond of `X` iff both ends of `b` lie in `X`. -/
theorem Bond.posCoord_mem_bondsIn {n : ℕ} [NeZero n] {X : Finset (Site n)} {b : Bond n} :
    b.posCoord ∈ WilsonLoop.bondsIn X ↔ b.site ∈ X ∧ b.plus ∈ X := by
  obtain ⟨x, μ, s⟩ := b
  cases s <;> simp [WilsonLoop.mem_bondsIn, Bond.plus, and_comm]

namespace WilsonLoop

/-! ### Arcs of one position -/

namespace CyclicArc

variable {κ : Type*} {P : κ → ℕ}

/-- The arc of one position at a place. -/
def single (p : Σ c, Fin (P c)) : Σ c, CyclicArc (P c) := ⟨p.1, p.2, 1, p.2.pos⟩

@[simp] theorem len_single (p : Σ c, Fin (P c)) : (single p).2.len = 1 := rfl

@[simp] theorem head_single (p : Σ c, Fin (P c)) : head (single p) = p := rfl

@[simp] theorem places_single (p : Σ c, Fin (P c)) : places (single p) = {p} := by
  refine (eq_of_subset_of_card_le (singleton_subset_iff.2 ?_) (by simp)).symm
  exact head_mem_places (I := single p) Nat.one_pos

theorem single_injective : Function.Injective (single (P := P)) :=
  Function.LeftInverse.injective head_single

/-- The arcs of one position at distinct places are disjoint. -/
theorem pairwiseDisjoint_range_single :
    (Set.range (single (P := P))).PairwiseDisjoint places := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
  simpa [Function.onFun] using fun e : p = q ↦ h (congrArg single e)

end CyclicArc

/-! ### The bonds of a group lie in its dependence set -/

/-- The bonds of an arc whose places belong to a group are carried by bonds of the dependence set
of the group ([WL] `sec:dressed-loops`(a)). -/
theorem InsertionGroup.posCoord_mem_bondsIn_of_mem_elems {n : ℕ} [NeZero n] {g : CubeGrid n}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond n)} (W : InsertionGroup g γ)
    {I : Σ c, CyclicArc (γ c).length} (hI : CyclicArc.places I ⊆ W.places) (ρ : ℕ) {b : Bond n}
    (hb : b ∈ CyclicArc.elems (γ I.1) I.2) : b.posCoord ∈ bondsIn (W.dependenceSet ρ) := by
  obtain ⟨p, hp, rfl⟩ := CyclicArc.mem_elems.1 hb
  have h := W.ends_subset_dependenceSet (hI (CyclicArc.mem_places_mk.2 hp)) ρ
  exact Bond.posCoord_mem_bondsIn.2 ⟨h (by simp), h (by simp)⟩

/-! ### The transports of a group of the step -/

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  (A : StepGroup hk F P)

/-- **The places of the tensor factors of a group** ([WL] `def:groups-of-step`): those of its
untouched members and those occupied by its marked polymers. The intervals of a touched member
are occupied by the marked polymer which touches it. -/
theorem exists_mem_factors_iff [DecidableEq (TermGroup C γ t.label.ord_le)]
    {p : Σ c, Fin (γ c).length} :
    (∃ I ∈ A.factors, p ∈ CyclicArc.places I) ↔
      (∃ W ∈ A.constituents.toLeft.toLeft \
        A.constituents.toRight.biUnion (fun M ↦ M.touched), p ∈ W.2.places) ∨
      ∃ M ∈ A.constituents.toRight, p ∈ M.occupied := by
  constructor
  · rintro ⟨I, ⟨W, hW, hI⟩ | ⟨M, hM, R, hR, hI⟩, hp⟩
    · have hpW := W.2.places_subset_of_mem hI hp
      by_cases h : W ∈ A.constituents.toRight.biUnion fun M ↦ M.touched
      · obtain ⟨M, hM, hWM⟩ := mem_biUnion.1 h
        exact .inr ⟨M, hM, .inr (Set.mem_iUnion₂.2 ⟨W, hWM, hpW⟩)⟩
      · exact .inl ⟨W, mem_sdiff.2 ⟨mem_toLeft.2 (mem_toLeft.2 hW), h⟩, hpW⟩
    · exact .inr ⟨M, mem_toRight.2 hM, MarkedConstituent.groupPlaces_subset hR
        (MarkedConstituent.places_subset_groupPlaces hI hp)⟩
  · rintro (⟨W, hW, hp⟩ | ⟨M, hM, hp⟩)
    · obtain ⟨I, hI, hp⟩ := W.2.mem_places.1 hp
      exact ⟨I, .inl ⟨W, mem_toLeft.1 (mem_toLeft.1 (mem_sdiff.1 hW).1), hI⟩, hp⟩
    · have hM := mem_toRight.1 hM
      obtain ⟨R, hR, I, hI, hp⟩ := A.isTerm.touchingValid.exists_groupPiece hM hp
      exact ⟨I, .inr ⟨M, hM, R, hR, hI⟩, hp⟩

variable [Finite κ]

open scoped Classical in
/-- **The transports of a group of the step** ([WL] `def:groups-of-step`, `eq:group-product`):
one arc of one bond at each place of its intervals which no tensor factor covers. -/
def transportArcs : Finset (Σ c, CyclicArc (γ c).length) :=
  {p ∈ A.toInsertionGroup.places | ¬∃ I ∈ A.factors, p ∈ CyclicArc.places I}.image
    CyclicArc.single

theorem mem_transportArcs {I : Σ c, CyclicArc (γ c).length} :
    I ∈ A.transportArcs ↔ ∃ p ∈ A.toInsertionGroup.places,
      (¬∃ J ∈ A.factors, p ∈ CyclicArc.places J) ∧ CyclicArc.single p = I := by
  simp only [transportArcs, mem_image, mem_filter, and_assoc]

/-- Every transport is along one bond. -/
theorem len_eq_one_of_mem_transportArcs {I : Σ c, CyclicArc (γ c).length}
    (hI : I ∈ A.transportArcs) : I.2.len = 1 := by
  obtain ⟨p, -, -, rfl⟩ := A.mem_transportArcs.1 hI
  exact CyclicArc.len_single p

/-- Distinct transports of a group have disjoint places. -/
theorem pairwiseDisjoint_transportArcs :
    (A.transportArcs : Set (Σ c, CyclicArc (γ c).length)).PairwiseDisjoint CyclicArc.places :=
  CyclicArc.pairwiseDisjoint_range_single.subset fun _ hI ↦
    let ⟨p, _, _, h⟩ := A.mem_transportArcs.1 hI
    ⟨p, h⟩

/-- **The transports are the complement of the tensor factors** in the intervals of the group
([WL] `def:groups-of-step`). -/
theorem mem_biUnion_places_transportArcs {p : Σ c, Fin (γ c).length} :
    p ∈ A.transportArcs.biUnion CyclicArc.places ↔ p ∈ A.toInsertionGroup.places ∧
      ¬∃ I ∈ A.factors, p ∈ CyclicArc.places I := by
  simp only [mem_biUnion, mem_transportArcs]
  constructor
  · rintro ⟨_, ⟨q, hq, h, rfl⟩, hp⟩
    obtain rfl := mem_singleton.1 (CyclicArc.places_single q ▸ hp)
    exact ⟨hq, h⟩
  · exact fun ⟨hp, h⟩ ↦ ⟨_, ⟨p, hp, h, rfl⟩, by simp⟩

/-- The transports lie in the intervals of the group. -/
theorem biUnion_places_transportArcs_subset :
    A.transportArcs.biUnion CyclicArc.places ⊆ A.toInsertionGroup.places :=
  fun _ hp ↦ (A.mem_biUnion_places_transportArcs.1 hp).1

/-- **The transport arcs of a group of the step** ([WL] `def:groups-of-step`, `eq:group-product`):
disjoint arcs of one bond inside the intervals of the group, whose places are exactly those which
no tensor factor covers. The factors cover the untouched members and the places occupied by the
marked polymers, and the bonds of the arcs lie in the dependence set of the group. These are the
hypotheses on the transports in the bound `eq:group-sup` of the contraction. -/
theorem exists_transport_arcs [DecidableEq (TermGroup C γ t.label.ord_le)] (ρ : ℕ) :
    ∃ S : Finset (Σ i, CyclicArc (γ i).length),
      (↑S : Set (Σ i, CyclicArc (γ i).length)).PairwiseDisjoint CyclicArc.places ∧
      S.biUnion CyclicArc.places ⊆ A.toInsertionGroup.places ∧
      (∀ I ∈ S, I.2.len = 1) ∧
      (∀ p, p ∈ S.biUnion CyclicArc.places ↔ p ∈ A.toInsertionGroup.places ∧
        ¬∃ I ∈ A.factors, p ∈ CyclicArc.places I) ∧
      (∀ p, (∃ I ∈ A.factors, p ∈ CyclicArc.places I) ↔
        (∃ W ∈ A.constituents.toLeft.toLeft \
          A.constituents.toRight.biUnion (fun M ↦ M.touched), p ∈ W.2.places) ∨
        ∃ M ∈ A.constituents.toRight, p ∈ M.occupied) ∧
      ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
        b.posCoord ∈ bondsIn (A.toInsertionGroup.dependenceSet ρ) :=
  ⟨A.transportArcs, A.pairwiseDisjoint_transportArcs, A.biUnion_places_transportArcs_subset,
    fun _ ↦ A.len_eq_one_of_mem_transportArcs, fun _ ↦ A.mem_biUnion_places_transportArcs,
    fun _ ↦ A.exists_mem_factors_iff, fun _ hI _ ↦
      A.toInsertionGroup.posCoord_mem_bondsIn_of_mem_elems
        ((subset_biUnion_of_mem _ hI).trans A.biUnion_places_transportArcs_subset) ρ⟩

end StepGroup

end WilsonLoop

end CoreLean
