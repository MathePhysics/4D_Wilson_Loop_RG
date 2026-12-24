module

public import CoreLean.WilsonLoop.Core.InsertionGroups
public import CoreLean.WilsonLoop.Core.LoopWordExpansion

@[expose] public section

/-!
# The places of a family of groups: the loops with the intervals of the members collapsed

The word of a family `𝔅` of groups at the configuration `e^{iηH(s, B')}U_{k+1}` ([WL]
`sec:localisation-expansion`, the function `Φ_𝔅(s)`) is a multilinear function of its *factors*:
the transports along the fine bonds of the loops outside the intervals of the members, and the
insertions of the members.  In the word of the loops (`CoreLean.WilsonLoop.loopsWord`, with the
transports `T = 1` between the places) these factors sit at the places of the loops *with the
intervals of the members collapsed*: a fine bond outside the intervals is one place, and an interval
is one place, carrying a factor of the insertion of its member ([WL] `sec:dressed-loops`(b), (c)).

The collapse is defined for any finite set `𝓘` of arcs of cyclic sequences.  The *leading places*
of `𝓘` are the places which no arc covers and the first places of the arcs
(`CoreLean.WilsonLoop.CyclicArc.IsHead`); the collapsed sequence `c` is the list of the leading
positions of `c` in the order of the sequence (`CoreLean.WilsonLoop.CyclicArc.heads`), and a place
of the collapsed sequences is sent to its leading place (`CoreLean.WilsonLoop.CyclicArc.headPlace`),
a bijection onto the leading places.  For the arcs of a family the factors of the word are the
free places and the members (`CoreLean.WilsonLoop.familyFactors`); a free place is the place of the
collapsed loops which leads at it, a member the places which lead at its intervals
(`CoreLean.WilsonLoop.familyFactorPlaces`), and these sets of places are an indexed partition
(`CoreLean.WilsonLoop.IsArcFamily.indexedPartition`): they are the index data `b` of the expansion
`CoreLean.WilsonLoop.familyLoopsWord_apply_one_eq_sum`, with the bonds `(γ c).get p` of the free
places and the dependence sets `X^+_W` of the members.

## Main definitions

* `CoreLean.WilsonLoop.CyclicArc.head`: the first place of an arc.
* `CoreLean.WilsonLoop.CyclicArc.IsHead`, `CoreLean.WilsonLoop.CyclicArc.heads`,
  `CoreLean.WilsonLoop.CyclicArc.headPlace`: the leading places of a set of arcs, the collapsed
  sequences, and the leading place of a place of the collapsed sequences.
* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs`: a set of nonempty, pairwise disjoint arcs.
* `CoreLean.WilsonLoop.IsArcFamily`: the intervals of the members of a family are nonempty sets of
  arcs, no arc is an interval of two members, and the intervals are disjoint arcs ([WL]
  `sec:dressed-loops`(a)).
* `CoreLean.WilsonLoop.familyFactors`, `CoreLean.WilsonLoop.familyFactorPlaces`: the factors of
  the word of a family and their places on the collapsed loops.
* `CoreLean.WilsonLoop.CubeGrid.familyFactorCubes`: the cubes on which the factors of the word of a
  family depend.
* `CoreLean.WilsonLoop.IsArcFamily.indexedPartition`: the places of the factors partition the
  places of the collapsed loops.
* `CoreLean.WilsonLoop.IsArcFamily.collapsedIntervalPlaceEquiv`: the places of a member on the
  collapsed loops are its intervals.

## Main statements

* `CoreLean.WilsonLoop.CyclicArc.headPlace_injective`, `CoreLean.WilsonLoop.CyclicArc.isHead_iff`:
  the places of the collapsed sequences are the leading places;
  `CoreLean.WilsonLoop.CyclicArc.pairwise_lt_heads`: in the order of the sequence;
  `CoreLean.WilsonLoop.CyclicArc.heads_empty`, `CoreLean.WilsonLoop.CyclicArc.heads_eq_nil_iff`:
  without arcs nothing collapses, and a collapsed sequence is empty iff the sequence is.
* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.isHead_iff`: a place of a disjoint arc leads iff it
  is the first place of the arc.
* `CoreLean.WilsonLoop.isArcFamily_iff`: a family of arcs is a family of nonempty sets of
  nonempty arcs whose pairs `(W, I)` are pairwise disjoint.
* `CoreLean.WilsonLoop.isArcFamily_empty`, `CoreLean.WilsonLoop.IsArcFamily.mono`: the empty
  family and the subfamilies of a family of arcs are families of arcs;
  `CoreLean.WilsonLoop.CyclicArc.isDisjointArcs_empty`,
  `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.mono`: the same for sets of disjoint arcs.
* `CoreLean.WilsonLoop.IsInsertionFamily.isArcFamily`: a family of groups is a family of arcs.
* `CoreLean.WilsonLoop.familyFactorPlaces_inl_of_notMem`: a free place is one place of the
  collapsed loops.
* `CoreLean.WilsonLoop.CubeGrid.not_disjoint_biUnion_familyFactorCubes_iff`,
  `CoreLean.WilsonLoop.CubeGrid.not_disjoint_biUnion_familyFactorCubes_insertionFamily_iff`: a set
  of cubes is *active* for the factors of a family iff it meets the cubes of a fine bond of a loop
  (in [WL], the cube in which the bond lies) or touches a member ([WL]
  `sec:localisation-expansion`), the bonds of the intervals of a member meeting only cubes which
  touch it (`CoreLean.WilsonLoop.InsertionGroup.bondCubes_subset_meeting_dependenceSet`).

## Implementation notes

* **The order of the collapsed loops.**  The leading positions are listed from the base point of
  the loop.  If an arc contains the base point and does not begin there, its place comes last, at
  its first position, and the positions of the arc before it are skipped: the collapsed loop is
  then read from the place after that arc, which is again a reading of the loop in its cyclic
  order.  The words of [WL] are traces, formed in the cyclic order of each loop.  The words of
  the collapsed loops are those of [WL] (`Core/FamilyWord.lean`,
  `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.loopsWord_one_collapsedFactor`).
* **The members are of any type** `Q` with their intervals `ints W`; for the groups of a term,
  made at several steps, `Q = Σ j, InsertionGroup (π j) γ` (`IsInsertionFamily.isArcFamily`).  The
  places of the members are those of the family of their intervals `𝔅.biUnion ints`.
* The factors are indexed by `(Σ c, Fin (P c)) ⊕ Q`: a free place `x` stands for the transport
  along its bond, and the sets of places of the other places are junk (`familyFactors` contains
  only the free places).

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section
  `sec:dressed-loops`(a)–(c); Section `sec:localisation-expansion`, "The expansion of a word", the
  remarks after `eq:parameter-expansion` and "Arcs and groups", `lem:word-expansion`.
-/

open Finset

namespace CoreLean.WilsonLoop

/-! ### The collapse of a set of arcs -/

namespace CyclicArc

variable {κ : Type*} {P : κ → ℕ}

/-- **The first place of an arc** `(c, a)`: the place `(c, start)`. -/
def head (I : Σ c, CyclicArc (P c)) : Σ c, Fin (P c) := ⟨I.1, I.2.start⟩

@[simp]
theorem head_mk {c : κ} (a : CyclicArc (P c)) : head ⟨c, a⟩ = ⟨c, a.start⟩ :=
  rfl

/-- A nonempty arc begins at its start. -/
theorem start_mem_positions {P : ℕ} {a : CyclicArc P} (h : 0 < a.len) : a.start ∈ a.positions :=
  mem_positions.2 ⟨0, h, Fin.ext (by simp [pos, Nat.mod_eq_of_lt a.start.isLt])⟩

/-- A nonempty arc contains its first place. -/
theorem head_mem_places {I : Σ c, CyclicArc (P c)} (h : 0 < I.2.len) : head I ∈ places I := by
  obtain ⟨c, a⟩ := I
  exact mem_places_mk.2 (start_mem_positions h)

/-- **A set of disjoint arcs** ([WL] `sec:dressed-loops`(a), the intervals of a family): the arcs
of `𝓘` are nonempty and pairwise disjoint. -/
structure IsDisjointArcs (𝓘 : Finset (Σ c, CyclicArc (P c))) : Prop where
  /-- The arcs are nonempty. -/
  len_pos : ∀ I ∈ 𝓘, 0 < I.2.len
  /-- The arcs are pairwise disjoint. -/
  pairwiseDisjoint : (𝓘 : Set (Σ c, CyclicArc (P c))).PairwiseDisjoint places

/-- Two disjoint arcs which share a place are equal. -/
theorem IsDisjointArcs.eq_of_mem_places {𝓘 : Finset (Σ c, CyclicArc (P c))}
    (h : IsDisjointArcs 𝓘) {I J : Σ c, CyclicArc (P c)} (hI : I ∈ 𝓘) (hJ : J ∈ 𝓘)
    {x : Σ c, Fin (P c)} (hxI : x ∈ places I) (hxJ : x ∈ places J) : I = J :=
  by_contra fun hne ↦ disjoint_left.1 (h.pairwiseDisjoint hI hJ hne) hxI hxJ

/-- The empty set of arcs is a set of disjoint arcs. -/
@[simp]
theorem isDisjointArcs_empty : IsDisjointArcs (∅ : Finset (Σ c, CyclicArc (P c))) :=
  ⟨by simp, by simp⟩

/-- **A subset of a set of disjoint arcs is a set of disjoint arcs.** -/
theorem IsDisjointArcs.mono {𝓘 𝓙 : Finset (Σ c, CyclicArc (P c))} (h : IsDisjointArcs 𝓘)
    (h' : 𝓙 ⊆ 𝓘) : IsDisjointArcs 𝓙 :=
  ⟨fun I hI ↦ h.len_pos I (h' hI), h.pairwiseDisjoint.subset (coe_subset.2 h')⟩

variable [DecidableEq κ] (𝓘 : Finset (Σ c, CyclicArc (P c)))

/-- **The leading places of a set of arcs**: the places which no arc of `𝓘` covers, and the first
places of the arcs.  Collapsing each arc to its first place leaves the leading places. -/
def IsHead (x : Σ c, Fin (P c)) : Prop :=
  x ∉ 𝓘.biUnion places ∨ ∃ I ∈ 𝓘, head I = x

instance : DecidablePred (IsHead 𝓘) := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- **The collapsed sequence** `c`: the leading positions of the sequence `c`, in its order from
the position `0` (in [WL], a loop with the intervals of a family collapsed). -/
def heads (c : κ) : List (Fin (P c)) :=
  (List.finRange (P c)).filter fun p ↦ IsHead 𝓘 ⟨c, p⟩

/-- **The leading place of a place of the collapsed sequences**: the place `i` of the collapsed
sequence `c` is the position `(heads 𝓘 c)[i]` of the sequence `c`. -/
def headPlace (i : Σ c, Fin (heads 𝓘 c).length) : Σ c, Fin (P c) :=
  ⟨i.1, (heads 𝓘 i.1).get i.2⟩

variable {𝓘}

@[simp]
theorem mem_heads {c : κ} {p : Fin (P c)} : p ∈ heads 𝓘 c ↔ IsHead 𝓘 ⟨c, p⟩ := by
  simp [heads]

/-- Without arcs every place leads, and the collapsed sequences are the sequences. -/
@[simp]
theorem heads_empty (c : κ) : heads (∅ : Finset (Σ c, CyclicArc (P c))) c = List.finRange (P c) :=
  List.filter_eq_self.2 fun _ _ ↦ by simp [IsHead]

theorem isHead_of_notMem {x : Σ c, Fin (P c)} (hx : x ∉ 𝓘.biUnion places) : IsHead 𝓘 x :=
  .inl hx

theorem isHead_head {I : Σ c, CyclicArc (P c)} (hI : I ∈ 𝓘) : IsHead 𝓘 (head I) :=
  .inr ⟨I, hI, rfl⟩

/-- **A collapsed sequence is empty iff the sequence is**: a place of the sequence which no arc
covers leads, and so does the first place of an arc which covers it. -/
@[simp]
theorem heads_eq_nil_iff {c : κ} : heads 𝓘 c = [] ↔ P c = 0 := by
  refine ⟨fun h ↦ Nat.eq_zero_of_not_pos fun hP ↦ ?_, fun h ↦ List.eq_nil_of_length_eq_zero <|
    Nat.le_zero.1 <| (List.length_filter_le _ _).trans (by simp [h])⟩
  by_cases hx : (⟨c, ⟨0, hP⟩⟩ : Σ c, Fin (P c)) ∈ 𝓘.biUnion places
  · obtain ⟨⟨c', a⟩, hI, hx⟩ := mem_biUnion.1 hx
    obtain rfl : c = c' := fst_eq_of_mem_places hx
    simpa [h] using mem_heads.2 (isHead_head (P := P) hI)
  · simpa [h] using mem_heads.2 (isHead_of_notMem hx)

variable (𝓘)

theorem nodup_heads (c : κ) : (heads 𝓘 c).Nodup :=
  (List.nodup_finRange _).filter _

/-- The leading positions are listed in the order of the sequence. -/
theorem pairwise_lt_heads (c : κ) : (heads 𝓘 c).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

@[simp]
theorem headPlace_fst (i : Σ c, Fin (heads 𝓘 c).length) : (headPlace 𝓘 i).1 = i.1 :=
  rfl

theorem isHead_headPlace (i : Σ c, Fin (heads 𝓘 c).length) : IsHead 𝓘 (headPlace 𝓘 i) :=
  mem_heads.1 (List.get_mem _ _)

/-- Distinct places of the collapsed sequences lead at distinct places. -/
theorem headPlace_injective : Function.Injective (headPlace 𝓘) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  simp only [headPlace, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  rw [(nodup_heads 𝓘 c).get_inj_iff.1 (eq_of_heq h)]

variable {𝓘}

/-- **The places of the collapsed sequences are the leading places.** -/
theorem isHead_iff {x : Σ c, Fin (P c)} : IsHead 𝓘 x ↔ ∃ i, headPlace 𝓘 i = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isHead_headPlace 𝓘 i⟩
  obtain ⟨c, p⟩ := x
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 (mem_heads.2 hx)
  exact ⟨⟨c, i⟩, by rw [headPlace, hi]⟩

/-- **A place of an arc of a set of disjoint arcs leads iff it is the first place of the arc.** -/
theorem IsDisjointArcs.isHead_iff (h : IsDisjointArcs 𝓘) {I : Σ c, CyclicArc (P c)} (hI : I ∈ 𝓘)
    {x : Σ c, Fin (P c)} (hx : x ∈ places I) : IsHead 𝓘 x ↔ head I = x := by
  refine ⟨fun hx' ↦ ?_, fun he ↦ he ▸ isHead_head hI⟩
  rcases hx' with hx' | ⟨J, hJ, rfl⟩
  · exact absurd (mem_biUnion.2 ⟨I, hI, hx⟩) hx'
  · rw [h.eq_of_mem_places hI hJ hx (head_mem_places (h.len_pos J hJ))]

variable (𝓘)

/-- **The places of the collapsed sequences are the leading places**, as an equivalence. -/
noncomputable def headPlaceEquiv : (Σ c, Fin (heads 𝓘 c).length) ≃ {x // IsHead 𝓘 x} :=
  .ofBijective (fun i ↦ ⟨headPlace 𝓘 i, isHead_headPlace 𝓘 i⟩)
    ⟨fun _ _ h ↦ headPlace_injective 𝓘 congr($h.1), fun x ↦
      (isHead_iff.1 x.2).imp fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem coe_headPlaceEquiv (i : Σ c, Fin (heads 𝓘 c).length) :
    (headPlaceEquiv 𝓘 i : Σ c, Fin (P c)) = headPlace 𝓘 i :=
  rfl

@[simp]
theorem headPlace_headPlaceEquiv_symm (x : {x // IsHead 𝓘 x}) :
    headPlace 𝓘 ((headPlaceEquiv 𝓘).symm x) = x :=
  congr($((headPlaceEquiv 𝓘).apply_symm_apply x).1)

end CyclicArc

/-! ### The arcs of a family -/

section Family

open CyclicArc

variable {κ : Type*} [DecidableEq κ] {P : κ → ℕ} {Q : Type*}
  (ints : Q → Finset (Σ c, CyclicArc (P c)))

/-- **The intervals of a family of groups** ([WL] `sec:dressed-loops`(a)): each member `W ∈ 𝔅`
has a nonempty set `ints W` of arcs, no arc is an interval of two members, and the intervals of
all the members are nonempty and pairwise disjoint (the intervals of a group are pairwise
disjoint, and the intervals of a family too).  `isArcFamily_iff` states it with the pairwise
disjointness of the pairs `(W, I)`. -/
structure IsArcFamily (𝔅 : Finset Q) : Prop where
  /-- Every member has an interval. -/
  nonempty : ∀ W ∈ 𝔅, (ints W).Nonempty
  /-- No arc is an interval of two members. -/
  pairwiseDisjoint_ints : (𝔅 : Set Q).PairwiseDisjoint ints
  /-- The intervals of the members are nonempty and pairwise disjoint. -/
  isDisjointArcs : IsDisjointArcs (𝔅.biUnion ints)

variable {ints} {𝔅 : Finset Q}

/-- **Two arcs of a family which meet are the same arc of the same member.** -/
theorem IsArcFamily.eq_of_not_disjoint (h : IsArcFamily ints 𝔅) {W W' : Q} (hW : W ∈ 𝔅)
    (hW' : W' ∈ 𝔅) {I I' : Σ c, CyclicArc (P c)} (hI : I ∈ ints W) (hI' : I' ∈ ints W')
    (hd : ¬Disjoint (places I) (places I')) : W = W' ∧ I = I' := by
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hd
  obtain rfl := h.isDisjointArcs.eq_of_mem_places (mem_biUnion.2 ⟨W, hW, hI⟩)
    (mem_biUnion.2 ⟨W', hW', hI'⟩) hx hx'
  exact ⟨by_contra fun hne ↦ disjoint_left.1 (h.pairwiseDisjoint_ints hW hW' hne) hI hI', rfl⟩

/-- **Two arcs of a family with the same first place are the same arc of the same member.** -/
theorem IsArcFamily.eq_of_head_eq (h : IsArcFamily ints 𝔅) {W W' : Q} (hW : W ∈ 𝔅)
    (hW' : W' ∈ 𝔅) {I I' : Σ c, CyclicArc (P c)} (hI : I ∈ ints W) (hI' : I' ∈ ints W')
    (he : head I = head I') : W = W' ∧ I = I' :=
  h.eq_of_not_disjoint hW hW' hI hI' <| not_disjoint_iff.2
    ⟨head I, head_mem_places (h.isDisjointArcs.len_pos I (mem_biUnion.2 ⟨W, hW, hI⟩)),
      he ▸ head_mem_places (h.isDisjointArcs.len_pos I' (mem_biUnion.2 ⟨W', hW', hI'⟩))⟩

/-- **A family of arcs, with the disjointness of the pairs `(W, I)`**: the members have nonempty
sets of nonempty arcs, and the places of the arcs `I ∈ ints W` of distinct pairs `(W, I)` are
disjoint. -/
theorem isArcFamily_iff : IsArcFamily ints 𝔅 ↔ (∀ W ∈ 𝔅, (ints W).Nonempty) ∧
    (∀ W ∈ 𝔅, ∀ I ∈ ints W, 0 < I.2.len) ∧
    (𝔅.sigma ints : Set (Σ _ : Q, Σ c, CyclicArc (P c))).PairwiseDisjoint fun x ↦ places x.2 := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun W hW I hI ↦ h.isDisjointArcs.len_pos I
      (mem_biUnion.2 ⟨W, hW, hI⟩), ?_⟩, fun ⟨hne, hlen, hd⟩ ↦ ⟨hne, ?_, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨W, I⟩ hx ⟨W', I'⟩ hx' hne
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hx hx'
    by_cases hII : I = I'
    · subst hII
      exact absurd (disjoint_left.1 (h.pairwiseDisjoint_ints hx.1 hx'.1 fun he ↦ hne (by
        rw [he])) hx.2 hx'.2) (by simp)
    · exact h.isDisjointArcs.pairwiseDisjoint (mem_biUnion.2 ⟨W, hx.1, hx.2⟩)
        (mem_biUnion.2 ⟨W', hx'.1, hx'.2⟩) hII
  · refine fun W hW W' hW' hne ↦ disjoint_left.2 fun I hI hI' ↦ ?_
    have hI₀ := head_mem_places (hlen W hW I hI)
    exact disjoint_left.1 (hd (x := ⟨W, I⟩) (y := ⟨W', I⟩) (by simp [hW, hI])
      (by simp [hW', hI']) fun he ↦ hne congr($he.1)) hI₀ hI₀
  · intro I hI
    obtain ⟨W, hW, hI⟩ := mem_biUnion.1 hI
    exact hlen W hW I hI
  · intro I hI J hJ hne
    obtain ⟨W, hW, hI⟩ := mem_biUnion.1 (mem_coe.1 hI)
    obtain ⟨W', hW', hJ⟩ := mem_biUnion.1 (mem_coe.1 hJ)
    exact hd (x := ⟨W, I⟩) (y := ⟨W', J⟩) (by simp [hW, hI]) (by simp [hW', hJ])
      fun he ↦ hne congr($he.2)

/-- The empty family is a family of arcs. -/
@[simp]
theorem isArcFamily_empty : IsArcFamily ints ∅ where
  nonempty := by simp
  pairwiseDisjoint_ints := by simp
  isDisjointArcs := by simp

/-- **A subfamily of a family of arcs is a family of arcs.** -/
theorem IsArcFamily.mono (h : IsArcFamily ints 𝔅) {𝔅' : Finset Q} (h' : 𝔅' ⊆ 𝔅) :
    IsArcFamily ints 𝔅' where
  nonempty W hW := h.nonempty W (h' hW)
  pairwiseDisjoint_ints := h.pairwiseDisjoint_ints.subset (coe_subset.2 h')
  isDisjointArcs := h.isDisjointArcs.mono (biUnion_subset_biUnion_of_subset_left _ h')

/-- The first place of an arc of a family is covered by the arcs of the family. -/
theorem IsArcFamily.head_mem_biUnion (h : IsArcFamily ints 𝔅) {W : Q} (hW : W ∈ 𝔅)
    {I : Σ c, CyclicArc (P c)} (hI : I ∈ ints W) : head I ∈ (𝔅.biUnion ints).biUnion places :=
  have hI : I ∈ 𝔅.biUnion ints := mem_biUnion.2 ⟨W, hW, hI⟩
  mem_biUnion.2 ⟨I, hI, head_mem_places (h.isDisjointArcs.len_pos I hI)⟩

/-! ### The factors of the word of a family and their places -/

variable [Fintype κ] (ints 𝔅)

/-- **The factors of the word of a family** ([WL] `sec:localisation-expansion`, the factors of
`Φ_𝔅(s)`): the places of the loops which no interval of `𝔅` covers, standing for the transports
along their fine bonds, and the members of `𝔅`, standing for their insertions. -/
def familyFactors : Finset ((Σ c, Fin (P c)) ⊕ Q) :=
  ((𝔅.biUnion ints).biUnion places)ᶜ.disjSum 𝔅

/-- **The places of the factors of the word of a family** on the loops with the intervals of the
members collapsed: a free place `x` is the one place which leads at `x`, and a member `W` has the
places which lead at its intervals, one for each interval. -/
def familyFactorPlaces :
    (Σ c, Fin (P c)) ⊕ Q → Finset (Σ c, Fin (heads (𝔅.biUnion ints) c).length) :=
  Sum.elim (fun x ↦ univ.filter fun i ↦ headPlace _ i = x)
    fun W ↦ univ.filter fun i ↦ ∃ I ∈ ints W, head I = headPlace _ i

variable {ints 𝔅}

@[simp]
theorem inl_mem_familyFactors {x : Σ c, Fin (P c)} :
    .inl x ∈ familyFactors ints 𝔅 ↔ x ∉ (𝔅.biUnion ints).biUnion places := by
  simp [familyFactors]

@[simp]
theorem inr_mem_familyFactors {W : Q} : .inr W ∈ familyFactors ints 𝔅 ↔ W ∈ 𝔅 := by
  simp [familyFactors]

@[simp]
theorem mem_familyFactorPlaces_inl {x : Σ c, Fin (P c)}
    {i : Σ c, Fin (heads (𝔅.biUnion ints) c).length} :
    i ∈ familyFactorPlaces ints 𝔅 (.inl x) ↔ headPlace _ i = x := by
  simp [familyFactorPlaces]

@[simp]
theorem mem_familyFactorPlaces_inr {W : Q} {i : Σ c, Fin (heads (𝔅.biUnion ints) c).length} :
    i ∈ familyFactorPlaces ints 𝔅 (.inr W) ↔ ∃ I ∈ ints W, head I = headPlace _ i := by
  simp [familyFactorPlaces]

/-- **A free place is one place of the collapsed loops.** -/
theorem familyFactorPlaces_inl_of_notMem {x : Σ c, Fin (P c)}
    (hx : x ∉ (𝔅.biUnion ints).biUnion places) :
    familyFactorPlaces ints 𝔅 (.inl x) = {(headPlaceEquiv _).symm ⟨x, isHead_of_notMem hx⟩} := by
  ext i
  rw [mem_familyFactorPlaces_inl, mem_singleton, Equiv.eq_symm_apply, Subtype.ext_iff,
    coe_headPlaceEquiv]

/-- Two factors of a family share no place. -/
theorem IsArcFamily.eq_of_mem_familyFactorPlaces (h : IsArcFamily ints 𝔅)
    {a a' : (Σ c, Fin (P c)) ⊕ Q} (ha : a ∈ familyFactors ints 𝔅) (ha' : a' ∈ familyFactors ints 𝔅)
    {i : Σ c, Fin (heads (𝔅.biUnion ints) c).length} (hi : i ∈ familyFactorPlaces ints 𝔅 a)
    (hi' : i ∈ familyFactorPlaces ints 𝔅 a') : a = a' := by
  rcases a with x | W <;> rcases a' with x' | W'
  · rw [mem_familyFactorPlaces_inl] at hi hi'
    rw [← hi, ← hi']
  · obtain ⟨I, hI, he⟩ := mem_familyFactorPlaces_inr.1 hi'
    rw [mem_familyFactorPlaces_inl] at hi
    rw [inl_mem_familyFactors, ← hi, ← he] at ha
    exact absurd (h.head_mem_biUnion (inr_mem_familyFactors.1 ha') hI) ha
  · obtain ⟨I, hI, he⟩ := mem_familyFactorPlaces_inr.1 hi
    rw [mem_familyFactorPlaces_inl] at hi'
    rw [inl_mem_familyFactors, ← hi', ← he] at ha'
    exact absurd (h.head_mem_biUnion (inr_mem_familyFactors.1 ha) hI) ha'
  · obtain ⟨I, hI, he⟩ := mem_familyFactorPlaces_inr.1 hi
    obtain ⟨I', hI', he'⟩ := mem_familyFactorPlaces_inr.1 hi'
    rw [(h.eq_of_head_eq (inr_mem_familyFactors.1 ha) (inr_mem_familyFactors.1 ha') hI hI'
      (he.trans he'.symm)).1]

/-- Every place of the collapsed loops is a place of a factor of the family. -/
theorem exists_mem_familyFactorPlaces (i : Σ c, Fin (heads (𝔅.biUnion ints) c).length) :
    ∃ a ∈ familyFactors ints 𝔅, i ∈ familyFactorPlaces ints 𝔅 a := by
  rcases isHead_headPlace _ i with hx | ⟨I, hI, he⟩
  · exact ⟨.inl _, inl_mem_familyFactors.2 hx, mem_familyFactorPlaces_inl.2 rfl⟩
  · obtain ⟨W, hW, hI⟩ := mem_biUnion.1 hI
    exact ⟨.inr W, inr_mem_familyFactors.2 hW, mem_familyFactorPlaces_inr.2 ⟨I, hI, he⟩⟩

/-- Every factor of a family has a place. -/
theorem IsArcFamily.familyFactorPlaces_nonempty (h : IsArcFamily ints 𝔅)
    {a : (Σ c, Fin (P c)) ⊕ Q} (ha : a ∈ familyFactors ints 𝔅) :
    (familyFactorPlaces ints 𝔅 a).Nonempty := by
  rcases a with x | W
  · rw [familyFactorPlaces_inl_of_notMem (inl_mem_familyFactors.1 ha)]
    exact singleton_nonempty _
  · have hW := inr_mem_familyFactors.1 ha
    obtain ⟨I, hI⟩ := h.nonempty W hW
    obtain ⟨i, hi⟩ := isHead_iff.1 (isHead_head (mem_biUnion.2 ⟨W, hW, hI⟩))
    exact ⟨i, mem_familyFactorPlaces_inr.2 ⟨I, hI, hi.symm⟩⟩

/-- **The places of the factors of a family partition the places of the collapsed loops**
([WL] `sec:dressed-loops`(c): the word of a family alternates the transports along the bonds
outside the intervals with the factors of the insertions at the intervals): the index data of
the expansion `familyLoopsWord_apply_one_eq_sum` of the word of the family. -/
noncomputable def IsArcFamily.indexedPartition (h : IsArcFamily ints 𝔅) :
    IndexedPartition fun a : familyFactors ints 𝔅 ↦
      (familyFactorPlaces ints 𝔅 a : Set (Σ c, Fin (heads (𝔅.biUnion ints) c).length)) :=
  .mk' _ (fun a a' hne ↦ Set.disjoint_left.2 fun _ hi hi' ↦
      hne (Subtype.ext (h.eq_of_mem_familyFactorPlaces a.2 a'.2 hi hi')))
    (fun a ↦ coe_nonempty.2 (h.familyFactorPlaces_nonempty a.2))
    fun i ↦ (exists_mem_familyFactorPlaces i).elim fun a ha ↦ ⟨⟨a, ha.1⟩, ha.2⟩

/-- **The places of a member on the collapsed loops are its intervals**: the place of an interval
`I` of a member `W ∈ 𝔅` is the place of the collapsed loops which leads at its first place. -/
noncomputable def IsArcFamily.collapsedIntervalPlaceEquiv (h : IsArcFamily ints 𝔅) {W : Q}
    (hW : W ∈ 𝔅) : ints W ≃ familyFactorPlaces ints 𝔅 (.inr W) :=
  .ofBijective (fun I ↦ ⟨(headPlaceEquiv _).symm ⟨head I.1, isHead_head
      (mem_biUnion.2 ⟨W, hW, I.2⟩)⟩, mem_familyFactorPlaces_inr.2 ⟨I.1, I.2, by simp⟩⟩)
    ⟨fun I I' he ↦ Subtype.ext (h.eq_of_head_eq hW hW I.2 I'.2 (by
        simpa using congr(headPlace _ $(congrArg Subtype.val he)))).2,
      fun i ↦ by
        obtain ⟨I, hI, he⟩ := mem_familyFactorPlaces_inr.1 i.2
        exact ⟨⟨I, hI⟩, Subtype.ext ((Equiv.symm_apply_eq _).2 (Subtype.ext he))⟩⟩

/-- The place of an interval leads at the first place of the interval. -/
@[simp]
theorem IsArcFamily.headPlace_collapsedIntervalPlaceEquiv (h : IsArcFamily ints 𝔅) {W : Q}
    (hW : W ∈ 𝔅) (I : ints W) : headPlace _ (h.collapsedIntervalPlaceEquiv hW I).1 = head I.1 :=
  headPlace_headPlaceEquiv_symm _ _

/-- The place of an interval lies on the loop of the interval. -/
@[simp]
theorem IsArcFamily.fst_collapsedIntervalPlaceEquiv (h : IsArcFamily ints 𝔅) {W : Q}
    (hW : W ∈ 𝔅) (I : ints W) : (h.collapsedIntervalPlaceEquiv hW I).1.1 = I.1.1 := by
  rw [← headPlace_fst, h.headPlace_collapsedIntervalPlaceEquiv]
  rfl

end Family

/-! ### The families of groups -/

section Groups

variable {n : ℕ} {κ : Type*} {γ : κ → List (Bond n)} {ι : Type*} {π : ι → CubeGrid n}
  {Incompatible : (Σ j, InsertionGroup (π j) γ) → (Σ j, InsertionGroup (π j) γ) → Prop}

/-- **A family of groups is a family of arcs** ([WL] `sec:dressed-loops`(a)): the groups of a
term, made at the steps `j` on the grids `π j`, have nonempty sets of pairwise disjoint nonempty
intervals, and the intervals of a family are pairwise disjoint. -/
theorem IsInsertionFamily.isArcFamily [DecidableEq κ] {𝔅 : Finset (Σ j, InsertionGroup (π j) γ)}
    (h : IsInsertionFamily Incompatible (fun W ↦ W.2.places) 𝔅) :
    IsArcFamily (fun W ↦ W.2.intervals) 𝔅 :=
  isArcFamily_iff.2 ⟨fun W _ ↦ W.2.intervals_nonempty, fun W _ ↦ W.2.len_pos, by
    rintro ⟨W, I⟩ hx ⟨W', I'⟩ hx' hne
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hx hx'
    by_cases hWW : W = W'
    · subst hWW
      exact W.2.pairwiseDisjoint_places hx.2 hx'.2 fun he ↦ hne (by rw [he])
    · exact (h.pairwiseDisjoint hx.1 hx'.1 hWW).mono (W.2.places_subset_of_mem hx.2)
        (W'.2.places_subset_of_mem hx'.2)⟩

end Groups

/-! ### The active sets of cubes of a family -/

namespace CubeGrid

open CyclicArc

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {κ : Type*} [Fintype κ] [DecidableEq κ]
  {γ : κ → List (Bond n)} {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {𝔅 : Finset Q}

section FactorCubes

omit [Fintype κ] [DecidableEq κ]

variable (γ) (bc : Bond n → Finset g.Idx) (dep : Q → Finset (Site n))

/-- **The cubes on which the factors of the word of a family depend** ([WL]
`sec:localisation-expansion`, the remark after `eq:parameter-expansion`): the factors of the
collapsed word of a family of arcs of the loops `γ_c` are the transports along the free bonds
`(γ c).get j` and the insertions of the members `W`; the transport along a bond `b` depends on the
cubes `bc b` (in [WL] the cube in which the bond lies), the insertion of `W` on the cubes which
meet its dependence set `dep W` (`CubeGrid.wordFactorCubes`). -/
def familyFactorCubes : (Σ c, Fin (γ c).length) ⊕ Q → Finset g.Idx :=
  g.wordFactorCubes (fun x : Σ c, Fin (γ c).length ↦ bc ((γ x.1).get x.2)) dep

@[simp]
theorem familyFactorCubes_inl (x : Σ c, Fin (γ c).length) :
    g.familyFactorCubes γ bc dep (.inl x) = bc ((γ x.1).get x.2) :=
  rfl

@[simp]
theorem familyFactorCubes_inr (W : Q) :
    g.familyFactorCubes γ bc dep (.inr W) = g.meeting (dep W) :=
  rfl

end FactorCubes

/-- **Active sets of cubes for the factors of a family** ([WL] `sec:localisation-expansion`: a
component is *active* for `𝔅` if it contains a fine bond of a loop or touches a member of `𝔅`): for
the sets `bc b` of cubes of the transports along the bonds `b` (in [WL] the cube in which the bond
lies), if the cubes of a fine bond of an interval of a member touch the member, a set `Y` of cubes
meets the cubes on which a factor of the word of `𝔅` depends (`CubeGrid.familyFactorCubes`) iff
it meets the cubes of a fine bond of a loop, outside the intervals or not, or touches a member. -/
theorem not_disjoint_biUnion_familyFactorCubes_iff {bc : Bond n → Finset g.Idx}
    {dep : Q → Finset (Site n)}
    (hdep : ∀ W ∈ 𝔅, ∀ I ∈ ints W, ∀ x ∈ places I, bc ((γ x.1).get x.2) ⊆ g.meeting (dep W))
    {Y : Finset g.Idx} :
    ¬Disjoint Y ((familyFactors ints 𝔅).biUnion (g.familyFactorCubes γ bc dep)) ↔
      (∃ x : Σ c, Fin (γ c).length, ¬Disjoint Y (bc ((γ x.1).get x.2))) ∨
        ∃ W ∈ 𝔅, ¬Disjoint Y (g.meeting (dep W)) := by
  rw [familyFactorCubes, not_disjoint_biUnion_wordFactorCubes_iff]
  simp only [inl_mem_familyFactors, inr_mem_familyFactors]
  refine or_congr_left' fun hW ↦ ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  by_cases hfree : x ∈ (𝔅.biUnion ints).biUnion places
  · obtain ⟨I, hI, hxI⟩ := mem_biUnion.1 hfree
    obtain ⟨W, hW', hI⟩ := mem_biUnion.1 hI
    exact absurd ⟨W, hW', fun hd ↦ hx (hd.mono_right (hdep W hW' I hI x hxI))⟩ hW
  · exact ⟨x, hfree, hx⟩

/-- **Active sets of cubes for the factors of a family of groups** ([WL]
`sec:localisation-expansion`): for the groups of a term, made at the steps `j` on the grids `π j`,
with their dependence sets `X^+_W` of any radius `ρ`, and for sets `bc b` of cubes of the
transports which meet their bonds (in [WL] the cube in which the bond lies), a set of cubes meets
the cubes on which a factor of the word depends iff it meets the cubes of a fine bond of a loop or
touches a member. -/
theorem not_disjoint_biUnion_familyFactorCubes_insertionFamily_iff {ι : Type*}
    {π : ι → CubeGrid n} (𝔅 : Finset (Σ j, InsertionGroup (π j) γ)) (ρ : ℕ)
    {bc : Bond n → Finset g.Idx} (hbc : ∀ b, bc b ⊆ g.bondCubes b) {Y : Finset g.Idx} :
    ¬Disjoint Y ((familyFactors (fun W ↦ W.2.intervals) 𝔅).biUnion
        (g.familyFactorCubes γ bc fun W ↦ W.2.dependenceSet ρ)) ↔
      (∃ x : Σ c, Fin (γ c).length, ¬Disjoint Y (bc ((γ x.1).get x.2))) ∨
        ∃ W ∈ 𝔅, ¬Disjoint Y (g.meeting (W.2.dependenceSet ρ)) :=
  g.not_disjoint_biUnion_familyFactorCubes_iff fun W _ _ hI _ hx ↦
    (hbc _).trans (W.2.bondCubes_subset_meeting_dependenceSet g (W.2.places_subset_of_mem hI hx) ρ)

end CubeGrid

end CoreLean.WilsonLoop
