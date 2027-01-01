module

public import CoreLean.ClusterGrid
public import CoreLean.WilsonLoop.Core.CyclicArcHull
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.ArcMerging
public import CoreLean.WilsonLoop.Proof.CubeSets
public import CoreLean.WilsonLoop.Proof.OccurrenceRegrouping

/-!
# The constituents of a term of the step, their ties and pieces — [WL] `def:groups-of-step`

Inserting the link, vacuum and old-occurrence expansions into `eq:pre-grouping`, [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) obtains a
sum over *terms* `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`.  The *constituents* of a term are its marked
polymers, the members of `𝔅`, and the groups of its old occurrences; every link and every vacuum
occurrence is *carried* by a marked polymer.  The groups of the step `k + 1` are the merge classes
of the constituents for the rule of `def:groups-of-step`: the ties (i)–(v), and the meeting of the
arc sets (`ArcMergeData.merging`).

This file defines the constituents, the ties, the pieces and the arcs added between tied pairs.
A marked polymer is given with what it carries
and with the data of the polymer vertex of `sec:count`: its union `M` of cubes of `π_{k+1}`, the
components `𝔜_M` of its groups (unions of cubes of `π_k`), the members `𝔅(M)` which they touch,
and the links and vacuum occurrences which it carries (`MarkedConstituent`).  The old occurrences
enter by their occurrence vertices `(Γ, n)` (`OccurrenceConstituent`, the cluster with its
multiplicity, which goes whole to one group).  The pieces of a marked polymer are built from the
places occupied by its groups (the sets `S′ᵢ(Y)` of `sec:localisation-expansion`): their shortest
arc if they lie on one loop, themselves otherwise; the added arcs are the shorter gaps between the
arcs of tied constituents on one loop (`Core/CyclicArcHull.lean`).

## Main definitions

* `CoreLean.WilsonLoop.MarkedConstituent g G Q`: a marked polymer of the grid `G` (`π_{k+1}`) with
  its components on the grid `g` (`π_k`), its touched members of type `Q`, and its carried links
  and vacuum occurrences; `MarkedConstituent.domain`: `M` with the supports of its links.
* `CubeGrid.TouchesSites g Y S`: a union `Y` of cubes of `g` touches a set `S` of fine sites.
* `MarkedConstituent.TouchesSites`, `MarkedConstituent.DomainMeetsSites`,
  `MarkedConstituent.Carries`, `MarkedConstituent.LinkMeets`: the geometric relations of the ties
  (i)–(iv).
* `CoreLean.WilsonLoop.TermConstituent`: the constituents of a term of the step `k + 1`, the
  members and occurrence vertices (`OccurrenceConstituent`) and the marked polymers.
* `TermConstituent.Tie`, `TermConstituent.ties`: the ties (i)–(v) of `def:groups-of-step`, and the
  graph which they generate.
* `MarkedConstituent.occupied`, `MarkedConstituent.loopArc`, `MarkedConstituent.pieces`: the
  places occupied by the groups of a marked polymer, its arc `I_i(M)` if they lie on one loop, and
  its pieces.
* `TermConstituent.pieces`, `TermConstituent.directedGap`, `TermConstituent.gap`: the pieces of
  the constituents and the arcs added between the pieces of tied pairs.
* `CoreLean.WilsonLoop.traversalFill`: the filling of the gaps within the traversals.
* `TermConstituent.mergeData`: the rule of `def:groups-of-step` on the constituents.

## Main statements

* `TermConstituent.ties_adj_of_touchesSites`, …, `TermConstituent.ties_adj_of_incompatible`: the
  ties (i)–(v).
* `DressedLoopForm.tiesOccurrences_mergeComap_inl_merging`: the rule ties an occurrence vertex to
  every member with which a group of its cluster is incompatible
  (`DressedLoopForm.TiesOccurrences`), so that the regrouping of the members and the occurrence
  vertices (`DressedLoopForm.tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily`)
  applies to it.
* The properties (a)–(c) of the pieces and the added arcs listed at `ArcMergeData`:
  (a) `MarkedConstituent.occupied_subset_pieces`: the pieces of a marked polymer contain the places
  occupied by its groups; `MarkedConstituent.start_mem_of_loopArc_eq_some`,
  `MarkedConstituent.pos_pred_len_mem_of_loopArc_eq_some`: its arc begins and ends at occupied
  places ([WL] `lem:group-covering`(i));
  (b) `TermConstituent.exists_mem_arcGap_of_mem_gap`, `CyclicArc.arcGap_eq_empty_or`: an added
  arc is the gap between an arc of each of the two constituents, from the end of the one to the
  start of the other on their common loop;
  (c) `CyclicArc.card_arcGap_lt`: it is shorter than the distance along the loop between any two
  places of the two arcs.

## Implementation notes

* **The ties at equal lengths are broken deterministically.**  [WL] breaks them by the ends
  supplied by a cube boundary and averages the remaining choices with equal weights; here the arc
  of least start is taken (`CyclicArc.hull`, `CyclicArc.shorterGap`).  The choice depends only on
  the two arcs of a tied pair, resp. on the places occupied by a marked polymer, so the groups of a
  union of compatible groups are those groups ([WL] `prop:regrouping`); and the weight `1` on one
  choice has sum one, which is all the regrouping uses of the weights.  The comparison of two runs
  (Supplement `lem:matched-intervals`) needs the choices of [WL], with the cube-boundary preference:
  `MarkedConstituent.loopArcChoices` and `CyclicArc.arcGapChoices` (`Proof/TermGapChoices.lean`).
* **The fine bonds in a component.**  A fine bond of a loop is in a component `Y` if the cube of
  `π_k` containing the initial site of the positive bond carrying it lies in `Y`: the reading of the
  expansion of the words at the step, whose tensors act on these transports.  [WL]'s bonds "in `Y`"
  lie in `Y` as segments; the two readings differ on bonds which cross the boundary of `Y`.
  The segment reading, which Supplement `lem:matched-intervals` needs, is
  `MarkedConstituent.occupiedBonds` (`Proof/TermGapChoices.lean`).
* **The groups of an old occurrence are one constituent** (the occurrence vertex), so that the arcs
  which [WL] adds between two tied groups of one occurrence are part of the pieces of the vertex,
  and the arcs between a vertex and another constituent are those of its tied groups
  (`TermConstituent.directedGap`); the arc sets are [WL]'s.
* **The readings.**  A component *touches* a member if it meets the cubes which meet the
  neighbourhood of radius `1` of the dependence set (the reading of the expansion of the words,
  `IsLocal.dependsOnTouching_movedPair_meeting`, which enlarges [WL]'s by one).  Two domains are
  *incompatible* if they share a cube or a wall (`CoreLean.PolymerGrid.NotSim`); between a union of
  cubes of `π_{k+1}` and the dependence set of a group, a set of fine sites, this is read on the
  sites, the cubes of the unit lattice.
* **Ties form a graph** (`SimpleGraph.fromRel`): [WL]'s ties are symmetric, and the tie of a
  constituent with itself plays no part.  The clause (v) between two groups of one old occurrence
  ties constituents inside one occurrence vertex, which is one constituent here.

## References

* [WL] `sec:groups-of-step`, `eq:link-expansion`, `eq:vacuum-occurrences`, `eq:old-occurrences`,
  `def:groups-of-step`, `prop:regrouping`, `sec:count` (the vertices).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The touching of a union of cubes -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **A union of cubes touches a set of fine sites** ([WL] `sec:localisation-expansion`: the
interior of a component meets the dependence set of a member): it meets the cubes which meet the
neighbourhood of radius `1` of the set (the reading of the expansion of the words,
`IsLocal.dependsOnTouching_movedPair_meeting`, which enlarges [WL]'s by one). -/
def TouchesSites (Y : Finset g.Idx) (S : Finset (Site n)) : Prop :=
  ¬Disjoint Y (g.meeting (siteNbhd S 1))

instance (Y : Finset g.Idx) (S : Finset (Site n)) : Decidable (g.TouchesSites Y S) :=
  inferInstanceAs (Decidable ¬_)

end CubeGrid

/-! ### The marked polymers of a term -/

variable {n : ℕ} (g G : CubeGrid n) (Q : Type*)

/-- **A marked polymer of a term with what it carries** ([WL] `def:groups-of-step`; the polymer
vertex of `sec:count`): a union `M` of cubes of the grid `G` (`π_{k+1}`), the components `𝔜_M` of
its groups (unions of cubes of the grid `g`, `π_k`), the members `𝔅(M)` which they touch, the links
`(T, 𝒞)` which it carries (a set `T` of marked polymers, given by their unions of cubes, and a
cluster `𝒞` of vacuum polymers), and the vacuum occurrences `𝒞` which it carries.  The conditions
which a term imposes (the components lie in `M`, `𝔅(M)` are the members which they touch, the
clusters are incompatible with the polymers concerned) are conditions of validity of a term. -/
@[ext]
structure MarkedConstituent where
  /-- The union `M` of cubes of `π_{k+1}`. -/
  polymer : Finset G.Idx
  /-- The components `𝔜_M` of the groups of `𝔊(M)`, unions of cubes of `π_k`. -/
  components : Finset (Finset g.Idx)
  /-- The members `𝔅(M)` touched by the components.  The ties recompute the touching from the
  components (`MarkedConstituent.TouchesSites`); that these are the members which the components
  touch is a condition of validity of a term. -/
  touched : Finset Q
  /-- The links `(T, 𝒞)` carried by the marked polymer. -/
  links : Finset (Finset (Finset G.Idx) × Multiset (Finset G.Idx))
  /-- The vacuum occurrences carried by the marked polymer. -/
  vacuum : Finset (Multiset (Finset G.Idx))

namespace MarkedConstituent

variable {g G Q} [NeZero n] (M M' : MarkedConstituent g G Q)

/-- **The domain of a marked polymer** ([WL] `def:groups-of-step`): the set `M` together with the
domains of the links which it carries, the supports of their clusters. -/
def domain : Finset G.Idx :=
  M.polymer ∪ M.links.sup fun l ↦ l.2.sup

omit [NeZero n] in
theorem polymer_subset_domain : M.polymer ⊆ M.domain :=
  subset_union_left

omit [NeZero n] in
/-- The support of the cluster of a carried link lies in the domain. -/
theorem sup_subset_domain {l : Finset (Finset G.Idx) × Multiset (Finset G.Idx)}
    (hl : l ∈ M.links) : l.2.sup ⊆ M.domain :=
  (le_sup (f := fun l : Finset (Finset G.Idx) × Multiset (Finset G.Idx) ↦ l.2.sup) hl).trans
    subset_union_right

/-- **A component touches a set of fine sites** ([WL] `sec:localisation-expansion`: its interior
meets the dependence set of a member): some component of `M` touches it
(`CubeGrid.TouchesSites`). -/
def TouchesSites (S : Finset (Site n)) : Prop :=
  ∃ Y ∈ M.components, g.TouchesSites Y S

/-- A marked polymer touches a set iff one of its components does. -/
theorem touchesSites_iff {S : Finset (Site n)} :
    M.TouchesSites S ↔ ∃ Y ∈ M.components, g.TouchesSites Y S :=
  Iff.rfl

/-- **The domain of a marked polymer is incompatible with a set of fine sites** ([WL]
`def:groups-of-step`(iii)): they share a cube or a wall of the unit lattice. -/
def DomainMeetsSites (S : Finset (Site n)) : Prop :=
  PolymerGrid.NotSim (G.unionSites M.domain) S

/-- **`M` carries what ties `M'` to it** ([WL] `def:groups-of-step`(ii)): `M'` belongs to the set
`T` of a link which `M` carries, or is incompatible with a vacuum occurrence which `M` carries. -/
def Carries : Prop :=
  (∃ l ∈ M.links, M'.polymer ∈ l.1) ∨ ∃ 𝒞 ∈ M.vacuum, ∃ Z ∈ 𝒞, PolymerGrid.NotSim Z M'.polymer

/-- **A link of `M` meets `M'`** ([WL] `def:groups-of-step`(iv)): the domain of a link carried by
`M` is incompatible with `M'` or with the domain of a link which `M'` carries. -/
def LinkMeets : Prop :=
  ∃ l ∈ M.links, PolymerGrid.NotSim l.2.sup M'.polymer ∨
    ∃ l' ∈ M'.links, PolymerGrid.NotSim l.2.sup l'.2.sup

end MarkedConstituent

/-! ### The constituents of a term of the step -/

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] (γ : κ → List (Bond C.size)) {k : ℕ}
  (hk : k ≤ C.k) (hk' : k + 1 ≤ C.k)

/-- **The constituents of a term of the step `k + 1`** ([WL] `def:groups-of-step`): the members of
`𝔅` and the occurrence vertices (on the left, `OccurrenceConstituent`), and the marked polymers
with what they carry (on the right). -/
abbrev TermConstituent : Type _ :=
  OccurrenceConstituent C γ hk ⊕ MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)

namespace TermConstituent

variable {γ hk hk'} (Inc : TermGroup C γ hk → TermGroup C γ hk → Prop)

/-- **The ties of [WL] `def:groups-of-step`**, one direction, for the incompatibility `Inc` of the
groups of the step `k`:
(i) a member touched by a component of a marked polymer is tied to it;
(ii) a marked polymer of the set `T` of a link, or incompatible with a vacuum occurrence, is tied to
the marked polymer which carries it;
(iii) a marked polymer is tied to a member, or to (the occurrence vertex of) a group of an old
occurrence, whose dependence set is incompatible with its domain;
(iv) a marked polymer is tied to another whose polymer, or one of whose links, is incompatible with
one of its links;
(v) an occurrence vertex is tied to a member with which a group of its cluster is incompatible
(for `Inc`; a group counts as incompatible with itself in [WL], as it does for the incompatibility
of a dressed loop, `DressedLoopForm.incompatible_refl`). -/
def Tie : TermConstituent γ hk hk' → TermConstituent γ hk hk' → Prop
  | .inr M, .inl (.inl W) => M.TouchesSites W.body ∨ M.DomainMeetsSites W.body
  | .inr M, .inl (.inr v) => ∃ q ∈ v.1, M.DomainMeetsSites q.body
  | .inr M, .inr M' => M.Carries M' ∨ M.LinkMeets M'
  | .inl (.inr v), .inl (.inl W) => ∃ q ∈ v.1, Inc q W
  | _, _ => False

/-- **The graph of the ties** ([WL] `def:groups-of-step`): two distinct constituents are adjacent if
they are tied in either order. -/
def ties : SimpleGraph (TermConstituent γ hk hk') :=
  SimpleGraph.fromRel (Tie Inc)

theorem ties_adj {a b : TermConstituent γ hk hk'} :
    (ties Inc).Adj a b ↔ a ≠ b ∧ (Tie Inc a b ∨ Tie Inc b a) :=
  SimpleGraph.fromRel_adj ..

variable {Inc} {M M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
  {W : TermGroup C γ hk} {v : Multiset (TermGroup C γ hk) × ℕ}

/-- **Tie (i)**: a member touched by a component of a marked polymer is tied to it. -/
theorem ties_adj_of_touchesSites (h : M.TouchesSites W.body) :
    (ties Inc).Adj (.inr M) (.inl (.inl W)) :=
  (ties_adj Inc).2 ⟨Sum.inr_ne_inl, Or.inl (Or.inl h)⟩

/-- **Tie (ii)**: a marked polymer of the set `T` of a link carried by another, or incompatible with
a vacuum occurrence carried by it, is tied to the carrier. -/
theorem ties_adj_of_carries (hne : M ≠ M') (h : M.Carries M') :
    (ties Inc).Adj (.inr M) (.inr M') :=
  (ties_adj Inc).2 ⟨fun e ↦ hne (Sum.inr_injective e), Or.inl (Or.inl h)⟩

/-- **Tie (iii)** with a member: a marked polymer whose domain is incompatible with the dependence
set of a member is tied to it. -/
theorem ties_adj_of_domainMeetsSites_body (h : M.DomainMeetsSites W.body) :
    (ties Inc).Adj (.inr M) (.inl (.inl W)) :=
  (ties_adj Inc).2 ⟨Sum.inr_ne_inl, Or.inl (Or.inr h)⟩

/-- **Tie (iii)** with an old occurrence: a marked polymer whose domain is incompatible with the
dependence set of a group of the cluster of an occurrence vertex is tied to it. -/
theorem ties_adj_of_domainMeetsSites_occurrence {q : TermGroup C γ hk} (hq : q ∈ v.1)
    (h : M.DomainMeetsSites q.body) : (ties Inc).Adj (.inr M) (.inl (.inr v)) :=
  (ties_adj Inc).2 ⟨Sum.inr_ne_inl, Or.inl ⟨q, hq, h⟩⟩

/-- **Tie (iv)**: two marked polymers one of which has a link incompatible with the other or with
one of its links are tied. -/
theorem ties_adj_of_linkMeets (hne : M ≠ M') (h : M.LinkMeets M') :
    (ties Inc).Adj (.inr M) (.inr M') :=
  (ties_adj Inc).2 ⟨fun e ↦ hne (Sum.inr_injective e), Or.inl (Or.inr h)⟩

variable (hk') in
/-- **Tie (v)**: an occurrence vertex is tied to a member with which a group of its cluster is
incompatible. -/
theorem ties_adj_of_incompatible {q : TermGroup C γ hk} (hq : q ∈ v.1) (h : Inc q W) :
    (ties (hk' := hk') Inc).Adj (.inl (.inr v)) (.inl (.inl W)) :=
  (ties_adj Inc).2 ⟨fun e ↦ Sum.inr_ne_inl (Sum.inl_injective e), Or.inl ⟨q, hq, h⟩⟩

variable (hk') in
/-- **Members are not tied to each other**: two members of `𝔅` are merged only through their arc
sets or through other constituents. -/
theorem not_ties_adj_member {W W' : TermGroup C γ hk} :
    ¬(ties (hk' := hk') Inc).Adj (.inl (.inl W)) (.inl (.inl W')) := by
  simp [ties_adj, Tie]

end TermConstituent

/-! ### The pieces of the marked polymers -/

namespace MarkedConstituent

variable {γ hk hk'} (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- **The places occupied by the groups of a marked polymer** ([WL] `sec:localisation-expansion`,
the union over the components `Y` of `𝔜_M` and the loops `C_i` of the sets `S′ᵢ(Y)`: the fine bonds
of `C_i` in `Y` and the intervals of the members which `Y` touches): the places of the fine bonds
whose cube lies in a component, and those of the touched members `𝔅(M)`.  The cube of a fine bond
is the cube of `π_k` which contains the initial site of the positive bond carrying it, as in the
expansion of the words at the step
(`HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum`), whose tensors `Y_G` act on
the transports along these bonds. -/
def occupied : Set (Σ c, Fin (γ c).length) :=
  {p | ∃ Y ∈ M.components, (C.pi k hk).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ Y} ∪
    ⋃ W ∈ M.touched, (W.2.places : Set (Σ c, Fin (γ c).length))

/-- **The arc of a marked polymer on one loop** ([WL] `def:groups-of-step`, the arc `I_i(M)`): if
the places occupied by its groups lie on one loop, the shortest arc around them, the loop with the
longest run of unoccupied bonds removed (`CyclicArc.loopHull`); `none` otherwise. -/
def loopArc : Option (Σ c, CyclicArc (γ c).length) :=
  CyclicArc.loopHull M.occupied

/-- **The pieces of a marked polymer** ([WL] `def:groups-of-step`): its arc `I_i(M)` if the places
occupied by its groups lie on one loop, these places otherwise (`CyclicArc.hullPlaces`). -/
def pieces : Set (Σ c, Fin (γ c).length) :=
  CyclicArc.hullPlaces M.occupied

/-- **(a) The pieces of a marked polymer contain the places occupied by its groups**, the sets
`S′ᵢ(Y)` on which its tensor acts ([WL] `prop:regrouping`: "every interval of a constituent lies in
the arc set of its group"). -/
theorem occupied_subset_pieces : M.occupied ⊆ M.pieces :=
  CyclicArc.subset_hullPlaces _

/-- The intervals of a touched member lie in the pieces of the marked polymer. -/
theorem places_subset_pieces {W : TermGroup C γ hk} (hW : W ∈ M.touched) :
    (W.2.places : Set (Σ c, Fin (γ c).length)) ⊆ M.pieces :=
  (Set.subset_biUnion_of_mem (u := fun W : TermGroup C γ hk ↦
    (W.2.places : Set (Σ c, Fin (γ c).length))) hW).trans
      (Set.subset_union_right.trans M.occupied_subset_pieces)

variable {M}

theorem pieces_eq_of_loopArc_eq_some {I : Σ c, CyclicArc (γ c).length} (h : M.loopArc = some I) :
    M.pieces = CyclicArc.places I :=
  CyclicArc.hullPlaces_of_loopHull_eq_some h

/-- **The arc of a marked polymer begins at an occupied place** ([WL] `lem:group-covering`(i): "if
`M` lies on a loop, its piece `I_i(M)` begins and ends with such bonds"). -/
theorem start_mem_of_loopArc_eq_some {I : Σ c, CyclicArc (γ c).length}
    (h : M.loopArc = some I) : (⟨I.1, I.2.start⟩ : Σ c, Fin (γ c).length) ∈ M.occupied :=
  CyclicArc.start_mem_of_loopHull_eq_some h

/-- **The arc of a marked polymer ends at an occupied place** ([WL] `lem:group-covering`(i): "if
`M` lies on a loop, its piece `I_i(M)` begins and ends with such bonds"). -/
theorem pos_pred_len_mem_of_loopArc_eq_some {I : Σ c, CyclicArc (γ c).length}
    (h : M.loopArc = some I) :
    (⟨I.1, I.2.pos (I.2.len - 1)⟩ : Σ c, Fin (γ c).length) ∈ M.occupied :=
  CyclicArc.pos_pred_len_mem_of_loopHull_eq_some h

/-- **The arc of a marked polymer is a shortest arc around the occupied places** ([WL]
`def:groups-of-step`: the complement of a longest run of unoccupied bonds). -/
theorem len_le_of_loopArc_eq_some {I : Σ c, CyclicArc (γ c).length} (h : M.loopArc = some I)
    {a : CyclicArc (γ I.1).length}
    (ha : M.occupied ⊆ ↑(CyclicArc.places (P := fun c ↦ (γ c).length) ⟨I.1, a⟩)) :
    I.2.len ≤ a.len :=
  CyclicArc.len_le_of_loopHull_eq_some h ha

end MarkedConstituent

/-! ### The pieces of the constituents and the added arcs -/

namespace TermConstituent

variable {γ hk hk'} (Inc : TermGroup C γ hk → TermGroup C γ hk → Prop)

/-- **The pieces of a constituent** ([WL] `def:groups-of-step`): the intervals of a member; for an
occurrence vertex, the intervals of the groups of its cluster together with the arcs which [WL] adds
between two of them which are tied (incompatible for `Inc`, `CyclicArc.arcGap`), the groups of an
old occurrence being separate constituents in [WL]; and the pieces of a marked polymer
(`MarkedConstituent.pieces`). -/
def pieces : TermConstituent γ hk hk' → Set (Σ c, Fin (γ c).length)
  | .inl (.inl W) => W.2.places
  | .inl (.inr v) => (⋃ q ∈ v.1, (q.2.places : Set (Σ c, Fin (γ c).length))) ∪
      ⋃ q ∈ v.1, ⋃ q' ∈ v.1, ⋃ (_ : Inc q q'),
        (CyclicArc.arcGap q.2.loopArc q'.2.loopArc : Set (Σ c, Fin (γ c).length))
  | .inr M => M.pieces

/-- **The arcs added between the pieces of a pair, one direction** ([WL] `def:groups-of-step`):
the shorter arc between their pieces if both lie on one loop and their pieces are disjoint
(`CyclicArc.arcGap`).  It is used on tied pairs only (`ArcMergeData.preArcSet` tests the tie), so
for a marked polymer and a member or another marked polymer it does not test the tie; for an
occurrence vertex the tie is per group of its cluster, so the restriction to the tied groups is made
here: one arc for each group which is tied. -/
def directedGap : TermConstituent γ hk hk' → TermConstituent γ hk hk' → Set (Σ c, Fin (γ c).length)
  | .inr M, .inl (.inl W) => CyclicArc.arcGap M.loopArc W.2.loopArc
  | .inr M, .inl (.inr v) => ⋃ q ∈ v.1, ⋃ (_ : M.DomainMeetsSites q.body),
      (CyclicArc.arcGap M.loopArc q.2.loopArc : Set (Σ c, Fin (γ c).length))
  | .inr M, .inr M' => CyclicArc.arcGap M.loopArc M'.loopArc
  | .inl (.inr v), .inl (.inl W) => ⋃ q ∈ v.1, ⋃ (_ : Inc q W),
      (CyclicArc.arcGap q.2.loopArc W.2.loopArc : Set (Σ c, Fin (γ c).length))
  | _, _ => ∅

/-- **The arcs added between the pieces of a tied pair** ([WL] `def:groups-of-step`): those of
`directedGap` in either order. -/
def gap (a b : TermConstituent γ hk hk') : Set (Σ c, Fin (γ c).length) :=
  directedGap Inc a b ∪ directedGap Inc b a

theorem gap_comm (a b : TermConstituent γ hk hk') : gap Inc a b = gap Inc b a :=
  Set.union_comm _ _

/-- **The arcs of a constituent on one loop** (`none` for a group or a marked polymer whose pieces
are not one arc of one loop): the arc of a member, those of the groups of the cluster of an
occurrence vertex, and the arc of a marked polymer. -/
def loopArcs : TermConstituent γ hk hk' → Set (Option (Σ c, CyclicArc (γ c).length))
  | .inl (.inl W) => {W.2.loopArc}
  | .inl (.inr v) => (fun q : TermGroup C γ hk ↦ q.2.loopArc) '' {q | q ∈ v.1}
  | .inr M => {M.loopArc}

/-- An arc added in one direction is the arc between an arc of each constituent. -/
theorem exists_mem_arcGap_of_mem_directedGap {a b : TermConstituent γ hk hk'}
    {p : Σ c, Fin (γ c).length} (hp : p ∈ directedGap Inc a b) :
    ∃ I ∈ loopArcs a, ∃ J ∈ loopArcs b, p ∈ CyclicArc.arcGap I J := by
  rcases a with ((W | v) | M) <;> rcases b with ((W' | v') | M') <;>
    simp only [directedGap, Set.mem_iUnion, Set.mem_empty_iff_false, Finset.mem_coe] at hp
  · obtain ⟨q, hq, -, h⟩ := hp
    exact ⟨_, ⟨q, hq, rfl⟩, _, Set.mem_singleton _, h⟩
  · exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, hp⟩
  · obtain ⟨q, hq, -, h⟩ := hp
    exact ⟨_, Set.mem_singleton _, _, ⟨q, hq, rfl⟩, h⟩
  · exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, hp⟩

end TermConstituent

variable {γ} in
/-- **The filling of the gaps within the traversals** ([WL] `def:groups-of-step`: "we also fill the
gaps between occupied positions of a class in the same traversal"), for the traversals of `s` fine
bonds: the traversal of a position `p` of the loop `c` is `(c, p / s)`, as in `placeTraversals`.
These blocks are [WL]'s traversals when the fine loops are loops of a lattice of spacing a multiple
of `s` refined to the fine lattice and read from a site of that lattice
(`IsStepLoops.eq_refinePath`), so that a traversal does not wrap around the end of the list. -/
def traversalFill (s : ℕ) : ClosureOperator (Set (Σ c, Fin (γ c).length)) :=
  Set.blockFill (fun p : Σ c, Fin (γ c).length ↦ (p.1, (p.2 : ℕ) / s)) fun p ↦ (p.2 : ℕ)

namespace TermConstituent

variable {γ hk hk'} (Inc : TermGroup C γ hk → TermGroup C γ hk → Prop)

/-- **The merging rule of [WL] `def:groups-of-step`** on the constituents of a term of the step
`k + 1`, for the incompatibility `Inc` of the groups of the step `k`: the ties (i)–(v)
(`TermConstituent.ties`), the pieces (`TermConstituent.pieces`), the arcs added between tied pairs
(`TermConstituent.gap`), and the filling within the traversals of the step `k + 1`
(`traversalFill`).  The ties at equal lengths, which [WL] averages, are broken by the least start
(`CyclicArc.hull`, `CyclicArc.shorterGap`). -/
def mergeData : ArcMergeData (TermConstituent γ hk hk') (Σ c, Fin (γ c).length) where
  tied := ties Inc
  pieces := pieces Inc
  gap := gap Inc
  fill := traversalFill ((C.pi (k + 1) hk').side / C.M)

@[simp]
theorem mergeData_tied : (mergeData (hk' := hk') Inc).tied = ties Inc :=
  rfl

@[simp]
theorem mergeData_pieces : (mergeData (hk' := hk') Inc).pieces = pieces Inc :=
  rfl

@[simp]
theorem mergeData_gap : (mergeData (hk' := hk') Inc).gap = gap Inc :=
  rfl

@[simp]
theorem mergeData_fill :
    (mergeData (hk' := hk') Inc).fill = traversalFill ((C.pi (k + 1) hk').side / C.M) :=
  rfl

/-- **The added arcs are gaps between arcs of the two constituents** (property (b) at
`ArcMergeData`): an arc added between `a` and `b` is the arc `CyclicArc.arcGap I J` of an arc `I`
of `a` and an arc `J` of `b`, which is, if nonempty, the gap from the end of the one to the start
of the other on their common loop (`CyclicArc.arcGap_eq_empty_or`, `CyclicArc.start_gapAfter`,
`CyclicArc.pos_len_gapAfter`). -/
theorem exists_mem_arcGap_of_mem_gap {a b : TermConstituent γ hk hk'}
    {p : Σ c, Fin (γ c).length} (hp : p ∈ (mergeData Inc).gap a b) :
    ∃ I ∈ loopArcs a, ∃ J ∈ loopArcs b, p ∈ CyclicArc.arcGap I J := by
  rcases hp with hp | hp
  · exact exists_mem_arcGap_of_mem_directedGap Inc hp
  · obtain ⟨J, hJ, I, hI, h⟩ := exists_mem_arcGap_of_mem_directedGap Inc hp
    exact ⟨I, hI, J, hJ, CyclicArc.arcGap_comm I J ▸ h⟩

end TermConstituent

end Step

/-! ### The rule on the old-occurrence part -/

namespace DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}
  (F : DressedLoopForm t γ (d := d))

/-- **The rule of [WL] `def:groups-of-step` ties the occurrence vertices to the members**
(`DressedLoopForm.TiesOccurrences`): on the old-occurrence part of the constituents (the members and
the occurrence vertices), the rule for the incompatibility of the groups of the form ties an
occurrence vertex to every member with which a group of its cluster is incompatible (tie (v)). -/
theorem tiesOccurrences_mergeComap_inl_merging (hk' : k + 1 ≤ C.k) :
    F.TiesOccurrences
      (Finset.mergeComap Sum.inl
        (TermConstituent.mergeData (hk' := hk') F.Incompatible).merging) := by
  rintro v W ⟨q, hq, hqW⟩
  simp only [Finset.mergeComap_apply, Set.image_singleton]
  exact ArcMergeData.merging_singleton_of_adj (TermConstituent.ties_adj_of_incompatible hk' hq hqW)

end DressedLoopForm

end CoreLean.WilsonLoop
