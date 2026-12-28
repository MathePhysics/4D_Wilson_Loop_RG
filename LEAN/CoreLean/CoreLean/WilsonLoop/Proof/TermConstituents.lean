module

public import CoreLean.ClusterGrid
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.ArcMerging
public import CoreLean.WilsonLoop.Proof.CubeSets
public import CoreLean.WilsonLoop.Proof.OccurrenceRegrouping

/-!
# The constituents of a term of the step and their ties — [WL] `def:groups-of-step`

Inserting the link, vacuum and old-occurrence expansions into `eq:pre-grouping`, [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) obtains a
sum over *terms* `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`.  The *constituents* of a term are its marked
polymers, the members of `𝔅`, and the groups of its old occurrences; every link and every vacuum
occurrence is *carried* by a marked polymer.  The groups of the step `k + 1` are the merge classes
of the constituents for the rule of `def:groups-of-step`: the ties (i)–(v), and the meeting of the
arc sets (`ArcMergeData.merging`).

This file defines the constituents and the ties.  A marked polymer is given with what it carries
and with the data of the polymer vertex of `sec:count`: its union `M` of cubes of `π_{k+1}`, the
components `𝔜_M` of its groups (unions of cubes of `π_k`), the members `𝔅(M)` which they touch,
and the links and vacuum occurrences which it carries (`MarkedConstituent`).  The old occurrences
enter by their occurrence vertices `(Γ, n)` (`OccurrenceConstituent`, the cluster with its
multiplicity, which goes whole to one group).

## Main definitions

* `CoreLean.WilsonLoop.MarkedConstituent g G Q`: a marked polymer of the grid `G` (`π_{k+1}`) with
  its components on the grid `g` (`π_k`), its touched members of type `Q`, and its carried links
  and vacuum occurrences; `MarkedConstituent.domain`: `M` with the supports of its links.
* `MarkedConstituent.TouchesSites`, `MarkedConstituent.DomainMeetsSites`,
  `MarkedConstituent.Carries`, `MarkedConstituent.LinkMeets`: the geometric relations of the ties
  (i)–(iv).
* `CoreLean.WilsonLoop.TermConstituent`: the constituents of a term of the step `k + 1`, the
  members and occurrence vertices (`OccurrenceConstituent`) and the marked polymers.
* `TermConstituent.Tie`, `TermConstituent.ties`: the ties (i)–(v) of `def:groups-of-step`, and the
  graph which they generate.
* `CoreLean.WilsonLoop.traversalFill`: the filling of the gaps within the traversals.
* `TermConstituent.mergeData`: the rule of `def:groups-of-step` on the constituents, for a choice
  of the pieces of the marked polymers and of the arcs added between tied pairs.

## Main statements

* `TermConstituent.ties_adj_of_touchesSites`, …, `TermConstituent.ties_adj_of_incompatible`: the
  ties (i)–(v).
* `DressedLoopForm.tiesOccurrences_mergeComap_inl_merging`: the rule ties an occurrence vertex to
  every member with which a group of its cluster is incompatible
  (`DressedLoopForm.TiesOccurrences`), so that the regrouping of the members and the occurrence
  vertices (`DressedLoopForm.tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily`) applies to it.

## Implementation notes

* **The choices are parameters.**  [WL] determines the piece of a marked polymer which lies on a
  loop and the arc added between two tied pieces; only the ties at equal lengths are broken by a
  rule and averaged with equal weights.  Here the pieces of the marked polymers and the added arcs
  are arguments of `TermConstituent.mergeData`, and every statement made on the rule holds for every
  choice.  The statements about [WL]'s groups which use more than the rule need the properties
  (a)–(c) listed at `ArcMergeData` of [WL]'s pieces and arcs, which are to be defined with the
  geometry of the arcs of a loop.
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
meets the dependence set of a member): some component of `M` meets the cubes which meet the
neighbourhood of radius `1` of the set (the reading of the expansion of the words,
`IsLocal.dependsOnTouching_movedPair_meeting`). -/
def TouchesSites (S : Finset (Site n)) : Prop :=
  ∃ Y ∈ M.components, ¬Disjoint Y (g.meeting (siteNbhd S 1))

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

/-! ### The pieces and the merging rule -/

/-- **The pieces of a constituent** ([WL] `def:groups-of-step`): the positions of the intervals of a
member; those of the groups of the cluster of an occurrence vertex; and, for a marked polymer, a
given set of positions (`markedPieces`; [WL] its arc `I_i(M)` if the arc sets of its groups lie on
one loop, their union otherwise). -/
def pieces (markedPieces : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) →
    Set (Σ c, Fin (γ c).length)) : TermConstituent γ hk hk' → Set (Σ c, Fin (γ c).length)
  | .inl (.inl W) => W.2.places
  | .inl (.inr v) => ⋃ q ∈ v.1, (q.2.places : Set (Σ c, Fin (γ c).length))
  | .inr M => markedPieces M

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

variable {γ hk hk'}

/-- **The merging rule of [WL] `def:groups-of-step`** on the constituents of a term of the step
`k + 1`, for the incompatibility `Inc` of the groups of the step `k`: the ties (i)–(v)
(`TermConstituent.ties`), the pieces (`TermConstituent.pieces`), the arcs `gap` added between tied
pairs, and the filling within the traversals of the step `k + 1` (`traversalFill`).  In [WL] the
pieces of the marked polymers and the added arcs are determined, up to the ties at equal lengths,
which are averaged with equal weights; here they are arguments, and the statements on the rule
hold for every choice.  Statements about [WL]'s groups which use more than the rule
(`prop:regrouping`, `lem:group-covering`) need the properties (a)–(c) at `ArcMergeData` of the
pieces and arcs. -/
def mergeData (Inc : TermGroup C γ hk → TermGroup C γ hk → Prop)
    (markedPieces : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) →
      Set (Σ c, Fin (γ c).length))
    (gap : TermConstituent γ hk hk' → TermConstituent γ hk hk' → Set (Σ c, Fin (γ c).length)) :
    ArcMergeData (TermConstituent γ hk hk') (Σ c, Fin (γ c).length) where
  tied := ties Inc
  pieces := pieces markedPieces
  gap := gap
  fill := traversalFill ((C.pi (k + 1) hk').side / C.M)

end TermConstituent

end Step

/-! ### The rule on the old-occurrence part -/

namespace DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}
  (F : DressedLoopForm t γ (d := d))

/-- **The rule of [WL] `def:groups-of-step` ties the occurrence vertices to the members**
(`DressedLoopForm.TiesOccurrences`): on the old-occurrence part of the constituents (the members and
the occurrence vertices), the rule for the incompatibility of the groups of the form, for every
choice of the pieces of the marked polymers and of the added arcs, ties an occurrence vertex to
every member with which a group of its cluster is incompatible (tie (v)). -/
theorem tiesOccurrences_mergeComap_inl_merging (hk' : k + 1 ≤ C.k)
    (markedPieces : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le) → Set (Σ c, Fin (γ c).length))
    (gap : TermConstituent γ t.label.ord_le hk' → TermConstituent γ t.label.ord_le hk' →
      Set (Σ c, Fin (γ c).length)) :
    F.TiesOccurrences
      (Finset.mergeComap Sum.inl
        (TermConstituent.mergeData F.Incompatible markedPieces gap).merging) := by
  rintro v W ⟨q, hq, hqW⟩
  simp only [Finset.mergeComap_apply, Set.image_singleton]
  exact ArcMergeData.merging_singleton_of_adj (TermConstituent.ties_adj_of_incompatible hk' hq hqW)

end DressedLoopForm

end CoreLean.WilsonLoop
