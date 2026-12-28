module

public import CoreLean.WilsonLoop.Core.LinkedClasses
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.FromMeets
public import CoreLean.WilsonLoop.Proof.TermRegrouping

/-!
# The validity of a term of the step — [WL] `prop:marked-polymers`, `lem:word-expansion`

A term `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))` of [WL] (`Continuum Limit Manuscripts/
WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) is a set of constituents
(`TermConstituent`) subject to conditions of three kinds:
* the conditions between two constituents (`TermConstituent.Admissible`);
* the conditions of its carriers and its links and vacuum occurrences
  (`TermConstituent.IsValidTerm`);
* the conditions on the marked polymers, their groups and their components, of
  `prop:marked-polymers` and `lem:word-expansion`, which this file states.

The last are of two kinds.  Those of a single marked polymer (`MarkedConstituent.IsMarked`): its
components form a family of connected, pairwise compatible unions of cubes of `π_k`, the sets
`D_G` of its groups lie in `M`, and `M` is a marked polymer for them (`𝔊(M) ≠ ∅`, linked through
the sets `D_G`).  And the relational ones (`TermConstituent.TouchingValid`): `𝔅(M)` is the set of
the members of the term which the components of `M` touch, every component is active, and two
marked polymers whose components touch a common member coincide (the sets `𝔊(M)` partition the
groups of `lem:word-expansion`, which are linked through common touched members).  The relational
conditions are local to the groups of the step `k + 1` through the tie (i), which keeps a touched
member in the group of every marked polymer which touches it
(`TermConstituent.inl_inl_mem_of_touchesSites`, `TermConstituent.inr_mem_of_touchesSites`), so
that the full validity `TermConstituent.IsTerm` is local
(`TermConstituent.isLocalValidity_isTerm`) and the regrouping of `TermRegrouping.lean` applies to
it.  The conditions of a single constituent include that the clusters of its old occurrences, links
and vacuum occurrences are clusters (of the reference gas of the step `k`, and of vacuum
polymers); these are parameters (`IsOld`, `IsVac`), fixed at the instantiation.

## Main definitions

* `MarkedConstituent.groups dep M`: the groups `𝔊(M)` of a marked polymer, the classes of its
  components linked through common touched members (`MarkedConstituent.mem_part_groups_iff`:
  the classes of the linked graph of the expansion of the words); `CubeGrid.markCover g G P`: the
  set `D_G` of a group, on the coarser grid.
* `MarkedConstituent.IsMarked dep M`: the conditions of a single marked polymer.
* `TermConstituent.IsValidConstituent`, `TermConstituent.TouchingValid`: the conditions of a single
  constituent, and the relational conditions of the touched members.
* `TermConstituent.IsTerm Inc IsOld IsVac s`: the validity of a term of [WL].

## Main statements

* `TermConstituent.isGroupLocal_touchingValid`: the relational conditions are local to the groups.
* `TermConstituent.isLocalValidity_isTerm`: the validity of a term is local to its groups.

## Implementation notes

* **The groups of a marked polymer are computed within it**: the classes of its components linked
  through the members `𝔅(M)` which they touch.  They are the classes of the linked graph of the
  expansion of the words in the union of the components (`MarkedConstituent.mem_part_groups_iff`,
  `MarkedConstituent.sup_eq_part_componentsIn`), and under the partition condition these are
  [WL]'s groups `G ∈ 𝔊(M)`, the classes of all the components of the term linked through common
  members (`PreGroupingTerm.IsValid.mem_part_groups_marked_iff`).
* **`D_G`** is the union of the components of `G` and of the cubes of `π_k` which share a point
  with them ([WL] `prop:marked-size`, "The support"), read on `π_{k+1}` through the cubes which
  contain one of its cubes (`CubeGrid.markCover`), as the Core's linked classes are
  (`FluctuationGeometry.markedCover`).

## References

* [WL] `sec:localisation-expansion` ("Arcs and groups"), `lem:word-expansion`,
  `prop:marked-polymers`, `prop:marked-size` (the sets `D_G`), `sec:groups-of-step`,
  `def:groups-of-step`, `prop:regrouping` and its proof.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-! ### The groups of a marked polymer -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g G : CubeGrid n)

/-- **The set `D_G` of a group on the coarser grid** ([WL] `prop:marked-polymers`,
`prop:marked-size`: "`D_G` consists of the cubes of the components of `G` and of the cubes which
share a point with them"): the cubes of `G` (`π_{k+1}`) which contain a cube of the enlargement of
the union of the components of the group `P`, unions of cubes of `g` (`π_k`). -/
def markCover (P : Finset (Finset g.Idx)) : Finset G.Idx :=
  cover g G (Cubes.enlarge (P.sup id))

variable {g G}

/-- A component of a group lies, read on the coarser grid, in the set `D_G` of the group. -/
theorem cover_subset_markCover {P : Finset (Finset g.Idx)} {Y : Finset g.Idx} (hY : Y ∈ P) :
    cover g G Y ⊆ markCover g G P :=
  cover_mono ((le_sup (f := id) hY).trans (Cubes.subset_enlarge _))

end CubeGrid

namespace MarkedConstituent

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Q : Type*} (dep : Q → Finset (Site n))
  (M : MarkedConstituent g G Q)

/-- **The linking of the components of a marked polymer** ([WL] `sec:localisation-expansion`: "two
active components are linked if they touch a common member of `𝔅`"): two components are adjacent
if they are distinct and touch a common member of `𝔅(M)`, for the dependence sets `dep`
(`componentLinks_adj`), the linking through the cubes which meet the neighbourhoods of radius `1`
of the dependence sets of the touched members. -/
def componentLinks : SimpleGraph (Finset g.Idx) :=
  SimpleGraph.fromMeets fun W : M.touched ↦ g.meeting (siteNbhd (dep W) 1)

theorem componentLinks_adj {Y Y' : Finset g.Idx} :
    (M.componentLinks dep).Adj Y Y' ↔
      Y ≠ Y' ∧ ∃ W ∈ M.touched, g.TouchesSites Y (dep W) ∧ g.TouchesSites Y' (dep W) := by
  simp only [componentLinks, SimpleGraph.fromMeets_adj, Subtype.exists, exists_prop,
    CubeGrid.TouchesSites, not_disjoint_iff]

/-- **The groups `𝔊(M)` of a marked polymer** ([WL] `sec:localisation-expansion`, "the groups `G`
of the term are the classes of the equivalence relation which this generates"): the classes of its
components for the linking through common touched members. -/
noncomputable def groups : Finpartition M.components :=
  (M.componentLinks dep).componentsIn M.components

variable {dep M} in
/-- **Two components of a marked polymer are in one group iff they are joined in the linked
graph**: if the components form a family of components (connected, pairwise without a common cube
or wall), a component `Y'` lies in the group of a component `Y` iff a cube `a` of `Y` and a cube
`b` of `Y'` are joined inside the union of the components in the graph of the walls together with
the cliques of the cubes which meet the neighbourhoods of the dependence sets of the touched
members.  These are the classes from which `ParamExp.factorGroups` makes the groups of factors of
the expansion of the words (`CubeGrid.mem_part_factorGroups_wordFactorCubes_iff`: two factors lie
in one group iff they touch the same class), so that the groups of a marked polymer are the groups
`G` of `lem:word-expansion` on its components. -/
theorem mem_part_groups_iff (hM : (wallGraph (ZMod g.num)).IsComponentFamily M.components)
    {Y Y' : Finset g.Idx} (hY : Y ∈ M.components) (hY' : Y' ∈ M.components) {a b : g.Idx}
    (ha : a ∈ Y) (hb : b ∈ Y') :
    Y' ∈ (M.groups dep).part Y ↔
      (wallGraph (ZMod g.num) ⊔ SimpleGraph.fromSets fun W : M.touched ↦
        g.meeting (siteNbhd (dep W) 1)).ReachableIn (M.components.sup id : Finset g.Idx) a b := by
  rw [groups, SimpleGraph.mem_part_componentsIn, ← hM.reachableIn_fromMeets_iff hY hY' ha hb]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hY, hY', h⟩⟩

variable {dep M} in
/-- **The union of a group of a marked polymer is a class of the linked graph** (the groups `G` of
`lem:word-expansion` as unions of cubes): for a family of components, the union of the components
of a group is the class, in the union of all the components, of any of its cubes for the graph of
the walls together with the cliques of the cubes which meet the neighbourhoods of the dependence
sets of the touched members (`mem_part_groups_iff`). -/
theorem sup_eq_part_componentsIn (hM : (wallGraph (ZMod g.num)).IsComponentFamily M.components)
    {P : Finset (Finset g.Idx)} (hP : P ∈ (M.groups dep).parts) {Y : Finset g.Idx} (hY : Y ∈ P)
    {a : g.Idx} (ha : a ∈ Y) :
    P.sup id = ((wallGraph (ZMod g.num) ⊔ SimpleGraph.fromSets fun W : M.touched ↦
      g.meeting (siteNbhd (dep W) 1)).componentsIn (M.components.sup id)).part a := by
  have hYc : Y ∈ M.components := (M.groups dep).le hP hY
  have hPY : (M.groups dep).part Y = P := (M.groups dep).part_eq_of_mem hP hY
  have haS : a ∈ M.components.sup id := le_sup (f := id) hYc ha
  ext x
  rw [SimpleGraph.mem_part_componentsIn, mem_sup]
  constructor
  · rintro ⟨Y', hY', hx⟩
    have hY'c : Y' ∈ M.components := (M.groups dep).le hP hY'
    exact ⟨haS, le_sup (f := id) hY'c hx,
      (mem_part_groups_iff hM hYc hY'c ha hx).1 (hPY ▸ hY')⟩
  · rintro ⟨-, hx, hax⟩
    obtain ⟨Y', hY'c, hx'⟩ := mem_sup.1 hx
    exact ⟨Y', hPY ▸ (mem_part_groups_iff hM hYc hY'c ha hx').2 hax, hx'⟩

/-- **The conditions of a single marked polymer** ([WL] `prop:marked-polymers`,
`lem:word-expansion`), for the dependence sets `dep` of the members:
* its components are connected unions of cubes of `π_k`, no two of which have a cube or a wall in
  common (the sets `𝔜` of `lem:word-expansion`, here those of the groups of `M`);
* the sets `D_G` of its groups `G ∈ 𝔊(M)` lie in `M`;
* `M` is a marked polymer for them: `𝔊(M) ≠ ∅`, and the components of `M` are connected by the
  links through the sets `D_G` (`Cubes.IsMarkedPolymer`, the Core's marked polymers of
  `lem:fluctuation-identity`).
The conditions which relate `M` to the members of the term are `TermConstituent.TouchingValid`. -/
structure IsMarked : Prop where
  /-- The components are connected and pairwise compatible. -/
  isComponentFamily : (wallGraph (ZMod g.num)).IsComponentFamily M.components
  /-- The sets `D_G` of the groups lie in `M`. -/
  markCover_subset : ∀ P ∈ (M.groups dep).parts, CubeGrid.markCover g G P ⊆ M.polymer
  /-- `M` is a marked polymer for the sets `D_G` of its groups. -/
  isMarkedPolymer :
    Cubes.IsMarkedPolymer (fun P : (M.groups dep).parts ↦ CubeGrid.markCover g G P.1) M.polymer

variable {dep M}

/-- **The conditions of a marked polymer do not involve what it carries**: they hold for a marked
polymer iff they hold for one with the same set, components and touched members. -/
theorem isMarked_congr {M' : MarkedConstituent g G Q} (hP : M.polymer = M'.polymer)
    (hC : M.components = M'.components) (hT : M.touched = M'.touched) :
    M.IsMarked dep ↔ M'.IsMarked dep := by
  obtain ⟨P, Y, W, L, O⟩ := M
  obtain ⟨P', Y', W', L', O'⟩ := M'
  obtain rfl : P = P' := hP
  obtain rfl : Y = Y' := hC
  obtain rfl : W = W' := hT
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- The enlargement of a component of a marked polymer lies in it, read on the coarser grid. -/
theorem IsMarked.cover_enlarge_subset (h : M.IsMarked dep) {Y : Finset g.Idx}
    (hY : Y ∈ M.components) : CubeGrid.cover g G (Cubes.enlarge Y) ⊆ M.polymer := by
  obtain ⟨P, hP, hYP⟩ := (M.groups dep).exists_mem hY
  exact (CubeGrid.cover_mono (Cubes.enlarge_mono (le_sup (f := id) hYP))).trans
    (h.markCover_subset P hP)

/-- The components of a marked polymer lie in it, read on the coarser grid. -/
theorem IsMarked.cover_subset (h : M.IsMarked dep) {Y : Finset g.Idx} (hY : Y ∈ M.components) :
    CubeGrid.cover g G Y ⊆ M.polymer :=
  (CubeGrid.cover_mono (Cubes.subset_enlarge Y)).trans (h.cover_enlarge_subset hY)

/-- A component of a marked polymer is nonempty. -/
theorem IsMarked.nonempty_of_mem_components (h : M.IsMarked dep) {Y : Finset g.Idx}
    (hY : Y ∈ M.components) : Y.Nonempty := by
  obtain ⟨y⟩ := (h.isComponentFamily.1 Y hY).nonempty
  exact ⟨y.1, y.2⟩

/-- **A marked polymer is nonempty** (`prop:marked-polymers`: `𝔊(M) ≠ ∅`, and `M` contains the
nonempty sets `D_G` of its groups). -/
theorem IsMarked.polymer_nonempty (h : M.IsMarked dep) : M.polymer.Nonempty := by
  obtain ⟨⟨P, hP⟩, hPM⟩ := h.isMarkedPolymer.2
  obtain ⟨Y, hY⟩ := (M.groups dep).nonempty_of_mem_parts hP
  have hYM : Y ∈ M.components := (M.groups dep).le hP hY
  obtain ⟨y, hy⟩ := h.nonempty_of_mem_components hYM
  exact ⟨_, hPM (CubeGrid.cover_subset_markCover hY (CubeGrid.mem_cover.2 ⟨y, hy, rfl⟩))⟩

/-- **The components of disjoint marked polymers are compatible** ([WL] the proof of
`prop:regrouping`: "its marked polymers are pairwise compatible, so that their components, which lie
in the sets `D_G` of their groups, form a set `𝔜` of `lem:word-expansion`"): a cube of `π_k` which
shares a wall with a component lies in its enlargement, hence in the marked polymer. -/
theorem IsMarked.separated {M' : MarkedConstituent g G Q} (h : M.IsMarked dep)
    (h' : M'.IsMarked dep) (hd : Disjoint M.polymer M'.polymer) {Y Y' : Finset g.Idx}
    (hY : Y ∈ M.components) (hY' : Y' ∈ M'.components) :
    (wallGraph (ZMod g.num)).Separated (Y : Set g.Idx) Y' := by
  intro a ha b hb
  have hb' : CubeGrid.parent g G b ∈ M'.polymer :=
    h'.cover_subset hY' (CubeGrid.mem_cover.2 ⟨b, hb, rfl⟩)
  refine ⟨?_, fun hab ↦ disjoint_left.1 hd (h.cover_enlarge_subset hY
    (CubeGrid.mem_cover.2 ⟨b, Cubes.mem_enlarge.2 ⟨a, ha, Cubes.touch_of_adj hab⟩, rfl⟩)) hb'⟩
  rintro rfl
  exact disjoint_left.1 hd (h.cover_subset hY (CubeGrid.mem_cover.2 ⟨a, ha, rfl⟩)) hb'

end MarkedConstituent

/-! ### The validity of a term -/

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace TermConstituent

variable (Inc : TermGroup C γ hk → TermGroup C γ hk → Prop)
  (IsOld : Multiset (TermGroup C γ hk) → Prop)
  (IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop)

/-- **The conditions of validity of a single constituent** ([WL] `sec:groups-of-step`), for the
clusters `IsOld` of the old occurrences (the clusters of the reference gas of the step `k`,
`eq:old-occurrences`) and the clusters `IsVac` of the links and the vacuum occurrences (the
clusters of vacuum polymers, `eq:link-expansion`, `eq:vacuum-occurrences`): a marked polymer
satisfies the conditions of `prop:marked-polymers` (`MarkedConstituent.IsMarked`, for the
dependence sets of the groups of the step `k`) and the clusters of its links and vacuum occurrences
are clusters `IsVac`; an occurrence vertex `(Γ, n)` has `n ≠ 0` (it records a cluster which
occurs, `Finsupp.IsGraph`) and a cluster `IsOld`; a member is not constrained on its own. -/
def IsValidConstituent : TermConstituent γ hk hk' → Prop
  | .inl (.inl _) => True
  | .inl (.inr v) => v.2 ≠ 0 ∧ IsOld v.1
  | .inr M => M.IsMarked (fun W : TermGroup C γ hk ↦ W.body) ∧ (∀ l ∈ M.links, IsVac l.2) ∧
      ∀ 𝒞 ∈ M.vacuum, IsVac 𝒞

/-- **The members touched by the marked polymers and the activity of their components** ([WL]
`lem:word-expansion`, `prop:marked-polymers`): the set `𝔅(M)` of a marked polymer is the set of the
members of the term which its components touch; every component is active (it contains the cube of
a fine bond of a loop, or touches a member of the term); and two marked polymers whose components
touch a common member coincide (the groups of `lem:word-expansion` are linked through common
touched members, and the sets `𝔊(M)` partition them). -/
structure TouchingValid (s : Finset (TermConstituent γ hk hk')) : Prop where
  /-- The components of a marked polymer touch its members `𝔅(M)`. -/
  touchesSites_of_mem_touched : ∀ M, .inr M ∈ s → ∀ W ∈ M.touched, M.TouchesSites W.body
  /-- The members `𝔅(M)` are members of the term. -/
  mem_of_mem_touched : ∀ M, .inr M ∈ s → ∀ W ∈ M.touched, .inl (.inl W) ∈ s
  /-- A member of the term which the components of a marked polymer touch is in `𝔅(M)`. -/
  mem_touched : ∀ M, .inr M ∈ s → ∀ W, .inl (.inl W) ∈ s → M.TouchesSites W.body → W ∈ M.touched
  /-- Every component is active. -/
  active : ∀ M, .inr M ∈ s → ∀ Y ∈ M.components,
    (∃ p : Σ c, Fin (γ c).length, (C.pi k hk).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ Y) ∨
      ∃ W, .inl (.inl W) ∈ s ∧ (C.pi k hk).TouchesSites Y W.body
  /-- Two marked polymers with a common touched member coincide. -/
  eq_of_mem_touched : ∀ M M', .inr M ∈ s → .inr M' ∈ s → ∀ W ∈ M.touched, W ∈ M'.touched → M = M'

/-- **The validity of a term of [WL]** (`sec:groups-of-step`, with `prop:marked-polymers` and
`lem:word-expansion`), for the incompatibility `Inc` of the groups of the step `k` and the clusters
`IsOld`, `IsVac` of the old occurrences and of the links and vacuum occurrences: the validity
between its constituents (`IsValidTerm`: carriers, nonempty marked polymers, `T ⊆ 𝔐`,
`s(𝒞) ≥ 2`), the conditions of every single constituent (`IsValidConstituent`: the marked
polymers, the multiplicities, the clusters), and the touched members (`TouchingValid`). -/
structure IsTerm (s : Finset (TermConstituent γ hk hk')) : Prop extends IsValidTerm Inc s where
  /-- Every constituent is valid on its own. -/
  isValidConstituent : ∀ a ∈ s, IsValidConstituent IsOld IsVac a
  /-- The touched members and the activity. -/
  touchingValid : TouchingValid s

variable {Inc IsOld IsVac} {s : Finset (TermConstituent γ hk hk')}
  {M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}

/-- A marked polymer of a valid term satisfies the conditions of `prop:marked-polymers`. -/
theorem IsTerm.isMarked (h : IsTerm Inc IsOld IsVac s) (hM : .inr M ∈ s) :
    M.IsMarked fun W : TermGroup C γ hk ↦ W.body :=
  (h.isValidConstituent _ hM).1

/-- The cluster of a link of a valid term is a cluster `IsVac`. -/
theorem IsTerm.isVac_of_mem_links (h : IsTerm Inc IsOld IsVac s) (hM : .inr M ∈ s)
    {l : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx)}
    (hl : l ∈ M.links) : IsVac l.2 :=
  (h.isValidConstituent _ hM).2.1 l hl

/-- A vacuum occurrence of a valid term is a cluster `IsVac`. -/
theorem IsTerm.isVac_of_mem_vacuum (h : IsTerm Inc IsOld IsVac s) (hM : .inr M ∈ s)
    {𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)} (h𝒞 : 𝒞 ∈ M.vacuum) : IsVac 𝒞 :=
  (h.isValidConstituent _ hM).2.2 𝒞 h𝒞

/-- An occurrence vertex `(Γ, n)` of a valid term has `n ≠ 0` and a cluster `IsOld`. -/
theorem IsTerm.isValidConstituent_inl_inr (h : IsTerm Inc IsOld IsVac s)
    {v : Multiset (TermGroup C γ hk) × ℕ} (hv : .inl (.inr v) ∈ s) : v.2 ≠ 0 ∧ IsOld v.1 :=
  h.isValidConstituent _ hv

omit [DecidableEq κ] in
/-- **Two marked polymers of a term with a common cube coincide**: distinct marked polymers of a
pairwise admissible set of constituents are compatible. -/
theorem eq_of_not_disjoint_polymer {R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    (hs : (s : Set (TermConstituent γ hk hk')).Pairwise (Admissible R))
    {M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
    (hM : .inr M ∈ s) (hM' : .inr M' ∈ s) (h : ¬Disjoint M.polymer M'.polymer) : M = M' := by
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := not_disjoint_iff.1 h
  exact (hs hM hM' fun e ↦ hne (Sum.inr_injective e)).1 ⟨c, hc, c, hc', .inl rfl⟩

/-- **Two marked polymers of a valid term with the same polymer coincide.** -/
theorem IsTerm.eq_of_polymer_eq {R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    (hs : (s : Set (TermConstituent γ hk hk')).Pairwise (Admissible R))
    (h : IsTerm Inc IsOld IsVac s)
    {M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
    (hM : .inr M ∈ s) (hM' : .inr M' ∈ s) (e : M.polymer = M'.polymer) : M = M' := by
  refine eq_of_not_disjoint_polymer hs hM hM' ?_
  rw [← e, disjoint_self]
  exact (h.polymer_nonempty M hM).ne_empty

/-- The touching conditions of a term hold in its subsets which contain, with a marked polymer, the
members which it touches. -/
theorem TouchingValid.of_subset {t : Finset (TermConstituent γ hk hk')} (h : TouchingValid s)
    (hts : t ⊆ s)
    (hmem : ∀ M, .inr M ∈ t → ∀ W, .inl (.inl W) ∈ s → M.TouchesSites W.body → .inl (.inl W) ∈ t) :
    TouchingValid t := by
  refine ⟨fun M hM ↦ h.touchesSites_of_mem_touched M (hts hM), fun M hM W hW ↦ ?_,
    fun M hM W hW ↦ h.mem_touched M (hts hM) W (hts hW), fun M hM Y hY ↦ ?_,
    fun M M' hM hM' ↦ h.eq_of_mem_touched M M' (hts hM) (hts hM')⟩
  · exact hmem M hM W (h.mem_of_mem_touched M (hts hM) W hW)
      (h.touchesSites_of_mem_touched M (hts hM) W hW)
  · refine (h.active M (hts hM) Y hY).imp_right fun ⟨W, hW, hYW⟩ ↦ ⟨W, ?_, hYW⟩
    exact hmem M hM W hW ⟨Y, hY, hYW⟩

/-! ### The locality of the touched members -/

variable [DecidableEq (TermConstituent γ hk hk')] {𝔉 : Finset (Finset (TermConstituent γ hk hk'))}
  {A : Finset (TermConstituent γ hk hk')} {W : TermGroup C γ hk}

/-- **A member touched by a marked polymer is in its group** (tie (i)): in a merge family of the
constituents, a member of the union touched by a marked polymer of a group belongs to that group. -/
theorem inl_inl_mem_of_touchesSites
    (h𝔉 : Finset.IsMergeFamily (mergeData (hk' := hk') Inc).merging 𝔉)
    (hA : A ∈ 𝔉) (hM : .inr M ∈ A) (hW : .inl (.inl W) ∈ 𝔉.sup id) (h : M.TouchesSites W.body) :
    .inl (.inl W) ∈ A :=
  mem_of_tie h𝔉 hA hM hW (.inr (.inl (.inl h)))

/-- **A marked polymer which touches a member is in its group** (tie (i)): in a merge family of the
constituents, a marked polymer of the union which touches a member of a group belongs to that
group. -/
theorem inr_mem_of_touchesSites
    (h𝔉 : Finset.IsMergeFamily (mergeData (hk' := hk') Inc).merging 𝔉)
    (hA : A ∈ 𝔉) (hW : .inl (.inl W) ∈ A) (hM : .inr M ∈ 𝔉.sup id) (h : M.TouchesSites W.body) :
    .inr M ∈ A :=
  mem_of_tie h𝔉 hA hW hM (.inr (.inr (.inl h)))

variable {R : TermGroup C γ hk → TermGroup C γ hk → Prop}

/-- **The touching conditions are local to the groups** ([WL] `prop:regrouping`: "for (i), a
component which touches a member `W` lies in a marked polymer, …"): by the tie (i), a member
touched by a marked polymer is in its group, and so is a marked polymer which touches a member of
the group. -/
theorem isGroupLocal_touchingValid : IsGroupLocal Inc R (TouchingValid (γ := γ) (hk' := hk')) := by
  intro 𝔉 h𝔉
  have h𝔉' := h𝔉.isMergeFamily
  have hsub {A : Finset _} (hA : A ∈ 𝔉) : A ⊆ 𝔉.sup id := le_sup (f := id) hA
  have hex {a : TermConstituent γ hk hk'} (ha : a ∈ 𝔉.sup id) : ∃ A ∈ 𝔉, a ∈ A := by
    simpa using mem_sup.1 ha
  refine ⟨fun h A hA ↦ h.of_subset (hsub hA) fun M hM W hW hMW ↦
    inl_inl_mem_of_touchesSites h𝔉' hA hM hW hMW, fun h ↦ ?_⟩
  refine ⟨fun M hM ↦ ?_, fun M hM W hW ↦ ?_, fun M hM W hW hMW ↦ ?_, fun M hM Y hY ↦ ?_,
    fun M M' hM hM' W hW hW' ↦ ?_⟩
  · obtain ⟨A, hA, hMA⟩ := hex hM
    exact (h A hA).touchesSites_of_mem_touched M hMA
  · obtain ⟨A, hA, hMA⟩ := hex hM
    exact hsub hA ((h A hA).mem_of_mem_touched M hMA W hW)
  · obtain ⟨A, hA, hMA⟩ := hex hM
    exact (h A hA).mem_touched M hMA W (inl_inl_mem_of_touchesSites h𝔉' hA hMA hW hMW) hMW
  · obtain ⟨A, hA, hMA⟩ := hex hM
    exact ((h A hA).active M hMA Y hY).imp_right fun ⟨W, hW, hYW⟩ ↦ ⟨W, hsub hA hW, hYW⟩
  · obtain ⟨A, hA, hMA⟩ := hex hM
    obtain ⟨B, hB, hM'B⟩ := hex hM'
    have hWA := (h A hA).mem_of_mem_touched M hMA W hW
    have hM'A := inr_mem_of_touchesSites h𝔉' hA hWA hM'
      ((h B hB).touchesSites_of_mem_touched M' hM'B W hW')
    exact (h A hA).eq_of_mem_touched M M' hMA hM'A W hW hW'

/-- **The validity of a term is local to its groups** ([WL] `prop:regrouping`): the validity
between its constituents (`isLocalValidity_isValidTerm`), the conditions of single constituents
(`isGroupLocal_forall_mem`) and the touched members (`isGroupLocal_touchingValid`), so that
`t ↦ 𝔉` is a bijection from the valid terms onto [WL]'s sets of pairwise compatible groups
(`groupFamilyEquiv`). -/
theorem isLocalValidity_isTerm : IsLocalValidity Inc R (IsTerm Inc IsOld IsVac) :=
  ((isLocalValidity_isValidTerm.and (isGroupLocal_forall_mem (IsValidConstituent IsOld IsVac))).and
    isGroupLocal_touchingValid).congr fun _ ↦
      ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun h ↦ ⟨⟨h.toIsValidTerm, h.2⟩, h.3⟩⟩

end TermConstituent

end Step

end CoreLean.WilsonLoop
