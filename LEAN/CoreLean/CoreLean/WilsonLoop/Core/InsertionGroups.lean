module

public import CoreLean.ClusterDobrushin
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# The groups of insertions of a dressed loop: intervals, domains, dependence sets, families

The *groups* of [WL] Section `sec:dressed-loops`(a), the carriers of the insertions of a dressed
loop, as combinatorial objects on the loops read on the fine lattice (`InsertionGroup`; [WL] calls
them "groups").  A group `W` made at a step `j` consists of a nonempty finite set of unions of
cubes of the grid `π_j`, its *localisation domains*, and of a nonempty set `𝓘(W)` of pairwise
disjoint arcs of the loops, its *intervals*; a group whose intervals lie on one loop has one
interval.  Its *domain* `X_W` is the union of its localisation domains and of the cubes of `π_j`
which meet a fine bond of its intervals, its *dependence set* `X^+_W` the closed
`ℓ^∞`-neighbourhood of `X_W` of radius `8M` (the paragraph before `def:dressed-loop`), and its
*size* `σ(W) = #_j(X_W) + n_j(W)/M ≥ 1`.  A *family* is a finite set of pairwise compatible groups
whose intervals are pairwise disjoint.

The loops are given as cyclic lists `γ c` of fine bonds (in [WL] the loops `C_i` of the ensemble
read on the fine lattice, `CoreLean.WilsonLoop.refinePath r C.bonds`), and an arc of a loop as a
run of consecutive positions of its list (`CoreLean.WilsonLoop.CyclicArc`).

## Main definitions

* `CoreLean.WilsonLoop.CyclicArc P`: the `len ≤ P` consecutive positions from `start` of a cyclic
  sequence of `P` positions; `CyclicArc.positions`, `CyclicArc.toList` (the positions in order),
  and `CyclicArc.elems γ a`, the elements of a cyclic list along the arc.
* `CoreLean.WilsonLoop.InsertionGroup g γ`: a group on the grid `g` (`π_j`) and the loops `γ`.
* `InsertionGroup.loops` (`𝕃(W)`), `InsertionGroup.IsCross` (a *cross group*, `|𝕃(W)| ≥ 2`),
  `InsertionGroup.places` (the positions of the intervals on the loops).
* `InsertionGroup.domain` (`X_W`), `InsertionGroup.dependenceSet` (`X^+_W`, for a radius `ρ`;
  [WL] takes `ρ = 8M`), `InsertionGroup.traversals` and `InsertionGroup.size` (`n_j(W)` and
  `σ(W)`, for the block size `M`).
* `CoreLean.WilsonLoop.IsInsertionFamily`: a family of groups, for an incompatibility relation
  and the places of the groups.

## Main statements

* `CyclicArc.card_positions`, `CyclicArc.mem_elems`: an arc has `len` positions, and its elements
  are those of the list at its positions; `CyclicArc.elems_eq_map_get`: in order.
* `InsertionGroup.card_places`: the intervals of a group have `Σ_I |I|` positions.
* `InsertionGroup.exists_intervals_eq_singleton`: a group which is not a cross group has one
  interval, its arc.
* `InsertionGroup.mem_domain`, `InsertionGroup.bondCubes_subset_domain_of_mem_elems`: `X_W`
  consists of the localisation domains and the cubes which meet the fine bonds of the intervals.
* `InsertionGroup.dependenceSet_subset_unionSites_enlarge`: for a radius at most the side of the
  cubes (`8M` and the grids `π_j`, `j ≥ 1`), `X^+_W` lies in the union `X_W^∼` of the cubes which
  touch `X_W`; `InsertionGroup.cubeOf_mem_enlarge_of_mem_dependenceSet`: a cube which meets
  `X^+_W` touches `X_W`.
* `InsertionGroup.one_le_size`: `σ(W) ≥ 1`.
* `CoreLean.WilsonLoop.isInsertionFamily_iff_compat`: if groups whose intervals share a position
  are incompatible, a family is a set of pairwise compatible groups in the sense of the hard-core
  gases, `CoreLean.Cluster.Compat` (`CoreLean.WilsonLoop.HardCoreGas`).

## Implementation notes

* **The step of a group is outside the structure.**  A group made at the step `j` is an
  `InsertionGroup (π j) γ`; the groups of a term, made at several steps, are the pairs
  `⟨j, W⟩ : Σ j, InsertionGroup (π j) γ`, whose places are those of `W`.  The family is therefore
  defined for any type of groups with a map to their places (`IsInsertionFamily`).
* **Intervals are runs of positions** of the cyclic lists of the fine bonds of the loops, of
  positive length; pairwise disjoint means disjoint sets of positions.  On a loop which does not
  repeat a bond (`CoreLean.WilsonLoop.Loop.nodup_refinePath_bonds`) this is disjointness as sets of
  bonds.  [WL]'s arcs are runs of traversals of a step; a run of fine bonds is more general.
* **The compatibility of the groups is a relation given with the family**, as an incompatibility
  relation, the form of the hard-core gases (`CoreLean.WilsonLoop.HardCoreGas.Incompatible`, the
  reference gas of [WL] `sec:dressed-loops`(d)).  [WL] fixes it with the groups of a term ("the
  groups of a term carry a symmetric relation, their compatibility"), and requires that groups
  whose intervals share a bond be incompatible (`isInsertionFamily_iff_compat`); that requirement
  belongs to the class of dressed loops.
* **The traversals of the step `j`** met by the intervals are counted for loops read on the fine
  lattice from loops of the lattice of the step `j`, from a vertex of that lattice: the cubes of
  `π_j` have the side `M L^j`, a traversal has `L^j = side / M` fine bonds, and the position `p` of
  a loop lies in its traversal `p / L^j` (`InsertionGroup.traversals`).  The alignment of the
  reading is not part of the structure.
* The localisation domains are unions of cubes of `π_j`, not required to be connected, as in
  [WL] `sec:dressed-loops`(a); the connectedness of `X_W` is a property of the class of dressed
  loops (`def:dressed-loop`(vii)).

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section
  `sec:dressed-loops`(a), (d), the paragraph before `def:dressed-loop`, and `def:dressed-loop`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-! ### Arcs of a cyclic sequence -/

/-- **An arc of a cyclic sequence of `P` positions**: the `len ≤ P` consecutive positions
`start, start + 1, …, start + len - 1` modulo `P` (in [WL] `sec:dressed-loops`, a set of
consecutive bonds of a loop).  An arc of length `len < P` is determined by its positions; an arc
of the full length `P` carries its start as extra data (the position from which the insertion on
a whole loop is read). -/
@[ext]
structure CyclicArc (P : ℕ) where
  /-- The first position. -/
  start : Fin P
  /-- The number of positions. -/
  len : ℕ
  len_le : len ≤ P
  deriving DecidableEq

namespace CyclicArc

variable {P : ℕ} (a : CyclicArc P)

/-- The position `start + i` modulo `P`, the `i`-th position of the arc for `i < len`. -/
def pos (i : ℕ) : Fin P := ⟨(a.start + i) % P, Nat.mod_lt _ a.start.pos⟩

@[simp]
theorem pos_zero : a.pos 0 = a.start :=
  Fin.ext (by simp [pos, Nat.mod_eq_of_lt a.start.isLt])

/-- The positions of the arc. -/
def positions : Finset (Fin P) := (range a.len).image a.pos

variable {a}

theorem mem_positions {p : Fin P} : p ∈ a.positions ↔ ∃ i < a.len, a.pos i = p := by
  simp [positions]

theorem pos_mem_positions {i : ℕ} (hi : i < a.len) : a.pos i ∈ a.positions :=
  mem_positions.2 ⟨i, hi, rfl⟩

/-- The positions `start + i`, `i < len`, are distinct, as `len ≤ P`. -/
theorem injOn_pos : Set.InjOn a.pos (range a.len) := fun i hi j hj hij ↦ by
  have hi' : i < P := (mem_range.1 hi).trans_le a.len_le
  have hj' : j < P := (mem_range.1 hj).trans_le a.len_le
  have h : (a.start + i : ℕ) % P = (a.start + j) % P := Fin.ext_iff.1 hij
  have := Nat.ModEq.add_left_cancel' (a.start : ℕ) h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this

/-- An arc has `len` positions. -/
@[simp]
theorem card_positions : a.positions.card = a.len := by
  rw [positions, card_image_of_injOn injOn_pos, card_range]

@[simp]
theorem positions_nonempty : a.positions.Nonempty ↔ 0 < a.len := by
  simp [positions, Nat.pos_iff_ne_zero]

/-- **The elements of a cyclic list along an arc of its positions** (in [WL], the fine bonds of
an interval of a loop), in the order of the list from `start`. -/
def elems {β : Type*} (γ : List β) (a : CyclicArc γ.length) : List β :=
  (γ.rotate a.start).take a.len

@[simp]
theorem length_elems {β : Type*} (γ : List β) (a : CyclicArc γ.length) :
    (elems γ a).length = a.len := by
  simp [elems, a.len_le]

/-- The elements along an arc are the elements of the list at its positions. -/
theorem mem_elems {β : Type*} {γ : List β} {a : CyclicArc γ.length} {b : β} :
    b ∈ elems γ a ↔ ∃ p ∈ a.positions, γ.get p = b := by
  simp only [elems, List.mem_take_iff_getElem, List.length_rotate, List.getElem_rotate,
    mem_positions, min_eq_left a.len_le]
  refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨a.pos i, ⟨i, hi, rfl⟩, ?_⟩, fun ⟨p, ⟨i, hi, hp⟩, h⟩ ↦ ⟨i, hi, ?_⟩⟩
  · rw [← h]
    simp [pos, add_comm]
  · rw [← h, ← hp]
    simp [pos, add_comm]

variable (a) in
/-- **The positions of an arc, in order**: `start, start + 1, …, start + len - 1` modulo `P`. -/
def toList : List (Fin P) := (List.range a.len).map a.pos

@[simp]
theorem length_toList : a.toList.length = a.len := by
  simp [toList]

@[simp]
theorem getElem_toList {i : ℕ} (hi : i < a.toList.length) : a.toList[i] = a.pos i := by
  simp [toList]

@[simp]
theorem mem_toList {p : Fin P} : p ∈ a.toList ↔ p ∈ a.positions := by
  simp [toList, mem_positions]

theorem nodup_toList : a.toList.Nodup :=
  List.nodup_range.map_on fun _ hi _ hj h ↦ injOn_pos (by simpa using hi) (by simpa using hj) h

/-- **The elements of a cyclic list along an arc** are its elements at the positions of the arc,
in order. -/
theorem elems_eq_map_get {β : Type*} (γ : List β) (a : CyclicArc γ.length) :
    elems γ a = a.toList.map γ.get :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp [elems, List.getElem_rotate, pos, add_comm]

/-- **The places of an arc on one of several cyclic sequences**: the positions of the arc `a` on
the sequence `c`, as places `(c, p)`. -/
def places {κ : Type*} {P : κ → ℕ} (I : Σ c, CyclicArc (P c)) : Finset (Σ c, Fin (P c)) :=
  I.2.positions.map (Function.Embedding.sigmaMk I.1)

@[simp]
theorem mem_places_mk {κ : Type*} {P : κ → ℕ} {c : κ} {a : CyclicArc (P c)} {p : Fin (P c)} :
    ⟨c, p⟩ ∈ places ⟨c, a⟩ ↔ p ∈ a.positions := by
  simp [places]

/-- The places of an arc lie on its sequence. -/
theorem fst_eq_of_mem_places {κ : Type*} {P : κ → ℕ} {I : Σ c, CyclicArc (P c)}
    {q : Σ c, Fin (P c)} (hq : q ∈ places I) : q.1 = I.1 := by
  obtain ⟨p, -, rfl⟩ := mem_map.1 hq
  rfl

@[simp]
theorem card_places {κ : Type*} {P : κ → ℕ} (I : Σ c, CyclicArc (P c)) :
    (places I).card = I.2.len := by
  simp [places]

end CyclicArc

/-! ### Groups -/

variable {n : ℕ} (g : CubeGrid n) {κ : Type*} (γ : κ → List (Bond n))

/-- **A group of insertions** ([WL] `sec:dressed-loops`(a), a "group") on the grid `g` (the grid
`π_j` of the step `j` at which the group is made) and the loops `γ c`, cyclic lists of fine bonds:
a nonempty finite set of unions of cubes of `g`, its *localisation domains*, and a nonempty finite
set of pairwise disjoint nonempty arcs `(c, a)` of the loops, its *intervals*; if its intervals
lie on one loop, it has one interval, its *arc*. -/
@[ext]
structure InsertionGroup where
  /-- The localisation domains, unions of cubes of the grid. -/
  domains : Finset (Finset g.Idx)
  domains_nonempty : domains.Nonempty
  /-- The intervals: arcs `a` of loops `c`. -/
  intervals : Finset (Σ c, CyclicArc (γ c).length)
  intervals_nonempty : intervals.Nonempty
  len_pos : ∀ I ∈ intervals, 0 < I.2.len
  pairwiseDisjoint_places : (intervals : Set (Σ c, CyclicArc (γ c).length)).PairwiseDisjoint
    CyclicArc.places
  subsingleton_of_forall_fst_eq : (∀ I ∈ intervals, ∀ J ∈ intervals, I.1 = J.1) →
    (intervals : Set (Σ c, CyclicArc (γ c).length)).Subsingleton

namespace InsertionGroup

variable {g γ} [DecidableEq κ]

/-! #### The loops and the places of a group -/

section Loops

variable (W : InsertionGroup g γ)

/-- **The loops of a group** `𝕃(W)`: the loops which carry an interval of `W`. -/
def loops : Finset κ := W.intervals.image Sigma.fst

theorem mem_loops {c : κ} : c ∈ W.loops ↔ ∃ a, ⟨c, a⟩ ∈ W.intervals := by
  simp only [loops, mem_image]
  exact ⟨fun ⟨⟨c', a⟩, h, hc⟩ ↦ hc ▸ ⟨a, h⟩, fun ⟨a, h⟩ ↦ ⟨⟨c, a⟩, h, rfl⟩⟩

theorem loops_nonempty : W.loops.Nonempty := W.intervals_nonempty.image _

/-- **A cross group** ([WL] `sec:dressed-loops`(a)): a group with intervals on at least two
loops, `|𝕃(W)| ≥ 2`. -/
def IsCross : Prop := 2 ≤ W.loops.card

instance : Decidable W.IsCross := inferInstanceAs (Decidable (2 ≤ _))

theorem not_isCross_iff : ¬W.IsCross ↔ W.loops.card = 1 := by
  have := W.loops_nonempty.card_pos
  rw [IsCross]
  omega

/-- **A group which is not a cross group has one interval**, its arc. -/
theorem exists_intervals_eq_singleton (hW : ¬W.IsCross) : ∃ I, W.intervals = {I} := by
  obtain ⟨c, hc⟩ := card_eq_one.1 (W.not_isCross_iff.1 hW)
  have hfst (I) (hI : I ∈ W.intervals) : I.1 = c := by
    have : I.1 ∈ W.loops := mem_image_of_mem _ hI
    rwa [hc, mem_singleton] at this
  obtain ⟨I, hI⟩ := W.intervals_nonempty
  have hsub := W.subsingleton_of_forall_fst_eq fun J hJ J' hJ' ↦
    (hfst J hJ).trans (hfst J' hJ').symm
  exact ⟨I, eq_singleton_iff_unique_mem.2 ⟨hI, fun J hJ ↦ hsub hJ hI⟩⟩

theorem card_intervals_eq_one (hW : ¬W.IsCross) : W.intervals.card = 1 := by
  obtain ⟨I, hI⟩ := W.exists_intervals_eq_singleton hW
  rw [hI, card_singleton]

/-- **The places of a group**: the positions `(c, p)` of its intervals on the loops. -/
def places : Finset (Σ c, Fin (γ c).length) := W.intervals.biUnion CyclicArc.places

theorem mem_places {q : Σ c, Fin (γ c).length} :
    q ∈ W.places ↔ ∃ I ∈ W.intervals, q ∈ CyclicArc.places I :=
  mem_biUnion

theorem places_subset_of_mem {I : Σ c, CyclicArc (γ c).length} (hI : I ∈ W.intervals) :
    CyclicArc.places I ⊆ W.places :=
  subset_biUnion_of_mem _ hI

/-- The intervals of a group have `Σ_I |I|` positions. -/
theorem card_places : W.places.card = ∑ I ∈ W.intervals, I.2.len := by
  rw [places, card_biUnion W.pairwiseDisjoint_places]
  simp

theorem places_nonempty : W.places.Nonempty := by
  obtain ⟨I, hI⟩ := W.intervals_nonempty
  exact ((CyclicArc.positions_nonempty.2 (W.len_pos I hI)).map).mono
    (W.places_subset_of_mem hI)

end Loops

/-! #### The domain -/

section Domain

variable (W : InsertionGroup g γ)

/-- The cubes of the grid which meet a fine bond of the intervals of the group. -/
def arcCubes : Finset g.Idx := W.places.biUnion fun p ↦ g.bondCubes ((γ p.1).get p.2)

/-- **The domain** `X_W` ([WL] `sec:dressed-loops`(a)): the union of the localisation domains of
`W` and of the cubes of the grid which meet a fine bond of its intervals. -/
def domain : Finset g.Idx := W.domains.biUnion id ∪ W.arcCubes

/-- A cube lies in the domain iff it lies in a localisation domain or meets a fine bond of an
interval. -/
theorem mem_domain {x : g.Idx} :
    x ∈ W.domain ↔
      (∃ Y ∈ W.domains, x ∈ Y) ∨ ∃ q ∈ W.places, x ∈ g.bondCubes ((γ q.1).get q.2) := by
  simp [domain, arcCubes]

/-- The domain contains the localisation domains. -/
theorem subset_domain {Y : Finset g.Idx} (hY : Y ∈ W.domains) : Y ⊆ W.domain :=
  fun _ hx ↦ W.mem_domain.2 (.inl ⟨Y, hY, hx⟩)

/-- The domain contains the cubes which meet the bonds of the intervals. -/
theorem bondCubes_subset_domain {q : Σ c, Fin (γ c).length} (hq : q ∈ W.places) :
    g.bondCubes ((γ q.1).get q.2) ⊆ W.domain :=
  fun _ hx ↦ W.mem_domain.2 (.inr ⟨q, hq, hx⟩)

/-- **The domain contains the cubes which meet a fine bond of an interval** ([WL]
`sec:dressed-loops`(a)), the bonds of the interval `(c, a)` being `CyclicArc.elems (γ c) a`. -/
theorem bondCubes_subset_domain_of_mem_elems {c : κ} {a : CyclicArc (γ c).length}
    (hI : ⟨c, a⟩ ∈ W.intervals) {b : Bond n} (hb : b ∈ CyclicArc.elems (γ c) a) :
    g.bondCubes b ⊆ W.domain := by
  obtain ⟨p, hp, rfl⟩ := CyclicArc.mem_elems.1 hb
  exact W.bondCubes_subset_domain (q := ⟨c, p⟩)
    (W.places_subset_of_mem hI (CyclicArc.mem_places_mk.2 hp))

theorem domain_nonempty : W.domain.Nonempty := by
  obtain ⟨p, hp⟩ := W.places_nonempty
  exact (g.bondCubes_nonempty _).mono (W.bondCubes_subset_domain hp)

end Domain

/-! #### The dependence set -/

section DependenceSet

variable [NeZero n] (W : InsertionGroup g γ)

/-- **The dependence set** `X^+_W` (the paragraph before [WL] `def:dressed-loop`, with `ρ = 8M`):
the closed `ℓ^∞`-neighbourhood of radius `ρ` of the domain `X_W`, a set of fine sites. -/
def dependenceSet (ρ : ℕ) : Finset (Site n) := siteNbhd (g.unionSites W.domain) ρ

theorem unionSites_domain_subset_dependenceSet (ρ : ℕ) :
    g.unionSites W.domain ⊆ W.dependenceSet ρ :=
  subset_siteNbhd _ ρ

theorem dependenceSet_mono {ρ ρ' : ℕ} (h : ρ ≤ ρ') : W.dependenceSet ρ ⊆ W.dependenceSet ρ' :=
  siteNbhd_mono subset_rfl h

/-- **The ends of a fine bond of an interval lie in the dependence set**: they lie in the cubes
of the domain which meet the bond. -/
theorem ends_subset_dependenceSet {q : Σ c, Fin (γ c).length} (hq : q ∈ W.places) (ρ : ℕ) :
    {((γ q.1).get q.2).site, ((γ q.1).get q.2).plus} ⊆ W.dependenceSet ρ := by
  refine insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩ <;>
    refine W.unionSites_domain_subset_dependenceSet ρ (CubeGrid.mem_unionSites.2 <|
      W.bondCubes_subset_domain hq ?_)
  exacts [CubeGrid.cubeOf_site_mem_bondCubes _, CubeGrid.cubeOf_plus_mem_bondCubes _]

/-- **The cubes of any grid which meet a fine bond of an interval touch the group** ([WL]
`sec:localisation-expansion`, "Arcs and groups": a component which contains a bond of an
interval of `W` touches `W`): on a grid `g'` (in [WL] the grid `π_k` of the parameters), the
cubes which meet a fine bond of an interval of `W` share a site with its dependence set `X^+_W`
(`CubeGrid.meeting`), for every radius. -/
theorem bondCubes_subset_meeting_dependenceSet (g' : CubeGrid n) {q : Σ c, Fin (γ c).length}
    (hq : q ∈ W.places) (ρ : ℕ) :
    g'.bondCubes ((γ q.1).get q.2) ⊆ g'.meeting (W.dependenceSet ρ) := by
  rw [CubeGrid.bondCubes_eq_meeting]
  exact CubeGrid.meeting_mono (W.ends_subset_dependenceSet hq ρ)

/-- **A cube which meets the dependence set touches the domain**, for a radius at most the side
of the cubes: in [WL] the radius `8M` is less than the side of the cubes of every grid `π_j`,
`j ≥ 1`. -/
theorem cubeOf_mem_enlarge_of_mem_dependenceSet {ρ : ℕ} (hρ : ρ ≤ g.side) {x : Site n}
    (hx : x ∈ W.dependenceSet ρ) : g.cubeOf x ∈ Cubes.enlarge W.domain :=
  CubeGrid.cubeOf_mem_enlargeIter_of_mem_siteNbhd (r := 1) (by rwa [mul_one]) hx

/-- **The dependence set lies in the cubes which touch the domain**, `X^+_W ⊆ X_W^∼`, for a
radius at most the side of the cubes. -/
theorem dependenceSet_subset_unionSites_enlarge {ρ : ℕ} (hρ : ρ ≤ g.side) :
    W.dependenceSet ρ ⊆ g.unionSites (Cubes.enlarge W.domain) :=
  g.siteNbhd_unionSites_subset_enlarge hρ

end DependenceSet

/-! #### The size -/

section Size

variable (W : InsertionGroup g γ)

/-- **The traversals of the step met by the intervals** ([WL] `sec:dressed-loops`(a)), for the
block size `M`: the cubes of `π_j` have the side `M L^j`, a traversal of the step `j` has
`L^j = side / M` fine bonds, and the place `(c, p)` lies in the traversal `(c, p / L^j)`.  This
counts the traversals if the loops `γ c` are read on the fine lattice from loops of the lattice of
the step `j`, from a vertex of that lattice.  Their number is `n_j(W)`. -/
def traversals (M : ℕ) : Finset (κ × ℕ) := W.places.image fun p ↦ (p.1, p.2 / (g.side / M))

/-- A group meets at most as many traversals as it has places. -/
theorem card_traversals_le_card_places (M : ℕ) : (W.traversals M).card ≤ W.places.card :=
  card_image_le

/-- **The size** `σ(W) = #_j(X_W) + n_j(W)/M` ([WL] `sec:dressed-loops`(a)), for the block size
`M`. -/
noncomputable def size (M : ℕ) : ℝ := W.domain.card + (W.traversals M).card / M

/-- **The size of a group is at least `1`** ([WL] `sec:dressed-loops`(a)): its domain is
nonempty. -/
theorem one_le_size (M : ℕ) : 1 ≤ W.size M := by
  have h : (1 : ℝ) ≤ W.domain.card := by exact_mod_cast W.domain_nonempty.card_pos
  have : (0 : ℝ) ≤ (W.traversals M).card / M := by positivity
  rw [size]
  linarith

end Size

end InsertionGroup

/-! ### Families -/

section Family

variable {Q X : Type*} (Incompatible : Q → Q → Prop) (places : Q → Finset X)

/-- **A family of groups** ([WL] `sec:dressed-loops`(a)): a finite set `𝔅` of pairwise compatible
groups whose intervals are pairwise disjoint, for an incompatibility relation `Incompatible` (the
form of the hard-core gases, `CoreLean.WilsonLoop.HardCoreGas.Incompatible`) and the places
`places W` of the intervals of the groups (`InsertionGroup.places`). -/
def IsInsertionFamily (𝔅 : Finset Q) : Prop :=
  (𝔅 : Set Q).Pairwise fun W W' ↦ ¬Incompatible W W' ∧ Disjoint (places W) (places W')

variable {Incompatible places} {𝔅 𝔅' : Finset Q}

@[simp]
theorem isInsertionFamily_empty : IsInsertionFamily Incompatible places ∅ := by
  simp [IsInsertionFamily]

@[simp]
theorem isInsertionFamily_singleton (W : Q) : IsInsertionFamily Incompatible places {W} := by
  simp [IsInsertionFamily]

theorem IsInsertionFamily.mono (h : IsInsertionFamily Incompatible places 𝔅) (h' : 𝔅' ⊆ 𝔅) :
    IsInsertionFamily Incompatible places 𝔅' :=
  Set.Pairwise.mono (coe_subset.2 h') h

/-- The groups of a family are pairwise compatible (`CoreLean.Cluster.Compat`). -/
theorem IsInsertionFamily.compat (h : IsInsertionFamily Incompatible places 𝔅) :
    Cluster.Compat Incompatible 𝔅 :=
  fun _ hW _ hW' hne ↦ (h hW hW' hne).1

/-- The places of the groups of a family are pairwise disjoint. -/
theorem IsInsertionFamily.pairwiseDisjoint (h : IsInsertionFamily Incompatible places 𝔅) :
    (𝔅 : Set Q).PairwiseDisjoint places :=
  h.imp fun _ _ ↦ And.right

/-- A family is a set of pairwise compatible groups (`CoreLean.Cluster.Compat`) whose places are
pairwise disjoint. -/
theorem isInsertionFamily_iff :
    IsInsertionFamily Incompatible places 𝔅 ↔
      Cluster.Compat Incompatible 𝔅 ∧ (𝔅 : Set Q).PairwiseDisjoint places :=
  ⟨fun h ↦ ⟨h.compat, h.pairwiseDisjoint⟩,
    fun ⟨hc, hd⟩ _ hW _ hW' hne ↦ ⟨hc _ hW _ hW' hne, hd hW hW' hne⟩⟩

/-- The groups of a family have `Σ_W |places W|` places together. -/
theorem IsInsertionFamily.card_biUnion [DecidableEq X]
    (h : IsInsertionFamily Incompatible places 𝔅) :
    (𝔅.biUnion places).card = ∑ W ∈ 𝔅, (places W).card :=
  Finset.card_biUnion h.pairwiseDisjoint

/-- **If groups whose intervals share a place are incompatible, a family is a set of pairwise
compatible groups** (`CoreLean.Cluster.Compat`, the families of the hard-core gas of the groups;
[WL] `sec:dressed-loops`(a): "Two groups whose intervals share a bond are incompatible"). -/
theorem isInsertionFamily_iff_compat
    (hinc : ∀ W W', ¬Disjoint (places W) (places W') → Incompatible W W') :
    IsInsertionFamily Incompatible places 𝔅 ↔ Cluster.Compat Incompatible 𝔅 :=
  ⟨IsInsertionFamily.compat, fun h _ hW _ hW' hne ↦
    ⟨h _ hW _ hW' hne, not_not.1 fun hd ↦ h _ hW _ hW' hne (hinc _ _ hd)⟩⟩

end Family

end CoreLean.WilsonLoop
