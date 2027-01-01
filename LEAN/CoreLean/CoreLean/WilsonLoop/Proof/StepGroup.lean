module

public import CoreLean.WilsonLoop.Core.GridCounts
public import CoreLean.WilsonLoop.Core.VacuumClusters
public import CoreLean.WilsonLoop.Proof.GroupCovering
public import CoreLean.WilsonLoop.Proof.GroupExtent
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices
public import CoreLean.WilsonLoop.Proof.PieceStarts
public import CoreLean.WilsonLoop.Proof.TermValidity

/-!
# Groups of the step — [WL] `def:groups-of-step`, `lem:group-covering`

## Main definitions

* `MarkedConstituent.body`, `TermConstituent.bodyCubes`, `TermConstituent.window` and
  `TermConstituent.cubeSet` give the data of the count in `sec:count`.
* `StepGroup` records one class of the existing merger of `prop:regrouping`. Its geometry
  is an insertion group on the next grid.

## Main statements

`StepGroup.connected_bodySites` and `StepGroup.isTouchConn_bodyCubes` give the connected
bodies of `lem:group-covering`(i), and `StepGroup.bodyCubes_meet` the contact of tied bodies
of (ii). The arcs of (ii)–(iv) are in `CoreLean.WilsonLoop.Proof.StepGroupCovering`.

## Implementation notes

We use the conventions of `TermConstituent` (deterministic tie breaking and a vertex per
old cluster). For an occurrence vertex take unions over the distinct groups. For a marked
polymer count all neighbours touching a coarse cube, as in `lem:cube-set-sizes`(ii).
The bodies of touched members already occur in the class by tie (i).

## References

[WL] `sec:groups-of-step`, `def:groups-of-step`, `prop:regrouping`, `eq:bodies`,
`lem:group-covering`.
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace MarkedConstituent

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- The polymer and all the clusters it carries ([WL] `eq:bodies`). -/
def support : Finset (C.pi (k + 1) hk').Idx :=
  M.domain ∪ M.vacuum.sup Multiset.sup

section Support

omit [DecidableEq κ]

/-- The domain contributes to the support ([WL] `eq:bodies`). -/
theorem domain_subset_support : M.domain ⊆ M.support := subset_union_left

/-- The support contains the marked polymer ([WL] `eq:bodies`). -/
theorem polymer_subset_support : M.polymer ⊆ M.support :=
  M.polymer_subset_domain.trans M.domain_subset_support

/-- A carried vacuum cluster contributes its whole support ([WL] `eq:bodies`). -/
theorem sup_subset_support_of_mem_vacuum {o} (ho : o ∈ M.vacuum) : o.sup ⊆ M.support :=
  (le_sup (f := Multiset.sup) ho).trans subset_union_right

open CubeGrid Cubes in
/-- Domain contact suffices for a common coarse cube ([WL] `lem:group-covering`(ii)). -/
theorem not_disjoint_enlarge_support_meeting {X} (h : M.DomainMeetsSites X) :
    ¬Disjoint (enlarge M.support) ((C.pi (k + 1) hk').meeting X) := by
  let g := C.pi (k + 1) hk'
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hy' := cubeOf_mem_enlargeIter_of_mem_siteNbhd (g := g) (r := 1)
    (by rw [mul_one]; exact g.side_pos : 1 ≤ g.side * 1)
    (mem_siteNbhd.2 ⟨x, hx, Near.symm (touch_of_eq_or_adj hxy)⟩)
  rw [enlargeIter_one] at hy'
  exact not_disjoint_iff.2 ⟨_, enlarge_mono M.domain_subset_support hy',
    mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, hy, rfl⟩⟩

end Support

/-- The body of a marked polymer in fine sites ([WL] `eq:bodies`). -/
def body : Finset (Site C.size) :=
  (C.pi (k + 1) hk').unionSites M.support ∪ M.touched.biUnion TermGroup.body

/-- The diameter d(M) in [WL] `sec:count`, in fine units. For the closed cubes of
the polymer the extra unit counts cell width at wall contact. Member bodies instead
use site distances. The half-period caps every site distance on the torus. -/
def reach : ℕ := min (C.size / 2) (Blocks.dinfDiam M.body + 1)

/-- The reach bounds the diameter of the body, on the torus as well ([WL] `sec:count`). -/
theorem dinfDiam_body_le_reach : Blocks.dinfDiam M.body ≤ M.reach :=
  le_min (Blocks.dinfDiam_le_iff.2 fun _ _ _ _ ↦ Blocks.dinf_le_half _ _) (Nat.le_succ _)

section Body

open CubeGrid

variable {M}

/-- Each touched member contributes its whole body ([WL] `eq:bodies`). -/
theorem body_subset_of_mem_touched {W} (hw : W ∈ M.touched) : W.body ⊆ M.body :=
  fun _ hx ↦ mem_union_right _ (mem_biUnion.2 ⟨W, hw, hx⟩)

/-- The sites of the domain lie in the body ([WL] `lem:group-covering`(i)). -/
theorem unionSites_domain_subset_body :
    (C.pi (k + 1) hk').unionSites M.domain ⊆ M.body :=
  (unionSites_mono M.domain_subset_support).trans subset_union_left

/-- The component enlargement in the marking contains both ends of each bond
assigned to the component ([WL] `lem:group-covering`(i)). -/
theorem IsMarked.bondCubes_subset_polymer (h : M.IsMarked TermGroup.body)
    {Y} (hY : Y ∈ M.components) {b : Bond C.size}
    (hb : (C.pi k hk).cubeOf b.posCoord.2 ∈ Y) :
    (C.pi (k + 1) hk').bondCubes b ⊆ M.polymer := by
  let g := C.pi k hk
  intro Δ hΔ
  rw [bondCubes_eq_meeting] at hΔ
  obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hΔ
  have hx' : g.cubeOf x ∈ g.bondCubes b := by
    rw [bondCubes_eq_meeting]
    exact mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩
  apply h.cover_enlarge_subset hY
  refine mem_cover.2 ⟨_, Cubes.mem_enlarge.2 ⟨_, hb, ?_⟩,
    parent_cubeOf (C.pi_side_dvd_pi_of_le k.le_succ hk') x⟩
  exact Cubes.touch_of_eq_or_adj (or_iff_not_imp_left.2
    (isClique_bondCubes b (g.cubeOf_posCoord_mem_bondCubes b) hx'))

/-- Every occupied bond has both ends in the body ([WL] `lem:group-covering`(i)). -/
theorem IsMarked.ends_subset_body (h : M.IsMarked TermGroup.body)
    {p} (hp : p ∈ M.occupied) :
    {((γ p.1).get p.2).site, ((γ p.1).get p.2).plus} ⊆ M.body := by
  rcases hp with ⟨Y, hY, hb⟩ | hp
  · intro x hx
    refine mem_union_left _ (mem_unionSites.2 (M.polymer_subset_support
      (h.bondCubes_subset_polymer hY hb ?_)))
    rw [bondCubes_eq_meeting]
    exact mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩
  obtain ⟨W, hw, hp⟩ := Set.mem_iUnion₂.1 hp
  exact (W.2.ends_subset_dependenceSet hp _).trans (body_subset_of_mem_touched hw)

end Body

variable [Finite κ] (Λ : ℝ)

open scoped Classical in
/-- The window on one loop, or the occupied places across loops ([WL] `sec:count`). -/
def window : Finset (Σ c, Fin (γ c).length) :=
  match M.loopArc with
  | none => (Set.toFinite M.occupied).toFinset
  | some I => CyclicArc.places ⟨I.1, I.2.extend ⌊2 * Λ * M.reach⌋₊⟩

/-- Across loops the window is the occupied set ([WL] `sec:count`). -/
theorem window_of_loopArc_eq_none (h : M.loopArc = none) :
    (M.window Λ : Set _) = M.occupied := by simp [window, h]

/-- On one loop the window extends the piece at both ends ([WL] `sec:count`). -/
theorem window_of_loopArc_eq_some {I} (h : M.loopArc = some I) :
    M.window Λ = CyclicArc.places ⟨I.1, I.2.extend ⌊2 * Λ * M.reach⌋₊⟩ := by simp [window, h]

/-- Windows contain the pieces ([WL] `lem:group-covering`(iii)). -/
theorem pieces_subset_window : M.pieces ⊆ M.window Λ := by
  cases h : M.loopArc with
  | none =>
    rw [M.window_of_loopArc_eq_none Λ h, pieces, CyclicArc.hullPlaces_of_loopHull_eq_none h]
  | some I =>
    rw [M.window_of_loopArc_eq_some Λ h, M.pieces_eq_of_loopArc_eq_some h]
    exact coe_subset.2 (map_subset_map.2 (CyclicArc.positions_subset_extend _ _))

end MarkedConstituent

namespace TermConstituent

/-- Validity in isolation of a group of [WL] `prop:regrouping`. -/
theorem IsGroupFamily.singleton_iff
    {Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {V : Finset (TermConstituent γ hk hk') → Prop} {s : Finset (TermConstituent γ hk hk')} :
    IsGroupFamily Inc R V {s} ↔ s.IsMergeConnected (mergeData Inc).merging ∧
      (s : Set (TermConstituent γ hk hk')).Pairwise (Admissible R) ∧ V s := by
  constructor
  · intro h
    exact ⟨h.isMergeConnected _ (mem_singleton_self _),
      h.pairwise_admissible _ (mem_singleton_self _), h.valid _ (mem_singleton_self _)⟩
  · rintro ⟨hc, hp, hv⟩
    exact ⟨by simpa using hc, by simpa using hp, by simpa using hv, by simp⟩

open scoped Classical in
/-- Coarse cubes meeting the body ([WL] `eq:bodies`, `lem:group-covering`(i)).
An occurrence vertex represents all the groups of its cluster. -/
def bodyCubes : TermConstituent γ hk hk' → Finset (C.pi (k + 1) hk').Idx
  | .inl (.inl W) => (C.pi (k + 1) hk').meeting W.body
  | .inl (.inr v) => v.1.toFinset.biUnion fun W ↦ (C.pi (k + 1) hk').meeting W.body
  | .inr M => Cubes.enlarge M.support ∪
      M.touched.biUnion fun W ↦ (C.pi (k + 1) hk').meeting W.body

open scoped Classical in
/-- Fine-site union of the pieces of [WL] `eq:bodies`, grouping the members of
one occurrence at its vertex. -/
def bodySites : TermConstituent γ hk hk' → Finset (Site C.size)
  | .inl (.inl W) => W.body
  | .inl (.inr v) => v.1.toFinset.biUnion TermGroup.body
  | .inr M => M.body

open CubeGrid Cubes in
/-- Coarse body cubes include all meeting cubes, and any extras touch one of them
([WL] `lem:group-covering`(i)). -/
theorem bodyCubes_bounds (u : TermConstituent γ hk hk') :
    (C.pi (k + 1) hk').meeting (bodySites u) ⊆ bodyCubes u ∧
      bodyCubes u ⊆ enlarge ((C.pi (k + 1) hk').meeting (bodySites u)) := by
  classical
  let g := C.pi (k + 1) hk'
  have h (s : Finset (TermGroup C γ hk)) :
      g.meeting (s.biUnion TermGroup.body) = s.biUnion fun W ↦ g.meeting W.body := by
    ext
    simp only [mem_meeting_iff_exists_cubeOf_eq, mem_biUnion]
    grind
  rcases u with ((W | v) | M)
  · exact ⟨Subset.rfl, subset_enlarge _⟩
  · rw [bodySites, h]
    exact ⟨Subset.rfl, subset_enlarge _⟩
  have he : g.meeting M.body =
      M.support ∪ g.meeting (M.touched.biUnion TermGroup.body) := by
    conv_rhs => lhs; rw [← meeting_unionSites (g := g) M.support]
    ext
    simp only [MarkedConstituent.body, mem_union, mem_meeting_iff_exists_cubeOf_eq]
    grind
  rw [bodySites, he, h]
  exact ⟨union_subset_union (subset_enlarge _) Subset.rfl,
    union_subset (enlarge_mono subset_union_left) (subset_union_right.trans (subset_enlarge _))⟩

variable [Finite κ] (Λ : ℝ)

open scoped Classical in
/-- Windows or pieces, before adding any gaps ([WL] `lem:group-covering`(iii)). -/
def window : TermConstituent γ hk hk' → Finset (Σ c, Fin (γ c).length)
  | .inl (.inl W) => W.window Λ
  | .inl (.inr v) => v.1.toFinset.biUnion fun W ↦ W.window Λ
  | .inr M => M.window Λ

/-- The cube set `K(c)` of [WL] `sec:count`. -/
def cubeSet : TermConstituent γ hk hk' → Finset (C.pi (k + 1) hk').Idx
  | .inl (.inl W) => W.cubeSet (C.pi (k + 1) hk') Λ
  | .inl (.inr v) => TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ
  | .inr M => bodyCubes (.inr M) ∪ placeCubes (C.pi (k + 1) hk') γ (M.window Λ)

/-- The traversals counted by `n(c)` in [WL] `lem:group-covering`(iv). -/
def windowTraversals (c : TermConstituent γ hk hk') : Finset (κ × ℕ) :=
  placeTraversals γ (C.L ^ (k + 1)) (window Λ c)

/-- Every cube meeting the body or the window belongs to `K(c)` ([WL] `sec:count`). -/
theorem cubeSet_eq (c : TermConstituent γ hk hk') :
    cubeSet Λ c = bodyCubes c ∪ placeCubes (C.pi (k + 1) hk') γ (window Λ c) := by
  rcases c with ((W | v) | M)
  · rfl
  · simp only [cubeSet, TermGroup.clusterCubeSet, TermGroup.cubeSet, bodyCubes, window,
      placeCubes, biUnion_union, biUnion_biUnion]
  · rfl

/-- The cube set covers the body ([WL] `lem:group-covering`(iii)). -/
theorem bodyCubes_subset_cubeSet (u : TermConstituent γ hk hk') :
    bodyCubes u ⊆ cubeSet Λ u := by
  rw [cubeSet_eq]
  exact subset_union_left

end TermConstituent

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (hk')
  (P : Finset (Finset (C.pi (k + 1) hk').Idx))

open TermConstituent

/-- A group of the step with its constituents ([WL] `def:groups-of-step`). The singleton
family condition is that of `PreGroupingTerm.groupsEquiv`. Membership in the old form is
separate because pairwise admissibility alone cannot test a singleton member. -/
@[ext]
structure StepGroup where
  /-- The members, occurrence vertices and marked polymers of the class. -/
  constituents : Finset (TermConstituent γ t.label.ord_le hk')
  /-- The class is a valid group in isolation. -/
  isGroup : IsGroupFamily F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
    (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) {constituents}
  /-- The members belong to the old form. -/
  mem_groups : ∀ W, .inl (.inl W) ∈ constituents → W ∈ F.groups

namespace StepGroup

variable {F hk' P} (A : StepGroup hk' F P)

/-- A class of the family in `PreGroupingTerm.groupsEquiv` gives a step group, when
the old members are groups of the form ([WL] `prop:regrouping`). -/
def ofFamily {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk'))}
    (h𝔉 : IsGroupFamily F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
      (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) 𝔉)
    {s} (hs : s ∈ 𝔉) (h : ∀ W, .inl (.inl W) ∈ s → W ∈ F.groups) : StepGroup hk' F P where
  constituents := s
  isGroup := IsGroupFamily.singleton_iff.2 ⟨h𝔉.isMergeConnected s hs,
    h𝔉.pairwise_admissible s hs, h𝔉.valid s hs⟩
  mem_groups := h

/-- An old member on its own gives a step group ([WL] `def:groups-of-step`). -/
theorem nonempty_of_mem_groups {W} (hW : W ∈ F.groups) : Nonempty (StepGroup hk' F P) := by
  refine ⟨⟨{.inl (.inl W)}, ?_, ?_⟩⟩
  · refine IsGroupFamily.singleton_iff.2 ⟨isMergeConnected_singleton _, by simp, ?_⟩
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · constructor <;> simp
      all_goals simp
    · simp [IsValidConstituent]
    · constructor <;> simp
  · simpa using hW

/-- The group is a single merge class ([WL] `def:groups-of-step`). -/
theorem isMergeConnected :
    A.constituents.IsMergeConnected (mergeData F.Incompatible).merging :=
  A.isGroup.isMergeConnected _ (mem_singleton_self _)

/-- A group can be read as a term by itself ([WL] `prop:regrouping`). -/
theorem isTerm :
    IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P) A.constituents :=
  A.isGroup.valid _ (mem_singleton_self _)

/-- Distinct constituents of a step group are admissible ([WL] `def:groups-of-step`). -/
theorem pairwise_admissible :
    (A.constituents : Set (TermConstituent γ t.label.ord_le hk')).Pairwise
      (TermConstituent.Admissible fun W W' ↦ ¬F.Incompatible W W') :=
  A.isGroup.pairwise_admissible _ (mem_singleton_self _)

section Geometry

open CyclicArc
open MarkedConstituent (groupPlaces_subset mem_groupPieces places_subset_groupPlaces)

/-- Factors whose interiors cannot contain a cut of the ordered product
([WL] `def:groups-of-step`). Include touched intervals even before absorption.
An old occurrence contributes a scalar. -/
def factors : Set (Σ c, CyclicArc (γ c).length) :=
  {I | ∃ W : TermGroup C γ t.label.ord_le,
    .inl (.inl W) ∈ A.constituents ∧ I ∈ W.2.intervals} ∪
  {I | ∃ M, .inr M ∈ A.constituents ∧
    ∃ P ∈ (M.groups TermGroup.body).parts, I ∈ M.groupPieces P}

/-- Starts supplied by constituents that cut no factor of the class
([WL] `def:groups-of-step`). Only the constituents enter this test, as required by
[WL] `prop:interior-groups`(i). -/
def pieceStarts : Set (Σ c, Fin (γ c).length) :=
  {p | (∃ u ∈ A.constituents, p ∈ startsOf u) ∧
    ∀ J ∈ A.factors, p ∈ places J → head J = p}

/-- Activity supplies a place for every constituent ([WL] `def:groups-of-step`). -/
theorem pieces_nonempty (u) (hu : u ∈ A.constituents) :
    (pieces F.Incompatible u).Nonempty := by
  rcases u with ((W | v) | M)
  · exact coe_nonempty.2 W.2.places_nonempty
  · obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero
      (A.isTerm.isValidConstituent_inl_inr hu).2.1.1
    obtain ⟨p, hp⟩ := q.2.places_nonempty
    exact ⟨p, Or.inl (Set.mem_iUnion₂.2 ⟨q, hq, hp⟩)⟩
  · obtain ⟨⟨P, hP⟩, -⟩ := (A.isTerm.isMarked hu).isMarkedPolymer.2
    obtain ⟨Y, hY⟩ := (M.groups _).nonempty_of_mem_parts hP
    have hy := (M.groups _).le hP hY
    have ht := A.isTerm.touchingValid
    rcases ht.active M hu Y hy with ⟨p, hp⟩ | ⟨W, hw, h⟩
    · exact ⟨p, M.occupied_subset_pieces (.inl ⟨Y, hy, hp⟩)⟩
    exact (coe_nonempty.2 W.2.places_nonempty).mono
      (M.places_subset_pieces (ht.mem_touched M hu W hw ⟨Y, hy, h⟩))

/-- Every class contributes a bond ([WL] `def:groups-of-step`). -/
theorem arcSet_nonempty : ((mergeData F.Incompatible).arcSet A.constituents).Nonempty := by
  obtain ⟨u, hu⟩ := A.isMergeConnected.1
  exact (A.pieces_nonempty u hu).mono
    (ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible) (mem_coe.2 hu))

/-- On a single loop the pieces and intervening gaps already form one arc
([WL] `def:groups-of-step`). -/
theorem hullPlaces_arcSet :
    CyclicArc.hullPlaces ((mergeData F.Incompatible).arcSet A.constituents) =
      (mergeData F.Incompatible).arcSet A.constituents :=
  hullPlaces_arcSet_of_isMergeConnected A.isTerm A.pieces_nonempty A.isMergeConnected

variable [Finite κ]

/-- Geometry of [WL] `def:groups-of-step`. Take maximal arcs, starting a fully
covered loop at the least candidate that preserves every factor. The hull enforces
the single-interval invariant in the construction and is redundant by `hullPlaces_arcSet`. -/
def toInsertionGroup : InsertionGroup (C.pi (k + 1) hk') γ where
  domains := A.constituents.image bodyCubes
  domains_nonempty := A.isMergeConnected.1.image _
  intervals := CyclicArc.maximalArcs
    (CyclicArc.hullPlaces ((mergeData F.Incompatible).arcSet A.constituents)) A.pieceStarts
  intervals_nonempty := by
    obtain ⟨p, hp⟩ := A.arcSet_nonempty
    obtain ⟨I, hi, -⟩ := mem_biUnion.1 ((CyclicArc.mem_biUnion_maximalArcs
      (E := A.pieceStarts)).2 (CyclicArc.subset_hullPlaces _ hp))
    exact ⟨I, hi⟩
  len_pos := fun _ hi ↦ (CyclicArc.mem_maximalArcs.1 hi).1
  pairwiseDisjoint_places := CyclicArc.pairwiseDisjoint_maximalArcs
  subsingleton_of_forall_fst_eq := CyclicArc.subsingleton_maximalArcs_hullPlaces

@[simp] theorem domains_toInsertionGroup :
    A.toInsertionGroup.domains = A.constituents.image bodyCubes := rfl

/-- Exact interval specification, including the start convention of
[WL] `def:groups-of-step` in this construction. -/
theorem intervals_toInsertionGroup : A.toInsertionGroup.intervals =
    CyclicArc.maximalArcs ((mergeData F.Incompatible).arcSet A.constituents) A.pieceStarts := by
  simp only [toInsertionGroup, A.hullPlaces_arcSet]

@[simp] theorem mem_places_toInsertionGroup {p} : p ∈ A.toInsertionGroup.places ↔
    p ∈ (mergeData F.Incompatible).arcSet A.constituents := by
  rw [InsertionGroup.places, A.intervals_toInsertionGroup, CyclicArc.mem_biUnion_maximalArcs]

@[simp] theorem places_toInsertionGroup :
    (A.toInsertionGroup.places : Set _) = (mergeData F.Incompatible).arcSet A.constituents :=
  Set.ext fun _ ↦ A.mem_places_toInsertionGroup

private theorem mem_maximalArcs_hullPlaces {I} (hi : I ∈ A.toInsertionGroup.intervals) :
    I ∈ CyclicArc.maximalArcs
      (CyclicArc.hullPlaces ((mergeData F.Incompatible).arcSet A.constituents)) A.pieceStarts :=
  hi

/-- The intervals are maximal arcs of the filled set ([WL] `def:groups-of-step`). -/
theorem maximal_interval {I J} (hI : I ∈ A.toInsertionGroup.intervals)
    (hIJ : CyclicArc.places I ⊆ CyclicArc.places J)
    (hJ : CyclicArc.places J ⊆ A.toInsertionGroup.places) :
    CyclicArc.places J ⊆ CyclicArc.places I := by
  exact (CyclicArc.mem_maximalArcs.1 (A.mem_maximalArcs_hullPlaces hI)).2.2.1 J hIJ
    (fun _ hp ↦ (CyclicArc.mem_biUnion_maximalArcs (E := A.pieceStarts)).1 (hJ hp))

variable {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}
  {R : Finset (Finset (C.pi k t.label.ord_le).Idx)}
  {I : Σ c, CyclicArc (γ c).length} {p : Σ c, Fin (γ c).length}

section
omit [Finite κ]

private theorem factor_subset_arcSet (hi : I ∈ A.factors) :
    (places I : Set _) ⊆ (mergeData F.Incompatible).arcSet A.constituents := by
  intro x hx
  rcases hi with ⟨W, hw, hi⟩ | ⟨M, hm, R, hR, hi⟩
  · exact ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible)
      (mem_coe.2 hw) (W.2.places_subset_of_mem hi hx)
  · exact ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible)
      (mem_coe.2 hm) (M.occupied_subset_pieces
        (groupPlaces_subset hR (places_subset_groupPlaces hi hx)))

private theorem eq_of_mem_component_pieces (hm : .inr M ∈ A.constituents)
    (hR : R ∈ (M.groups TermGroup.body).parts) (hi : I ∈ M.groupPieces R)
    {M' : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le)} {R' J}
    (hn : .inr M' ∈ A.constituents) (hR' : R' ∈ (M'.groups TermGroup.body).parts)
    (hj : J ∈ M'.groupPieces R') (hp : p ∈ places I) (hq : p ∈ places J) : I = J := by
  obtain ⟨rfl, rfl⟩ := A.isTerm.eq_of_mem_groupPlaces A.pairwise_admissible
    F.incompatible_of_not_disjoint hm hn hR hR' (places_subset_groupPlaces hi hp)
      (places_subset_groupPlaces hj hq)
  by_contra h
  exact (not_disjoint_iff.2 ⟨p, hp, hq⟩) (pairwiseDisjoint_maximalArcSet
    (mem_groupPieces.1 hi) (mem_groupPieces.1 hj) h)

/-- A component piece begins at a valid cut. For a full piece the inner ranking
passes on the start of a touched interval ([WL] `lem:word-expansion`). -/
theorem head_mem_pieceStarts_of_groupPiece (hm : .inr M ∈ A.constituents)
    (hR : R ∈ (M.groups TermGroup.body).parts) (hi : I ∈ M.groupPieces R) :
    head I ∈ A.pieceStarts := by
  have hi' := mem_groupPieces.1 hi
  have hp := head_mem_places (I := I) hi'.1
  have hg := places_subset_groupPlaces hi hp
  have ht := A.isTerm.touchingValid
  refine ⟨⟨_, hm, groupPlaces_subset hR hg, ?_⟩, ?_⟩
  · intro S hS J hj h
    rw [A.eq_of_mem_component_pieces hm hS hj hm hR hi h hp]
  intro J hj h
  rcases hj with ⟨W, hw, hj⟩ | ⟨M', hn, R', hR', hj⟩
  · obtain ⟨hw', Y, hy, hY⟩ := ht.member_of_mem_groupPlaces A.pairwise_admissible
      F.incompatible_of_not_disjoint hm hR hw hg (W.2.places_subset_of_mem hj h)
    rcases I.2.len_le.eq_or_lt with hl | hl
    · have e : (head J).1 = I.1 := (fst_eq_of_mem_places h).symm
      obtain ⟨L, hL, he⟩ := exists_full_with_head hl e
      have hcut := start_mem_of_mem_maximalArcSet hi' hL
        (Set.mem_iUnion₂.2 ⟨W, hw', J, hj, he.symm⟩)
      obtain ⟨V, hv, K, hk, he⟩ := Set.mem_iUnion₂.1 hcut
      change head K = head I at he
      have hk' : head I ∈ places K := he ▸ head_mem_places (V.2.len_pos K hk)
      rw [eq_of_mem_member_intervals A.pairwise_admissible F.incompatible_of_not_disjoint
        hw (ht.mem_of_mem_touched M hm V hv) hj hk h hk', he]
    exact (head_eq_or_prevPlace_mem h).resolve_right fun hx ↦
      prevPlace_head_notMem_of_mem_maximalArcSet hi' hl
        ⟨Y, hy, .inr ⟨W, hw', hY, W.2.places_subset_of_mem hj hx⟩⟩
  · rw [A.eq_of_mem_component_pieces hn hR' hj hm hR hi h hp]

private theorem exists_pieceStart_of_candidate {u} (hu : u ∈ A.constituents)
    (hp : p ∈ startsOf u) : ∃ q ∈ A.pieceStarts, q.1 = p.1 := by
  by_cases hc : ∃ M, .inr M ∈ A.constituents ∧ ∃ R ∈ (M.groups TermGroup.body).parts,
      ∃ J ∈ M.groupPieces R, J.1 = p.1
  · obtain ⟨M, hm, R, hR, J, hj, he⟩ := hc
    exact ⟨_, A.head_mem_pieceStarts_of_groupPiece hm hR hj, he⟩
  have old {x : Σ c, Fin (γ c).length} {J} (he : x.1 = p.1)
      (hj : J ∈ A.factors) (hx : x ∈ places J) :
      ∃ W : TermGroup C γ t.label.ord_le, .inl (.inl W) ∈ A.constituents ∧ J ∈ W.2.intervals := by
    rcases hj with h | ⟨M, hm, R, hR, h⟩
    · exact h
    exact (hc ⟨M, hm, R, hR, J, h, (fst_eq_of_mem_places hx).symm.trans he⟩).elim
  by_cases h : ∃ J ∈ A.factors, p ∈ places J
  · obtain ⟨J, hj, hx⟩ := h
    obtain ⟨W, hw, hJ⟩ := old rfl hj hx
    have e : (head J).1 = p.1 := (fst_eq_of_mem_places hx).symm
    refine ⟨head J, ⟨⟨_, hw, J, hJ, rfl⟩, ?_⟩, e⟩
    intro K hk hK
    obtain ⟨V, hv, hi⟩ := old e hk hK
    rw [eq_of_mem_member_intervals A.pairwise_admissible F.incompatible_of_not_disjoint
      hv hw hi hJ hK (head_mem_places (W.2.len_pos J hJ))]
  exact ⟨p, ⟨⟨u, hu, hp⟩, fun J hj hx ↦ (h ⟨J, hj, hx⟩).elim⟩, rfl⟩

private theorem exists_pieceStart_of_occupied (hm : .inr M ∈ A.constituents)
    (hp : p ∈ M.occupied) : ∃ q ∈ A.pieceStarts, q.1 = p.1 := by
  obtain ⟨R, hR, J, hj, h⟩ := A.isTerm.touchingValid.exists_groupPiece hm hp
  exact ⟨_, A.head_mem_pieceStarts_of_groupPiece hm hR hj, (fst_eq_of_mem_places h).symm⟩

private theorem exists_pieceStart_of_loopArc {u K}
    (hu : u ∈ A.constituents) (hi : some K ∈ loopArcs u) :
    ∃ q ∈ A.pieceStarts, q.1 = K.1 := by
  have old {W : TermGroup C γ t.label.ord_le} (h : W.2.loopArc = some K) :
      head K ∈ head '' (W.2.intervals : Set _) :=
    ⟨K, by simp [InsertionGroup.loopArc_eq_some_iff.1 h], rfl⟩
  rcases u with ((W | v) | M)
  · exact A.exists_pieceStart_of_candidate hu (old (W := W) (Eq.symm hi))
  · obtain ⟨W, hw, he⟩ := hi
    exact A.exists_pieceStart_of_candidate (p := head K) hu
      (Set.mem_iUnion₂.2 ⟨W, hw, old he⟩)
  · exact A.exists_pieceStart_of_occupied hu
      (MarkedConstituent.start_mem_of_loopArc_eq_some (I := K) (Eq.symm hi))

private theorem exists_pieceStart_of_pieces {u} (hu : u ∈ A.constituents)
    (hp : p ∈ TermConstituent.pieces F.Incompatible u) : ∃ q ∈ A.pieceStarts, q.1 = p.1 := by
  rcases u with ((W | v) | M)
  · obtain ⟨I, hi, hx⟩ := W.2.mem_places.1 hp
    obtain ⟨q, hq, e⟩ := A.exists_pieceStart_of_candidate (p := head I) hu ⟨I, hi, rfl⟩
    exact ⟨q, hq, e.trans (fst_eq_of_mem_places hx).symm⟩
  · rcases hp with h | h
    · obtain ⟨W, hw, hp⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨I, hi, hx⟩ := W.2.mem_places.1 hp
      obtain ⟨q, hq, e⟩ := A.exists_pieceStart_of_candidate (p := head I) hu
        (Set.mem_iUnion₂.2 ⟨W, hw, I, hi, rfl⟩)
      exact ⟨q, hq, e.trans (fst_eq_of_mem_places hx).symm⟩
    obtain ⟨W, hw, h⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨_, _, h⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨_, h⟩ := Set.mem_iUnion.1 h
    obtain ⟨K, hi, e⟩ := exists_fst_eq_of_mem_arcGap h
    obtain ⟨q, hq, he⟩ := A.exists_pieceStart_of_loopArc (K := K) hu ⟨W, hw, hi⟩
    exact ⟨q, hq, he.trans e⟩
  · change p ∈ M.pieces at hp
    cases h : M.loopArc with
    | some I =>
      rw [M.pieces_eq_of_loopArc_eq_some h] at hp
      obtain ⟨q, hq, e⟩ := A.exists_pieceStart_of_loopArc (K := I) hu h.symm
      exact ⟨q, hq, e.trans (fst_eq_of_mem_places hp).symm⟩
    | none =>
      rw [MarkedConstituent.pieces, hullPlaces_of_loopHull_eq_none h] at hp
      exact A.exists_pieceStart_of_occupied hu hp
private theorem exists_pieceStart_on_loop
    (hp : p ∈ (mergeData F.Incompatible).arcSet A.constituents) :
    ∃ q ∈ A.pieceStarts, q.1 = p.1 := by
  obtain ⟨x, hx, he⟩ := Set.exists_blk_eq_of_mem_blockFill hp
  suffices ∃ q ∈ A.pieceStarts, q.1 = x.1 by
    obtain ⟨q, hq, eq⟩ := this
    exact ⟨q, hq, eq.trans (congrArg Prod.fst he)⟩
  rcases hx with h | h
  · obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.1 h
    exact A.exists_pieceStart_of_pieces hu hx
  obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨v, -, h⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨_, h⟩ := Set.mem_iUnion.1 h
  obtain ⟨I, hi, J, -, hx⟩ := exists_mem_arcGap_of_mem_gap F.Incompatible h
  obtain ⟨K, rfl, e⟩ := exists_fst_eq_of_mem_arcGap hx
  obtain ⟨q, hq, eq⟩ := A.exists_pieceStart_of_loopArc hu hi
  exact ⟨q, hq, eq.trans e⟩

end

/-- The first bond of a proper maximal arc starts a piece. An added gap or a
traversal fill would also cover its predecessor ([WL] `def:groups-of-step`). -/
theorem head_mem_pieceStarts_of_lt {I} (hi : I ∈ A.toInsertionGroup.intervals)
    (hl : I.2.len < (γ I.1).length) : CyclicArc.head I ∈ A.pieceStarts := by
  have hm := A.mem_maximalArcs_hullPlaces hi
  have hn := CyclicArc.prevPlace_head_notMem hm hl
  obtain ⟨hpos, hs, -⟩ := CyclicArc.mem_maximalArcs.1 hm
  have hp := CyclicArc.mem_of_mem_hullPlaces_of_prevPlace_notMem
    (hs (CyclicArc.head_mem_places hpos)) hn
  obtain ⟨u, hu, h⟩ := exists_mem_startsOf_of_mem_arcSet hp
    (fun h ↦ hn (CyclicArc.subset_hullPlaces _ h))
  refine ⟨⟨u, hu, h⟩, fun J hj hx ↦ ?_⟩
  exact (head_eq_or_prevPlace_mem hx).resolve_right fun hprev ↦
    hn (subset_hullPlaces _ (A.factor_subset_arcSet hj hprev))

/-- Every loop covered in full is read from a piece boundary
([WL] `def:groups-of-step`). -/
theorem head_mem_pieceStarts_of_full {I} (hi : I ∈ A.toInsertionGroup.intervals)
    (hl : I.2.len = (γ I.1).length) : CyclicArc.head I ∈ A.pieceStarts := by
  have h := CyclicArc.mem_maximalArcs.1 (A.mem_maximalArcs_hullPlaces hi)
  have hp := h.2.1 (CyclicArc.head_mem_places h.1)
  obtain ⟨p, hp, he⟩ : ∃ p ∈ (mergeData F.Incompatible).arcSet A.constituents, p.1 = I.1 := by
    cases e : CyclicArc.loopHull ((mergeData F.Incompatible).arcSet A.constituents) with
    | none =>
      rw [CyclicArc.hullPlaces_of_loopHull_eq_none e] at hp
      exact ⟨_, hp, rfl⟩
    | some J =>
      rw [CyclicArc.hullPlaces_of_loopHull_eq_some e] at hp
      exact ⟨_, CyclicArc.start_mem_of_loopHull_eq_some e,
        (CyclicArc.fst_eq_of_mem_places hp).symm⟩
  obtain ⟨q, hx, eq⟩ := A.exists_pieceStart_on_loop hp
  obtain ⟨J, hj, hJ⟩ := exists_full_with_head hl (eq.trans he)
  exact start_mem_of_mem_maximalArcs (A.mem_maximalArcs_hullPlaces hi) hj
    (show head J ∈ A.pieceStarts from hJ.symm ▸ hx)

/-- Even a full-loop interval starts at a piece boundary, as needed for the ordered
contraction in [WL] `def:groups-of-step`. -/
theorem head_mem_pieceStarts {I} (hi : I ∈ A.toInsertionGroup.intervals) :
    CyclicArc.head I ∈ A.pieceStarts := by
  exact I.2.len_le.eq_or_lt.elim (A.head_mem_pieceStarts_of_full hi)
    (A.head_mem_pieceStarts_of_lt hi)

/-- No cut splits a member interval or a maximal piece of a linked class, even on a
full loop or in the presence of overlapping old occurrences ([WL] `def:groups-of-step`). -/
theorem head_eq_of_mem_factor {I J} (hi : I ∈ A.toInsertionGroup.intervals)
    (hj : J ∈ A.factors) (hp : head I ∈ places J) : head J = head I := by
  exact (A.head_mem_pieceStarts hi).2 J hj hp

/-- Each interval starts at an actual factor head or an interval head of an old
occurrence ([WL] `def:groups-of-step`). In the latter case the cut can fall between
factors, on a background transport. -/
theorem exists_piece_head {I} (hi : I ∈ A.toInsertionGroup.intervals) :
    ∃ J, head J = head I ∧ (J ∈ A.factors ∨
      ∃ v, .inl (.inr v) ∈ A.constituents ∧ ∃ W ∈ v.1, J ∈ W.2.intervals) := by
  obtain ⟨u, hu, h⟩ := (A.head_mem_pieceStarts hi).1
  rcases u with ((W | v) | M)
  · obtain ⟨J, hj, he⟩ := h
    exact ⟨J, he, .inl (.inl ⟨W, hu, hj⟩)⟩
  · obtain ⟨W, hw, J, hj, he⟩ := Set.mem_iUnion₂.1 h
    exact ⟨J, he, .inr ⟨v, hu, W, hw, hj⟩⟩
  · obtain ⟨R, hr, J, hj, hp⟩ := A.isTerm.touchingValid.exists_groupPiece hu h.1
    have hf : J ∈ A.factors := .inr ⟨M, hu, R, hr, hj⟩
    exact ⟨J, A.head_eq_of_mem_factor hi hf hp, .inl hf⟩

/-- The filled arc set is partitioned by its maximal arcs, with a single arc in the
one-loop case ([WL] `def:groups-of-step`). Localisation cubes are collected by body. -/
theorem exists_insertionGroup :
    ∃ W : InsertionGroup (C.pi (k + 1) hk') γ,
      W.domains = A.constituents.image bodyCubes ∧
      (W.places : Set _) = (mergeData F.Incompatible).arcSet A.constituents ∧
      ∀ I ∈ W.intervals, ∀ J, CyclicArc.places I ⊆ CyclicArc.places J →
        CyclicArc.places J ⊆ W.places → CyclicArc.places J ⊆ CyclicArc.places I := by
  exact ⟨_, A.domains_toInsertionGroup, A.places_toInsertionGroup,
    fun _ hi _ ↦ A.maximal_interval hi⟩

/-- Every body lies in the domain ([WL] `lem:group-covering`(iv)). -/
theorem bodyCubes_subset_domain {u} (hu : u ∈ A.constituents) :
    bodyCubes u ⊆ A.toInsertionGroup.domain :=
  A.toInsertionGroup.subset_domain (by rw [A.domains_toInsertionGroup]; exact mem_image_of_mem _ hu)

end Geometry

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF in
/-- Incompatible groups of the form have a common site of their bodies
([WL] `def:dressed-loop`(vii), `lem:group-covering`(ii), case (v)). -/
theorem _root_.CoreLean.WilsonLoop.DressedLoopForm.IsDressed.exists_mem_body_of_incompatible
    {W V} (hW : W ∈ F.groups) (hV : V ∈ F.groups) (h : F.Incompatible W V) :
    ∃ x ∈ W.body, x ∈ V.body := by
  obtain ⟨x, hx, hxV⟩ := not_disjoint_iff.1 (hF.domains_meet W hW V hV h)
  have h₁ : 1 ≤ 8 * C.M := Nat.mul_pos (by decide) (pow_pos C.L_pos _)
  exact ⟨x, W.2.dependenceSet_mono h₁ hx, V.2.unionSites_domain_subset_dependenceSet _ hxV⟩

include hF hP in
/-- The pieces of each body form chains with gaps of at most one fine site
([WL] `lem:group-covering`(i)). For a marked polymer these are the support cubes
and touched members. This site statement also serves the diameter estimate in
`lem:cube-set-sizes`(ii). -/
theorem connected_bodySites {u} (hu : u ∈ A.constituents) :
    ((siteGraph C.size).induce (bodySites u : Set (Site C.size))).Connected := by
  classical
  have old W (hw : W ∈ F.groups) := TermGroup.connected_body (hF.isConnected_domain W hw)
  rcases u with ((W | o) | M)
  · exact old W (A.mem_groups W hu)
  · obtain ⟨_, hc, hm⟩ := A.isTerm.isValidConstituent_inl_inr hu
    refine hc.connected_induce_biUnion (A := TermGroup.body)
      (fun W hw ↦ old W (hm W hw).1) ?_
    intro W hw V hv h
    obtain ⟨x, hx, hy⟩ := hF.exists_mem_body_of_incompatible (hm W hw).1 (hm V hv).1 h
    exact ⟨x, hx, x, hy, .inl rfl⟩
  have ht := A.isTerm.touchingValid
  have hbase := (A.isTerm.isMarked hu).connected_induce_union_touched
    (C.pi_side_dvd_pi_of_le (Nat.le_succ k) hk') (ht.touchesSites_of_mem_touched M hu)
    (fun W hw ↦ old W (A.mem_groups W (ht.mem_of_mem_touched M hu W hw)))
  have hc := A.isTerm.carriersValid.carriesValidly M hu
  rw [bodySites, MarkedConstituent.body, MarkedConstituent.support, MarkedConstituent.domain,
    CubeGrid.unionSites_union, CubeGrid.unionSites_union, union_right_comm,
    union_right_comm (CubeGrid.unionSites _ M.polymer)]
  refine connected_induce_unionSites_sup
    (connected_induce_unionSites_sup hbase subset_union_left ?_)
    (subset_union_left.trans subset_union_left) ?_
  · intro l hl
    obtain ⟨Z, hZ, h⟩ := hc.notSim_of_mem_links l hl _ (hc.polymer_mem_of_mem_links l hl)
    exact ⟨(A.isTerm.isVac_of_mem_links hu hl).isConn_sup hP,
      h.mono (Multiset.le_sup hZ) Subset.rfl⟩
  · intro Γ hΓ
    obtain ⟨Z, hZ, h⟩ := hc.notSim_of_mem_vacuum Γ hΓ
    exact ⟨(A.isTerm.isVac_of_mem_vacuum hu hΓ).isConn_sup hP,
      h.mono (Multiset.le_sup hZ) Subset.rfl⟩

include hF hP in
/-- The cubes of each body are connected ([WL] `lem:group-covering`(i)), including the
union over the groups of a single old occurrence. -/
theorem isTouchConn_bodyCubes {u} (hu : u ∈ A.constituents) :
    Cubes.IsTouchConn (bodyCubes u) := by
  let g := C.pi (k + 1) hk'
  let T := Cubes.touchGraph g.num
  have hs := A.connected_bodySites hF hP hu
  obtain ⟨lo, upper⟩ := bodyCubes_bounds u
  have hmem (x) (hx : x ∈ bodySites u) : g.cubeOf x ∈ bodyCubes u :=
    lo (CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩)
  have join {x y} (hx : x ∈ bodyCubes u) (hy : y ∈ bodyCubes u) (hxy : Cubes.Touch x y) :
      T.ReachableIn (bodyCubes u) x y := by
    rcases eq_or_ne x y with rfl | h
    · exact .rfl
    exact (Cubes.touchGraph_adj.2 ⟨h, hxy⟩).reachableIn hx hy
  obtain ⟨b⟩ := hs.nonempty
  refine connected_induce_iff_reachableIn.2 ⟨⟨_, hmem _ b.2⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨i, hi, hix⟩ := Cubes.mem_enlarge.1 (upper hx)
  obtain ⟨j, hj, hjy⟩ := Cubes.mem_enlarge.1 (upper hy)
  obtain ⟨p, hp, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hi
  obtain ⟨q, hq, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hj
  refine (join (hmem p hp) hx hix).symm.trans (ReachableIn.trans ?_ (join (hmem q hq) hy hjy))
  have h := (connected_induce_iff_reachableIn.1 hs).2 p hp q hq
  clear hq hj hjy
  induction h with
  | refl => exact .rfl
  | tail _ e ih =>
    exact ih.trans (join (hmem _ e.2.1) (hmem _ e.2.2)
      (CubeGrid.near_of_dinf_le (e.1.2.trans (by rw [one_mul]; exact g.side_pos))))

open CubeGrid Cubes

include hF in
private theorem bodyCubes_meet_old_member {o V}
    (hu : .inl (.inr o) ∈ A.constituents) (hv : .inl (.inl V) ∈ A.constituents)
    (huv : ∃ q ∈ o.1, F.Incompatible q V) :
    ¬Disjoint (bodyCubes (hk' := hk') (.inl (.inr o))) (bodyCubes (.inl (.inl V))) := by
  classical
  let g := C.pi (k + 1) hk'
  obtain ⟨q, hq, hqV⟩ := huv
  obtain ⟨x, hx, hxV⟩ := hF.exists_mem_body_of_incompatible
    ((A.isTerm.isValidConstituent_inl_inr hu).2.2 q hq).1 (A.mem_groups V hv) hqV
  exact not_disjoint_iff.2 ⟨g.cubeOf x, mem_biUnion.2 ⟨q, Multiset.mem_toFinset.2 hq,
    mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩⟩,
    mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hxV, rfl⟩⟩

omit [Fintype κ] in
private theorem bodyCubes_meet_marked_member {M V}
    (hu : .inr M ∈ A.constituents) (hv : .inl (.inl V) ∈ A.constituents)
    (huv : M.TouchesSites V.body ∨ M.DomainMeetsSites V.body) :
    ¬Disjoint (bodyCubes (.inr M)) (bodyCubes (.inl (.inl V))) := by
  classical
  rcases huv with h | h
  · have ht := A.isTerm.touchingValid.mem_touched M hu V hv h
    obtain ⟨x, hx⟩ := unionSites_nonempty.2 V.2.domain_nonempty
    have hx' : (C.pi (k + 1) hk').cubeOf x ∈ (C.pi (k + 1) hk').meeting V.body :=
      mem_meeting_iff_exists_cubeOf_eq.2
        ⟨x, V.2.unionSites_domain_subset_dependenceSet _ hx, rfl⟩
    exact not_disjoint_iff.2 ⟨_, mem_union_right _ (mem_biUnion.2 ⟨V, ht, hx'⟩), hx'⟩
  exact fun hd ↦ M.not_disjoint_enlarge_support_meeting h (hd.mono_left subset_union_left)

omit [Fintype κ] in
private theorem bodyCubes_meet_marked_old {M o}
    (h : Tie F.Incompatible (hk' := hk') (.inr M) (.inl (.inr o))) :
    ¬Disjoint (bodyCubes (.inr M)) (bodyCubes (.inl (.inr o))) := by
  classical
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨x, hx, hxq⟩ := not_disjoint_iff.1 (M.not_disjoint_enlarge_support_meeting h)
  exact not_disjoint_iff.2 ⟨x, mem_union_left _ hx,
    mem_biUnion.2 ⟨q, Multiset.mem_toFinset.2 hq, hxq⟩⟩

omit [Fintype κ] in
/-- Marked polymers tied by (ii) or (iv) have supports which share a cube or a wall
([WL] `lem:group-covering`(ii)). -/
theorem notSim_support_of_tie {M M'} (hu : .inr M ∈ A.constituents)
    (huv : M.Carries M' ∨ M.LinkMeets M') : PolymerGrid.NotSim M.support M'.support := by
  rcases huv with (⟨l, hl, hm⟩ | ⟨o, ho, Z, hZ, h⟩) | h
  · obtain ⟨Z, hZ, h⟩ :=
      (A.isTerm.carriersValid.carriesValidly M hu).notSim_of_mem_links l hl _ hm
    exact h.mono ((M.subset_domain_of_mem_links hl hZ).trans M.domain_subset_support)
      M'.polymer_subset_support
  · exact h.mono ((Multiset.le_sup hZ).trans (M.sup_subset_support_of_mem_vacuum ho))
      M'.polymer_subset_support
  · exact ((M.notSim_domain_iff M').2 (.inr (.inl h))).mono
      M.domain_subset_support M'.domain_subset_support

omit [Fintype κ] in
private theorem bodyCubes_meet_marked_marked {M M'} (hu : .inr M ∈ A.constituents)
    (huv : M.Carries M' ∨ M.LinkMeets M') :
    ¬Disjoint (bodyCubes (.inr M)) (bodyCubes (.inr M')) := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := A.notSim_support_of_tie hu huv
  exact not_disjoint_iff.2 ⟨y, mem_union_left _ (mem_enlarge.2 ⟨x, hx, touch_of_eq_or_adj hxy⟩),
    mem_union_left _ (subset_enlarge _ hy)⟩

include hF in
private theorem bodyCubes_meet_of_tie {u v} (hu : u ∈ A.constituents) (hv : v ∈ A.constituents)
    (huv : Tie F.Incompatible u v) : ¬Disjoint (bodyCubes u) (bodyCubes v) := by
  rcases u with ((W | o) | M) <;> rcases v with ((V | w) | M') <;>
    simp only [Tie] at huv
  · exact A.bodyCubes_meet_old_member hF hu hv huv
  · exact A.bodyCubes_meet_marked_member hu hv huv
  · exact bodyCubes_meet_marked_old (F := F) huv
  · exact A.bodyCubes_meet_marked_marked hu huv

include hF in
/-- Tied constituents have a common body cube ([WL] `lem:group-covering`(ii)). -/
theorem bodyCubes_meet {u v} (hu : u ∈ A.constituents) (hv : v ∈ A.constituents)
    (huv : (ties F.Incompatible).Adj u v) :
    ¬Disjoint (bodyCubes u) (bodyCubes v) := by
  rcases (ties_adj F.Incompatible).1 huv with ⟨-, h | h⟩
  · exact A.bodyCubes_meet_of_tie hF hu hv h
  · exact fun hd ↦ A.bodyCubes_meet_of_tie hF hv hu h hd.symm

end StepGroup

end CoreLean.WilsonLoop
