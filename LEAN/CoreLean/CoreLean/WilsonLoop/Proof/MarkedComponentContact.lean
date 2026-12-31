module

public import CoreLean.WilsonLoop.Core.MarkedActivityGeometry
public import CoreLean.WilsonLoop.Proof.MarkedIncidence

/-!
# The contacts of the connected components of a marked polymer

Two local facts about a marked polymer `M` of the step `k + 1` ([WL] `prop:marked-polymers`),
used in the count of [WL] `prop:rooted-sums`(v):

* every connected component `Q` of `M` contains the cover of the enlargement `Y^∼` of a component
  `Y` of one of its groups, hence a cube of `π_k` of the union of the components (the sets `D_G`
  of the groups lie in `M` and meet every connected component, Core, the proof of
  `lem:marked-activity`);
* a component `Y` of a group with a cube in `Q` which touches the dependence set of a member `W`
  makes `Q` meet that dependence set ([WL] the proof of `lem:group-covering`(i): "a component of a
  group which touches a member lies in a connected component of `M`"), so that `Q` and `W` are
  adjacent in the incidence graph of `prop:rooted-sums`(v).

## Main statements

* `CubeGrid.TouchesSites.not_disjoint_enlarge_meeting`: a union of cubes which touches a set of
  sites has a cube of its enlargement which meets the set.
* `CubeGrid.cover_meeting_subset`: the cubes of a coarser grid over the cubes which meet a set meet
  it.
* `MarkedConstituent.IsMarked.cover_enlarge_subset_of_not_disjoint`: the cover of the enlargement of
  a component lies in each connected component of `M` which it meets.
* `MarkedConstituent.IsMarked.exists_cover_enlarge_subset`: each connected component of `M`
  contains the cover of the enlargement of a component.
* `MarkedConstituent.IsMarked.not_disjoint_meeting_of_touchesSites`: the contact of a connected
  component with the sets touched by the components with a cube in it.
* `MarkedConstituent.IsMarked.component_contact`: both facts together.
* `MarkedConstituent.IsMarked.connected_induce_components_meeting`: the graph of the connected
  components of `M` and its touched members, adjacent when the component meets the dependence set
  of the member, is connected ([WL] `prop:rooted-sums`(v)).

## Implementation notes

The touching of [WL] is read with the neighbourhood of radius `1` (`CubeGrid.TouchesSites`); a site
within the distance `1` of a cube of `π_k` lies in a cube which shares a point with it, so the
dependence set meets the enlargement `Y^∼` of a touching component, which lies in one connected
component of `M`. The dependence sets `dep` are arbitrary.

## References

[WL] `prop:marked-polymers`, `lem:group-covering`(i), `prop:rooted-sums`(v); Core
`lem:fluctuation-identity`, `lem:marked-activity`.
-/

@[expose] public section

open Finset SimpleGraph

namespace CoreLean.WilsonLoop

/-! ### Touching and meeting -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Y : Finset g.Idx} {S : Finset (Site n)}

/-- **A union of cubes which touches a set of sites has a cube of its enlargement which meets the
set**: a site of `S` within the distance `1` of a cube of `Y` lies in a cube which shares a point
with that cube. -/
theorem TouchesSites.not_disjoint_enlarge_meeting (h : g.TouchesSites Y S) :
    ¬Disjoint (Cubes.enlarge Y) (g.meeting S) := by
  obtain ⟨c, hcY, hc⟩ := not_disjoint_iff.1 h
  obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 (mem_meeting.1 hc)
  obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hxS
  have hzY : z ∈ siteNbhd (g.unionSites Y) 1 :=
    mem_siteNbhd.2 ⟨x, mem_unionSites.2 (mem_sites.1 hx ▸ hcY), Blocks.dinf_comm x z ▸ hxz⟩
  exact not_disjoint_iff.2 ⟨g.cubeOf z,
    mem_unionSites.1 (g.siteNbhd_unionSites_subset_enlarge g.side_pos hzY),
    mem_meeting_iff_exists_cubeOf_eq.2 ⟨z, hz, rfl⟩⟩

/-- **The cubes of a coarser grid over the cubes which meet a set meet it.** -/
theorem cover_meeting_subset (hgG : g.side ∣ G.side) (S : Finset (Site n)) :
    cover g G (g.meeting S) ⊆ G.meeting S := fun _ hq ↦ by
  obtain ⟨c, hc, rfl⟩ := mem_cover.1 hq
  obtain ⟨z, hz, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
  exact mem_meeting_iff_exists_cubeOf_eq.2 ⟨z, hz, (parent_cubeOf hgG z).symm⟩

/-- **A union of cubes which touches a set of sites has a cube of the cover of its enlargement
which meets the set.** -/
theorem TouchesSites.not_disjoint_cover_enlarge_meeting (hgG : g.side ∣ G.side)
    (h : g.TouchesSites Y S) : ¬Disjoint (cover g G (Cubes.enlarge Y)) (G.meeting S) := by
  obtain ⟨c, hcY, hcS⟩ := not_disjoint_iff.1 h.not_disjoint_enlarge_meeting
  exact not_disjoint_iff.2 ⟨parent g G c, mem_cover.2 ⟨c, hcY, rfl⟩,
    cover_meeting_subset hgG S (mem_cover.2 ⟨c, hcS, rfl⟩)⟩

end CubeGrid

/-! ### The connected components of a marked polymer -/

namespace MarkedConstituent

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {ι : Type*} {dep : ι → Finset (Site n)}
  {M : MarkedConstituent g G ι} {Y : Finset g.Idx} {Q : Finset G.Idx}

/-- The cover of the enlargement of a component of a marked polymer is connected. -/
theorem IsMarked.isConn_cover_enlarge (h : M.IsMarked dep) (hgG : g.side ∣ G.side)
    (hY : Y ∈ M.components) : Cubes.IsConn (CubeGrid.cover g G (Cubes.enlarge Y)) :=
  CubeGrid.IsConn.cover hgG (Cubes.IsConn.enlarge (h.isComponentFamily.1 Y hY))

/-- **The cover of the enlargement of a component lies in each connected component of the marked
polymer which it meets** ([WL] the proof of `lem:group-covering`(i): "the sets `Y^∼` lie in `M`",
and they are connected). -/
theorem IsMarked.cover_enlarge_subset_of_not_disjoint (h : M.IsMarked dep)
    (hgG : g.side ∣ G.side) (hY : Y ∈ M.components) (hQ : Q ∈ Cubes.components M.polymer)
    (hYQ : ¬Disjoint (CubeGrid.cover g G (Cubes.enlarge Y)) Q) :
    CubeGrid.cover g G (Cubes.enlarge Y) ⊆ Q :=
  (h.isConn_cover_enlarge hgG hY).subset_of_mem_components (h.cover_enlarge_subset hY) hQ
    (not_disjoint_iff_nonempty_inter.1 hYQ)

/-- **Each connected component of a marked polymer contains the cover of the enlargement of a
component of one of its groups** (Core, the proof of `lem:marked-activity`, "The sum": the
components of `M` meet the sets `D_G ⊆ M`; [WL] `prop:marked-polymers`: `D_G` is the union of the
sets `Y^∼` of the components of `G`). -/
theorem IsMarked.exists_cover_enlarge_subset (h : M.IsMarked dep) (hgG : g.side ∣ G.side)
    (hQ : Q ∈ Cubes.components M.polymer) :
    ∃ Y ∈ M.components, CubeGrid.cover g G (Cubes.enlarge Y) ⊆ Q := by
  have hne (P : (M.groups dep).parts) : (CubeGrid.markCover g G P.1).Nonempty := by
    obtain ⟨Y, hY⟩ := (M.groups dep).nonempty_of_mem_parts P.2
    obtain ⟨y, hy⟩ := h.nonempty_of_mem_components ((M.groups dep).le P.2 hY)
    exact ⟨_, CubeGrid.cover_subset_markCover hY (CubeGrid.mem_cover.2 ⟨y, hy, rfl⟩)⟩
  obtain ⟨x, hxQ, hx⟩ := h.isMarkedPolymer.inter_biUnion_marksIn_nonempty
    (fun P _ ↦ h.markCover_subset P.1 P.2) hne hQ |>.exists_mem.imp fun _ ↦ mem_inter.1
  obtain ⟨P, -, hxP⟩ := mem_biUnion.1 hx
  obtain ⟨Y, hY, hxY⟩ := CubeGrid.mem_markCover.1 hxP
  have hYc : Y ∈ M.components := (M.groups dep).le P.2 hY
  exact ⟨Y, hYc, h.cover_enlarge_subset_of_not_disjoint hgG hYc hQ
    (not_disjoint_iff.2 ⟨x, hxY, hxQ⟩)⟩

/-- **Each connected component of a marked polymer contains a cube of `π_k` of the union of the
components of its groups** (the hit condition of [WL] `prop:rooted-sums`: the sets `𝔜_v` have a
member in each connected component). -/
theorem IsMarked.sup_components_inter_refine_nonempty (h : M.IsMarked dep)
    (hgG : g.side ∣ G.side) (hQ : Q ∈ Cubes.components M.polymer) :
    (M.components.sup id ∩ CubeGrid.refine g G Q).Nonempty := by
  obtain ⟨Y, hY, hYQ⟩ := h.exists_cover_enlarge_subset hgG hQ
  obtain ⟨y, hy⟩ := h.nonempty_of_mem_components hY
  exact ⟨y, mem_inter.2 ⟨le_sup (f := id) hY hy, CubeGrid.cover_subset_iff.1
    ((CubeGrid.cover_mono (Cubes.subset_enlarge Y)).trans hYQ) hy⟩⟩

/-- **A connected component of a marked polymer meets each set of sites which a component with a
cube in it touches** ([WL] the proof of `prop:rooted-sums`(v): "a component of a group which
touches a member lies in a connected component of `M`", whose cubes then meet the dependence set
of the member). -/
theorem IsMarked.not_disjoint_meeting_of_touchesSites (h : M.IsMarked dep)
    (hgG : g.side ∣ G.side) (hQ : Q ∈ Cubes.components M.polymer) (hY : Y ∈ M.components)
    (hYQ : ¬Disjoint (CubeGrid.cover g G Y) Q) {S : Finset (Site n)} (hYS : g.TouchesSites Y S) :
    ¬Disjoint Q (G.meeting S) := by
  have hsub := h.cover_enlarge_subset_of_not_disjoint hgG hY hQ fun hd ↦
    hYQ (hd.mono_left (CubeGrid.cover_mono (Cubes.subset_enlarge Y)))
  exact fun hd ↦ hYS.not_disjoint_cover_enlarge_meeting hgG (hd.mono_left hsub)

/-- **The contacts of the connected components of a marked polymer** ([WL] `prop:marked-polymers`,
the proofs of `lem:group-covering`(i) and `prop:rooted-sums`(v)): each connected component `Q` of
`M` contains a cube of `π_k` of the union of the components of its groups, and meets the dependence
set of each member which a component with a cube in `Q` touches. -/
theorem IsMarked.component_contact (h : M.IsMarked dep) (hgG : g.side ∣ G.side)
    (hQ : Q ∈ Cubes.components M.polymer) :
    (M.components.sup id ∩ CubeGrid.refine g G Q).Nonempty ∧
      ∀ Y ∈ M.components, ¬Disjoint (CubeGrid.cover g G Y) Q →
        ∀ W, g.TouchesSites Y (dep W) → ¬Disjoint Q (G.meeting (dep W)) :=
  ⟨h.sup_components_inter_refine_nonempty hgG hQ, fun _ hY hYQ _ ↦
    h.not_disjoint_meeting_of_touchesSites hgG hQ hY hYQ⟩

variable {Γ : SimpleGraph (Finset G.Idx ⊕ ι)}

/-- **The graph of the connected components of a marked polymer and its touched members is
connected, for the adjacency through the dependence sets** ([WL] `prop:rooted-sums`(v): "a
component and a member being adjacent if a cube of the component meets the dependence set of the
member"): any graph `Γ` which joins a connected component `Q` of `M` to a touched member `W`
whenever `Q` has a cube which meets `dep W` is connected on these vertices. -/
theorem IsMarked.connected_induce_components_meeting (hgG : g.side ∣ G.side) (h : M.IsMarked dep)
    (ht : ∀ W ∈ M.touched, M.TouchesSites (dep W))
    (hΓ : ∀ Q ∈ Cubes.components M.polymer, ∀ W ∈ M.touched,
      ¬Disjoint Q (G.meeting (dep W)) → Γ.Adj (.inl Q) (.inr W)) :
    (Γ.induce (↑((Cubes.components M.polymer).disjSum M.touched) :
      Set (Finset G.Idx ⊕ ι))).Connected :=
  h.connected_induce_components_touched hgG ht fun _ hQ _ hY hYQ W hW hYW ↦
    hΓ _ hQ W hW (h.not_disjoint_meeting_of_touchesSites hgG hQ hY hYQ hYW)

end MarkedConstituent

end CoreLean.WilsonLoop
