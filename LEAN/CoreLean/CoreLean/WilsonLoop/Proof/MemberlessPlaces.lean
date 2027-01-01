module

public import CoreLean.WilsonLoop.Proof.MemberlessVertices

/-!
# The places of a polymer vertex without members — [WL] `lem:cube-set-sizes`(ii)

The count of [WL] `prop:rooted-sums`(iv) sums over all marked constituents `v` which touch no
member and whose components lie in their polymer, whether or not they occur in a term. This file
locates the bonds at the places occupied by such a vertex, from these two properties alone.

## Main statements

* `MarkedConstituent.exists_component_of_mem_occupied`: without touched members an occupied bond is
  assigned to a component.
* `MarkedConstituent.cubeOf_posCoord_mem_polymer`: the cube which carries it lies in the polymer.
* `MarkedConstituent.bondCubes_subset_enlarge_polymer`,
  `MarkedConstituent.dinf_site_le_reach`,
  `MarkedConstituent.placeTraversals_subset_biUnion_polymer`: its end cubes lie in the enlarged
  polymer, the initial sites of two occupied bonds are within `reach`, and the traversals at
  occupied places meet the cubes of the polymer.
* `MarkedConstituent.occupied_bounds_of_touched_eq_empty`: these bounds together.
* `MarkedConstituent.len_le_of_touched_eq_empty`: the arc of a vertex which lies on one loop has
  length at most `4 Λ reach`.
* `MarkedConstituent.placeCubes_window_subset_enlarge_polymer`,
  `MarkedConstituent.placeTraversals_window_subset_biUnion_polymer`: the cubes and the traversals
  of the window of a vertex which does not lie on one loop.
* `MarkedConstituent.IsMemberlessQuadruple.occupied_bounds`: the bounds for the vertices of the
  count.

## Implementation notes

A bond belongs to the component which contains the initial site of the positive bond carrying it
(`MarkedConstituent.occupied`). A negative bond starts one fine step after that site, so its
initial site can lie in a cube which touches the polymer from outside. This accounts for the
enlargement. The distance of two initial sites exceeds that of the positive bases by at most one
fine step, also if both bonds are negative (`Bond.dinf_site_le_dinf_posCoord_add_one`), and
`MarkedConstituent.reach` already counts this step beyond the diameter of the body.

An occurring vertex has the stronger `MarkedConstituent.IsMarked.bondCubes_subset_polymer`, since
its polymer contains the enlargements of its components.

## References

[WL] `def:groups-of-step`, `eq:bodies`, `lem:arcs-around-set`, `lem:group-covering`(i),
`lem:cube-set-sizes`(ii), `prop:rooted-sums`(iv).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- **The initial sites of two bonds are at most one step farther apart than those of the positive
bonds which carry them.** A negative bond starts one step in the positive direction from its
positive base: two such steps cancel if the bonds have the same direction, and change different
coordinates otherwise. -/
theorem _root_.CoreLean.Bond.dinf_site_le_dinf_posCoord_add_one {n : ℕ} [NeZero n]
    (b c : Bond n) :
    Blocks.dinf b.site c.site ≤ Blocks.dinf b.posCoord.2 c.posCoord.2 + 1 := by
  have h1 : Blocks.cd (1 : ZMod n) ≤ 1 := by simpa using Blocks.cd_intCast_le (N := n) (1 : ℤ)
  have hsite (b : Bond n) (ν : Fin 4) :
      b.site ν = b.posCoord.2 ν + if b.pos = false ∧ ν = b.dir then 1 else 0 := by
    obtain ⟨x, μ, _ | _⟩ := b <;> simp [unit, Pi.single_apply]
  refine Blocks.dinf_le_iff.2 fun ν ↦ ?_
  have key : ∃ e : ZMod n, Blocks.cd e ≤ 1 ∧
      b.site ν - c.site ν = (b.posCoord.2 ν - c.posCoord.2 ν) + e := by
    rw [hsite b, hsite c]
    split_ifs
    · exact ⟨0, by simp [Blocks.cd_zero], by ring⟩
    · exact ⟨1, h1, by ring⟩
    · exact ⟨-1, by rwa [Blocks.cd_neg], by ring⟩
    · exact ⟨0, by simp [Blocks.cd_zero], by ring⟩
  obtain ⟨e, he, h⟩ := key
  rw [h]
  exact (Blocks.cd_add_le _ _).trans (add_le_add (Blocks.cd_le_dinf _ _ ν) he)

namespace MarkedConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {h : k ≤ C.k} {hk : k + 1 ≤ C.k}
  {v : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h)}
  {p q : Σ c, Fin (γ c).length}

/-- **Without touched members an occupied bond is assigned to a component** ([WL]
`def:groups-of-step`). -/
theorem exists_component_of_mem_occupied (ht : v.touched = ∅) (hp : p ∈ v.occupied) :
    ∃ Y ∈ v.components, (C.pi k h).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ Y := by
  simpa [occupied, ht] using hp

/-- **The coarse cube which carries an occupied bond lies in the polymer** ([WL]
`lem:group-covering`(i)), if no member is touched and the components lie in the polymer. -/
theorem cubeOf_posCoord_mem_polymer (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hp : p ∈ v.occupied) :
    (C.pi (k + 1) hk).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ v.polymer := by
  obtain ⟨Y, hY, hpY⟩ := exists_component_of_mem_occupied ht hp
  rw [← CubeGrid.parent_cubeOf (C.pi_side_dvd_pi_of_le k.le_succ hk)]
  exact CubeGrid.mem_refine.1 (hv (le_sup (f := id) hY hpY))

/-- **Both end cubes of an occupied bond lie in the enlarged polymer** ([WL]
`lem:group-covering`(i)). -/
theorem bondCubes_subset_enlarge_polymer (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hp : p ∈ v.occupied) :
    (C.pi (k + 1) hk).bondCubes ((γ p.1).get p.2) ⊆ Cubes.enlarge v.polymer :=
  CubeGrid.bondCubes_subset_enlarge _ (CubeGrid.cubeOf_posCoord_mem_bondCubes _ _)
    (cubeOf_posCoord_mem_polymer ht hv hp)

/-- **The initial sites of two occupied bonds are within `reach`** ([WL]
`lem:cube-set-sizes`(ii)): the positive bonds which carry them start in the body, and `reach`
exceeds the diameter of the body by one fine step, up to the cap at half the period. -/
theorem dinf_site_le_reach (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hp : p ∈ v.occupied) (hq : q ∈ v.occupied) :
    Blocks.dinf ((γ p.1).get p.2).site ((γ q.1).get q.2).site ≤ v.reach := by
  have hbody {r : Σ c, Fin (γ c).length} (hr : r ∈ v.occupied) :
      ((γ r.1).get r.2).posCoord.2 ∈ v.body :=
    mem_union_left _ (CubeGrid.mem_unionSites.2
      (v.polymer_subset_support (cubeOf_posCoord_mem_polymer ht hv hr)))
  exact le_min (Blocks.dinf_le_half _ _) ((Bond.dinf_site_le_dinf_posCoord_add_one _ _).trans
    (Nat.add_le_add_right (Blocks.dinf_le_dinfDiam (hbody hp) (hbody hq)) 1))

/-- **The arc of a vertex which lies on one loop has length at most `4 Λ reach`** ([WL]
`lem:arcs-around-set`, `lem:cube-set-sizes`(ii)), the bound of
`IsMarked.len_le_of_loopArc_eq_some` for a vertex without touched members whose components lie in
its polymer. -/
theorem len_le_of_touched_eq_empty (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ a) {I} (hI : v.loopArc = some I) :
    (I.2.len : ℝ) ≤ 4 * Λ * v.reach :=
  len_le_of_forall_dinf_site_le_reach (fun _ hp _ hq ↦ dinf_site_le_reach ht hv hp hq) hγ hI

/-- **The cubes at occupied places lie in the enlarged polymer** ([WL] `lem:cube-set-sizes`(ii)). -/
theorem placeCubes_subset_enlarge_polymer (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    {T : Finset (Σ c, Fin (γ c).length)} (hT : ↑T ⊆ v.occupied) :
    placeCubes (C.pi (k + 1) hk) γ T ⊆ Cubes.enlarge v.polymer :=
  biUnion_subset.2 fun _ hp ↦ bondCubes_subset_enlarge_polymer ht hv (hT hp)

/-- **The traversals at occupied places meet the cubes of the polymer itself** ([WL]
`lem:cube-set-sizes`(ii): the bonds of the loops in `M` "are met by at most `4 Λ̄ M #(M)`
traversals"), for traversals of `s` fine bonds. -/
theorem placeTraversals_subset_biUnion_polymer [Fintype κ] (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer) (s : ℕ)
    {T : Finset (Σ c, Fin (γ c).length)} (hT : ↑T ⊆ v.occupied) :
    placeTraversals γ s T ⊆ v.polymer.biUnion (traversalsMeeting (C.pi (k + 1) hk) γ s) :=
  placeTraversals_subset_biUnion_of_forall_exists fun _ hp ↦
    ⟨_, cubeOf_posCoord_mem_polymer ht hv (hT hp), CubeGrid.cubeOf_posCoord_mem_bondCubes _ _⟩

/-- **The places of a polymer vertex without members** ([WL] `lem:cube-set-sizes`(ii), for the
count of `prop:rooted-sums`(iv)). If `v` touches no member and its components lie in its polymer,
the coarse cube which carries an occupied bond lies in the polymer and both end cubes lie in its
enlargement; the initial sites of two occupied bonds are within `reach`; and the traversals at
occupied places meet the cubes of the polymer. No occurrence in a term, no enlargement of the
components and no property of the loops is assumed. -/
theorem occupied_bounds_of_touched_eq_empty [Fintype κ]
    (v : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h)) (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer) :
    (∀ p ∈ v.occupied,
      (C.pi (k + 1) hk).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ v.polymer ∧
      (C.pi (k + 1) hk).bondCubes ((γ p.1).get p.2) ⊆ Cubes.enlarge v.polymer) ∧
    (∀ p ∈ v.occupied, ∀ q ∈ v.occupied,
      Blocks.dinf ((γ p.1).get p.2).site ((γ q.1).get q.2).site ≤ v.reach) ∧
    ∀ s (T : Finset (Σ c, Fin (γ c).length)), ↑T ⊆ v.occupied →
      placeTraversals γ s T ⊆ v.polymer.biUnion (traversalsMeeting (C.pi (k + 1) hk) γ s) :=
  ⟨fun _ hp ↦ ⟨cubeOf_posCoord_mem_polymer ht hv hp, bondCubes_subset_enlarge_polymer ht hv hp⟩,
    fun _ hp _ hq ↦ dinf_site_le_reach ht hv hp hq,
    fun s _ hT ↦ placeTraversals_subset_biUnion_polymer ht hv s hT⟩

/-! ### The window across loops -/

/-- **The cubes of the window of a vertex which does not lie on one loop** lie in the enlarged
polymer ([WL] `lem:cube-set-sizes`(ii)): the window is the set of the occupied places. -/
theorem placeCubes_window_subset_enlarge_polymer [Finite κ] (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hl : v.loopArc = none) (Λ : ℝ) :
    placeCubes (C.pi (k + 1) hk) γ (v.window Λ) ⊆ Cubes.enlarge v.polymer :=
  placeCubes_subset_enlarge_polymer ht hv (v.window_of_loopArc_eq_none Λ hl).subset

/-- **The traversals of the window of a vertex which does not lie on one loop** meet the cubes of
the polymer ([WL] `lem:cube-set-sizes`(ii)). -/
theorem placeTraversals_window_subset_biUnion_polymer [Fintype κ] (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hl : v.loopArc = none) (Λ : ℝ) (s : ℕ) :
    placeTraversals γ s (v.window Λ) ⊆
      v.polymer.biUnion (traversalsMeeting (C.pi (k + 1) hk) γ s) :=
  placeTraversals_subset_biUnion_polymer ht hv s (v.window_of_loopArc_eq_none Λ hl).subset

/-- **The places of the vertices of the count** ([WL] `prop:rooted-sums`(iv)): the bounds of
`occupied_bounds_of_touched_eq_empty` for a polymer vertex without members, in particular for an
occurring one (`StepGroup.isMemberlessQuadruple_of_mem_occurringVertices`). -/
theorem IsMemberlessQuadruple.occupied_bounds [Fintype κ] (hv : v.IsMemberlessQuadruple) :
    (∀ p ∈ v.occupied,
      (C.pi (k + 1) hk).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ v.polymer ∧
      (C.pi (k + 1) hk).bondCubes ((γ p.1).get p.2) ⊆ Cubes.enlarge v.polymer) ∧
    (∀ p ∈ v.occupied, ∀ q ∈ v.occupied,
      Blocks.dinf ((γ p.1).get p.2).site ((γ q.1).get q.2).site ≤ v.reach) ∧
    ∀ s (T : Finset (Σ c, Fin (γ c).length)), ↑T ⊆ v.occupied →
      placeTraversals γ s T ⊆ v.polymer.biUnion (traversalsMeeting (C.pi (k + 1) hk) γ s) :=
  occupied_bounds_of_touched_eq_empty v hv.touched_eq hv.sup_components_subset

end MarkedConstituent

end CoreLean.WilsonLoop
