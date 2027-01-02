module

public import CoreLean.DivergenceConversion
public import CoreLean.WilsonLoop.Core.CubeGridDistance
public import CoreLean.WilsonLoop.Proof.MemberlessPlaces
public import CoreLean.WilsonLoop.Proof.TouchWidth
import CoreLean.WilsonLoop.Proof.CubeSystem

/-!
# The window of a polymer vertex without members — [WL] `lem:cube-set-sizes`(ii)

The count of [WL] `prop:rooted-sums`(iv) charges the cube set of a polymer vertex to any cube of
its polymer. This needs the number of cubes and traversals of the vertex (`eq:polymer-cube-set`)
and the distance of its cubes from the polymer (the input of `eq:root-reduction`). Both are proved
here for a marked constituent which touches no member, from its geometry alone: its components lie
in its polymer, the polymer is connected, and its retained clusters are connected and incompatible
with the polymer. No occurrence in a term of the step is assumed.

## Main statements

* `Cubes.IsConn.union_biUnion_of_notSim`: a connected hub and connected sets, each of which shares
  a cube or a wall with it, have a connected union.
* `CubeGrid.dinfDiam_unionSites_add_one_le`: a connected union of `n` cubes has width at most `n`
  sides.
* `MarkedConstituent.isConn_support`: the polymer and its retained clusters form a connected union.
* `MarkedConstituent.reach_le_cubeCount_mul_side`: `d(M) ≤ M d̂(v)`.
* `MarkedConstituent.polymerCubeSize_le_of_touched_eq_empty`: the bound `eq:polymer-cube-set`.
* `MarkedConstituent.exists_near_body_of_touched_eq_empty`: a cube of the vertex is within
  `8 Λ d(M)` of its body.
* `MarkedConstituent.window_bounds_of_touched_eq_empty`: the size and the distance together.

## Implementation notes

The support of a cluster has to be connected as a whole: the incompatibility of the cluster with
the polymer concerns one of its polymers only, and says nothing about the others.

A negative bond starts one fine step away from its positive base, so an end of the first bond of
the window can lie outside the body. Its positive base lies in the polymer, and the extra step is
absorbed in `6 Λ d(M) + 1 ≤ 8 Λ d(M)`.

## References

[WL] `eq:bodies`, `lem:cube-set-sizes`(ii), `eq:polymer-reach`, `eq:polymer-cube-set`,
`prop:rooted-sums`(iv), `eq:root-reduction`.
-/

@[expose] public section

open Finset

/-- **Both ends of a bond are within one step of the initial site of the positive bond which
carries it.** -/
theorem CoreLean.Bond.dinf_posCoord_le_one_of_mem_ends {n : ℕ} [NeZero n] (b : Bond n)
    {y : Site n} (hy : y ∈ ({b.site, b.plus} : Finset (Site n))) :
    Blocks.dinf y b.posCoord.2 ≤ 1 := by
  have h := Transports.dinf_neighbour b
  have h' := (Blocks.dinf_comm b.site b.plus).trans_le h
  obtain ⟨x, μ, _ | _⟩ := b <;> rcases mem_insert.1 hy with rfl | hy <;>
    simp_all [Bond.posCoord, Bond.plus, Blocks.dinf_self]

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

/-! ### Connected unions of cubes -/

/-- **A connected hub with connected sets incompatible with it has a connected union** (Core,
`lem:piece-union`(i)): each of the sets shares a cube or a wall with the hub. The case of sets
which meet the hub is `Cubes.IsConn.union_biUnion`. -/
theorem Cubes.IsConn.union_biUnion_of_notSim {m : ℕ} {ι : Type*} {s : Finset ι}
    {X : Finset (Fin 4 → ZMod m)} {A : ι → Finset (Fin 4 → ZMod m)} (hX : Cubes.IsConn X)
    (hA : ∀ i ∈ s, Cubes.IsConn (A i)) (hXA : ∀ i ∈ s, PolymerGrid.NotSim X (A i)) :
    Cubes.IsConn (X ∪ s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert i s _ ih =>
    rw [biUnion_insert, ← union_assoc, union_right_comm]
    exact (ih (fun j hj ↦ hA j (mem_insert_of_mem hj))
      fun j hj ↦ hXA j (mem_insert_of_mem hj)).union_of_notSim (hA i (mem_insert_self i s))
        ((hXA i (mem_insert_self i s)).mono subset_union_left subset_rfl)

/-- **A connected union of `n` cubes has width at most `n` sides** ([WL]
`lem:cube-set-sizes`(ii): "the diameter of a connected finite union of closed sets is at most the
sum of their diameters"). The width of a set of sites counts the unit cell of a site. -/
theorem CubeGrid.dinfDiam_unionSites_add_one_le {n : ℕ} [NeZero n] (g : CubeGrid n)
    {X : Finset g.Idx} (hX : Cubes.IsConn X) :
    dinfDiam (g.unionSites X) + 1 ≤ #X * g.side :=
  hX.isTouchConn.dinfDiam_unionSites_add_one_le

namespace MarkedConstituent

variable {C : CubeSystem} {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ}
  {h : k ≤ C.k} {hk : k + 1 ≤ C.k}

/-! ### The support and the reach -/

section Support

variable (v : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h))

/-- **The support is the polymer with the supports of the retained clusters** ([WL]
`eq:bodies`), whether a link or a vacuum occurrence carries the cluster. -/
theorem support_eq_polymer_union_biUnion :
    v.support = v.polymer ∪ v.clusters.biUnion Multiset.sup := by
  rw [← sup_eq_biUnion, clusters, sup_union, sup_image]
  exact union_assoc _ _ _

variable {v}

/-- **The polymer and its retained clusters form a connected union** ([WL]
`lem:group-covering`(i)), if the polymer and the support of each cluster are connected and each
cluster is incompatible with the polymer. -/
theorem isConn_support (hM : Cubes.IsConn v.polymer)
    (hΓ : ∀ Γ ∈ v.clusters, Cubes.IsConn Γ.sup ∧ Cubes.ClusterNotSim Γ v.polymer) :
    Cubes.IsConn v.support := by
  rw [support_eq_polymer_union_biUnion]
  refine hM.union_biUnion_of_notSim (fun Γ h ↦ (hΓ Γ h).1) fun Γ h ↦ ?_
  obtain ⟨Z, hZ, hZM⟩ := (hΓ Γ h).2
  exact PolymerGrid.notSim_comm.1 (hZM.mono (Multiset.le_sup hZ) subset_rfl)

end Support

variable [DecidableEq κ]
  {v : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h)}

/-- Without touched members the body consists of the cubes of the support ([WL] `eq:bodies`). -/
theorem body_of_touched_eq_empty (ht : v.touched = ∅) :
    v.body = (C.pi (k + 1) hk).unionSites v.support := by
  simp [body, ht]

/-- **The diameter estimate `d(M) ≤ M d̂(v)`** of [WL] `lem:cube-set-sizes`(ii), in fine units,
for a vertex without touched members whose support is connected. -/
theorem reach_le_cubeCount_mul_side (ht : v.touched = ∅) (hs : Cubes.IsConn v.support) :
    v.reach ≤ v.cubeCount * (C.pi (k + 1) hk).side := by
  refine (min_le_right _ _).trans ?_
  rw [body_of_touched_eq_empty ht]
  exact ((C.pi (k + 1) hk).dinfDiam_unionSites_add_one_le hs).trans
    (Nat.mul_le_mul_right _ v.card_support_le)

/-- A site of the body is within `d(M)` of the centre of every cube of the polymer ([WL]
`lem:cube-set-sizes`(ii): "a point of `B(M)` is within `d(M)` of every cube of `M`"). -/
theorem dinf_centre_le_reach {z : Site C.size} (hz : z ∈ v.body) {Δ₀} (h₀ : Δ₀ ∈ v.polymer) :
    dinf z ((C.pi (k + 1) hk).centre Δ₀) ≤ v.reach := by
  have hc : (C.pi (k + 1) hk).centre Δ₀ ∈ v.body := mem_union_left _ (mem_unionSites.2 (by
    rw [cubeOf_centre]
    exact v.polymer_subset_support h₀))
  exact le_min (dinf_le_half _ _) ((dinf_le_dinfDiam hz hc).trans (Nat.le_succ _))

/-! ### The cubes and the traversals of the vertex -/

/-- Without touched members the cubes of the vertex are the enlarged support and the cubes of the
window ([WL] `lem:cube-set-sizes`(ii)). -/
theorem vertexCubes_of_touched_eq_empty [Finite κ] (ht : v.touched = ∅) (Λ : ℝ) :
    v.vertexCubes Λ =
      Cubes.enlarge v.support ∪ placeCubes (C.pi (k + 1) hk) γ (v.window Λ) := by
  simp [vertexCubes, TermConstituent.cubeSet, TermConstituent.bodyCubes, ht]

/-- Without touched members the traversals of the vertex are those of its window ([WL]
`lem:cube-set-sizes`(ii)). -/
theorem vertexTraversals_of_touched_eq_empty [Finite κ] (ht : v.touched = ∅) (Λ : ℝ) :
    v.vertexTraversals Λ = placeTraversals γ (C.L ^ (k + 1)) (v.window Λ) := by
  simp [vertexTraversals, TermConstituent.windowTraversals, TermConstituent.window, ht]

omit [DecidableEq κ] in
/-- The enlarged support has at most `81` cubes for each cube of the count ([WL]
`lem:cube-set-sizes`(ii)). -/
theorem card_enlarge_support_le : #(Cubes.enlarge v.support) ≤ 81 * v.cubeCount := by
  have := Cubes.card_enlargeIter_le_two_mul_add_one 1 v.support
  rw [Cubes.enlargeIter_one] at this
  exact this.trans (Nat.mul_le_mul_left 81 v.card_support_le)

section StepLoops

variable [Finite κ] {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  {Λ : ℝ}

/-- **The size of the window of a vertex which does not lie on one loop** ([WL]
`lem:cube-set-sizes`(ii)): its cubes are in the enlarged polymer, and its traversals are among
the at most `4 Λ M #M` which meet the polymer. -/
theorem polymerCubeSize_le_of_loopArc_eq_none
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ) (hL : 4 ≤ C.L)
    (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hl : v.loopArc = none) :
    v.polymerCubeSize Λ ≤ 81 * v.cubeCount + 4 * Λ * v.cubeCount := by
  have hM := C.M_pos
  have := Fintype.ofFinite κ
  have hMa : C.M + 2 ≤ C.L ^ 2 * C.M := by
    have h16 : 16 ≤ C.L ^ 2 := by nlinarith
    have := Nat.mul_le_mul_right C.M h16
    omega
  rw [polymerCubeSize, vertexCubes_of_touched_eq_empty ht, vertexTraversals_of_touched_eq_empty ht,
    union_eq_left.2 ((placeCubes_window_subset_enlarge_polymer ht hv hl Λ).trans
      (Cubes.enlarge_mono v.polymer_subset_support))]
  refine add_le_add (by exact_mod_cast v.card_enlarge_support_le) ?_
  rw [div_le_iff₀ (by exact_mod_cast hM)]
  cases isEmpty_or_nonempty κ
  · rw [card_eq_zero.2 (eq_empty_of_isEmpty _), Nat.cast_zero]
    positivity
  refine (Nat.cast_le.2 (card_le_card
    (placeTraversals_window_subset_biUnion_polymer ht hv hl Λ _))).trans ?_
  refine (hγ.card_biUnion_traversalsMeeting_le (C.pi_side _) hM hMa _).trans ?_
  have : (#v.polymer : ℝ) ≤ v.cubeCount := by exact_mod_cast Nat.le_add_right _ _
  calc (#v.polymer : ℝ) * (4 * Λ * C.M) ≤ v.cubeCount * (4 * Λ * C.M) := by gcongr
    _ = 4 * Λ * v.cubeCount * C.M := by ring

/-- **The size of the window of a vertex on one loop** ([WL] `lem:cube-set-sizes`(ii)): the
extended arc has length at most `8 Λ d(M)`. -/
theorem polymerCubeSize_le_of_loopArc_eq_some
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ) (hL : 4 ≤ C.L)
    (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hs : Cubes.IsConn v.support) {I} (hI : v.loopArc = some I) :
    v.polymerCubeSize Λ ≤ 33 + 81 * v.cubeCount + 80 * Λ * v.cubeCount := by
  have hside : (0 : ℝ) < (C.pi (k + 1) hk).side := Nat.cast_pos.2 (side_pos _)
  have h16 : 16 ≤ C.L ^ 2 := by nlinarith
  have hM : 2 ≤ C.M := (by omega : 2 ≤ C.L ^ 2).trans
    (Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega))
  have hlen : ((I.2.extend ⌊2 * Λ * v.reach⌋₊).len : ℝ) / (C.pi (k + 1) hk).side ≤
      8 * Λ * v.cubeCount := by
    rw [div_le_iff₀ hside]
    have he : ((I.2.extend ⌊2 * Λ * v.reach⌋₊).len : ℝ) ≤
        I.2.len + 2 * (⌊2 * Λ * v.reach⌋₊ : ℝ) := by exact_mod_cast I.2.len_extend_le _
    have hr : (v.reach : ℝ) ≤ v.cubeCount * (C.pi (k + 1) hk).side := by
      exact_mod_cast reach_le_cubeCount_mul_side ht hs
    calc _ ≤ 8 * Λ * (v.reach : ℝ) := by
          linarith [len_le_of_touched_eq_empty ht hv hγ hI,
            Nat.floor_le (by positivity : 0 ≤ 2 * Λ * v.reach)]
      _ ≤ 8 * Λ * (v.cubeCount * (C.pi (k + 1) hk).side) := by gcongr
      _ = _ := by ring
  obtain ⟨hK, hT⟩ := hγ.card_placeCubes_and_traversals_le (C.pi_side _) hM
    (Nat.mul_le_mul_right _ h16) I.1 (I.2.extend ⌊2 * Λ * v.reach⌋₊)
  have hE : (#(Cubes.enlarge v.support) : ℝ) ≤ 81 * v.cubeCount := by
    exact_mod_cast v.card_enlarge_support_le
  have hU := Nat.cast_le (α := ℝ).2 (card_union_le (Cubes.enlarge v.support)
    (placeCubes (C.pi (k + 1) hk) γ (CyclicArc.places ⟨I.1, I.2.extend ⌊2 * Λ * v.reach⌋₊⟩)))
  rw [Nat.cast_add] at hU
  rw [polymerCubeSize, vertexCubes_of_touched_eq_empty ht, vertexTraversals_of_touched_eq_empty ht,
    v.window_of_loopArc_eq_some Λ hI]
  calc _ ≤ (81 * v.cubeCount + (9 * (8 * Λ * v.cubeCount) + 32)) + (8 * Λ * v.cubeCount + 1) :=
        add_le_add (hU.trans (add_le_add hE (hK.trans (by gcongr)))) (hT.trans (by gcongr))
    _ = _ := by ring

/-- **The size of a polymer vertex without members** ([WL] `eq:polymer-cube-set` with
`𝔅(M) = ∅`): `s(v) ≤ 33 + 121 Λ (#M + ∑ N(𝒞))`. -/
theorem polymerCubeSize_le_of_touched_eq_empty
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ) (hL : 4 ≤ C.L)
    (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hs : Cubes.IsConn v.support) :
    v.polymerCubeSize Λ ≤ 33 + 121 * Λ * v.cubeCount := by
  have hQ : 2 * (v.cubeCount : ℝ) ≤ Λ * v.cubeCount := by gcongr
  cases hl : v.loopArc with
  | none => linarith [polymerCubeSize_le_of_loopArc_eq_none hγ hΛ hL ht hv hl]
  | some I => linarith [polymerCubeSize_le_of_loopArc_eq_some hγ hΛ hL ht hv hs hl]

/-! ### The distance from the polymer -/

/-- **A cube of a polymer vertex without members is within `8 Λ d(M)` of its body** ([WL]
`lem:cube-set-sizes`(ii), last paragraph), the bound of
`StepGroup.exists_near_body_of_mem_vertexCubes` without an occurrence in a term. The body need not
contain the ends of the first bond of the window, but it contains its positive base. -/
theorem exists_near_body_of_touched_eq_empty {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ a) (hΛ : 2 ≤ Λ) (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    {Δ} (hΔ : Δ ∈ v.vertexCubes Λ) :
    ∃ x ∈ (C.pi (k + 1) hk).sites Δ, ∃ z ∈ v.body, (dinf x z : ℝ) ≤ 8 * Λ * v.reach := by
  have hr : (1 : ℝ) ≤ v.reach := by exact_mod_cast v.reach_pos
  have hΛr : 2 * (v.reach : ℝ) ≤ Λ * v.reach := by gcongr
  have near (hd : Δ ∈ Cubes.enlarge v.support) :
      ∃ x ∈ (C.pi (k + 1) hk).sites Δ, ∃ z ∈ v.body, (dinf x z : ℝ) ≤ 8 * Λ * v.reach := by
    obtain ⟨Q, hQ, hQΔ⟩ := Cubes.mem_enlarge.1 hd
    obtain ⟨x, hx, z, hz, hxz⟩ :=
      (C.pi (k + 1) hk).exists_dinf_le_one_of_touch (Cubes.Near.symm hQΔ)
    have hxz' : (dinf x z : ℝ) ≤ 1 := by exact_mod_cast hxz
    exact ⟨x, hx, z, mem_union_left _ (mem_unionSites.2 ((mem_sites.1 hz).symm ▸ hQ)),
      by linarith⟩
  rw [vertexCubes_of_touched_eq_empty ht] at hΔ
  rcases mem_union.1 hΔ with hd | hd
  · exact near hd
  cases hl : v.loopArc with
  | none =>
    exact near (Cubes.enlarge_mono v.polymer_subset_support
      (placeCubes_window_subset_enlarge_polymer ht hv hl Λ hd))
  | some I =>
    rw [v.window_of_loopArc_eq_some Λ hl] at hd
    obtain ⟨x, hx, y, hy, hxy⟩ := hγ.exists_dinf_le_start_of_mem_window _ I.1 I.2 _ hd
    have hbase := cubeOf_posCoord_mem_polymer ht hv (start_mem_of_loopArc_eq_some hl)
    refine ⟨x, hx, _, mem_union_left _ (mem_unionSites.2 (v.polymer_subset_support hbase)), ?_⟩
    have hxz : (dinf x ((γ I.1).get I.2.start).posCoord.2 : ℝ) ≤
        I.2.len + ⌊2 * Λ * v.reach⌋₊ + 1 := by
      exact_mod_cast (dinf_triangle x y _).trans
        (add_le_add hxy (Bond.dinf_posCoord_le_one_of_mem_ends _ hy))
    linarith [len_le_of_touched_eq_empty ht hv hγ hl,
      Nat.floor_le (by positivity : 0 ≤ 2 * Λ * v.reach)]

/-- **Every cube of a polymer vertex without members is within `9 Λ d̂(v)` of every cube of its
polymer** ([WL] `lem:cube-set-sizes`(ii)), on cube indices with the loss of one cube width, as
`eq:root-reduction` uses it. -/
theorem dinf_sub_one_le_of_touched_eq_empty {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ a) (hΛ : 2 ≤ Λ) (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hs : Cubes.IsConn v.support) {Δ Δ₀} (hΔ : Δ ∈ v.vertexCubes Λ) (h₀ : Δ₀ ∈ v.polymer) :
    max ((dinf Δ Δ₀ : ℝ) - 1) 0 ≤ 9 * Λ * v.cubeCount := by
  obtain ⟨x, hx, z, hz, hxz⟩ := exists_near_body_of_touched_eq_empty hγ hΛ ht hv hΔ
  refine dinf_sub_one_le_of_mem_sites _ hx (centre_mem_sites Δ₀) ?_
  have hr : (v.reach : ℝ) ≤ v.cubeCount * (C.pi (k + 1) hk).side := by
    exact_mod_cast reach_le_cubeCount_mul_side ht hs
  have hΛr : 2 * (v.reach : ℝ) ≤ Λ * v.reach := by gcongr
  have hxc : (dinf x ((C.pi (k + 1) hk).centre Δ₀) : ℝ) ≤ dinf x z + v.reach := by
    exact_mod_cast (dinf_triangle x z _).trans (Nat.add_le_add_left (dinf_centre_le_reach hz h₀) _)
  calc _ ≤ 9 * Λ * (v.reach : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) v.reach]
    _ ≤ 9 * Λ * (v.cubeCount * (C.pi (k + 1) hk).side) := by gcongr
    _ = _ := by ring

end StepLoops

/-- **The size and the distances of the window of a polymer vertex without members** ([WL]
`lem:cube-set-sizes`(ii), for the count of `prop:rooted-sums`(iv)). Let `v` touch no member, with
its components in its connected polymer, and let each retained cluster have a connected support
and be incompatible with the polymer. Then `s(v) ≤ 33 + 121 Λ d̂(v)`, and every cube of `v` is
within `9 Λ d̂(v)` cube widths, up to one, of every cube of the polymer, where `d̂(v)` is the
number `v.cubeCount` of the cubes of the polymer and its clusters, with multiplicities. The bounds
hold for any such `v`, whether or not it occurs in a term of the step. -/
theorem window_bounds_of_touched_eq_empty [Finite κ] {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ}
    (v : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h))
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L) (ht : v.touched = ∅)
    (hv : v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer)
    (hM : Cubes.IsConn v.polymer)
    (hΓ : ∀ Γ ∈ v.clusters, Cubes.IsConn Γ.sup ∧ Cubes.ClusterNotSim Γ v.polymer) :
    v.polymerCubeSize Λ ≤ 33 + 121 * Λ * v.cubeCount ∧
    ∀ Δ ∈ v.vertexCubes Λ, ∀ Δ₀ ∈ v.polymer,
      max ((dinf Δ Δ₀ : ℝ) - 1) 0 ≤ 9 * Λ * v.cubeCount :=
  have hs := isConn_support hM hΓ
  have hL4 : 4 ≤ C.L := by exact_mod_cast (show (4 : ℝ) ≤ C.L by linarith)
  ⟨polymerCubeSize_le_of_touched_eq_empty hγ hΛ hL4 ht hv hs,
    fun _ hΔ _ h₀ ↦ dinf_sub_one_le_of_touched_eq_empty hγ hΛ ht hv hs hΔ h₀⟩

end MarkedConstituent

end CoreLean.WilsonLoop
