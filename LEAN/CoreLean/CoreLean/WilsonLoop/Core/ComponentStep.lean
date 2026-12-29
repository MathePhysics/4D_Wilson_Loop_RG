module

public import CoreLean.WilsonLoop.Core.CoarseCubes
public import CoreLean.WilsonLoop.Core.ComponentSizes
public import CoreLean.WilsonLoop.Core.GridCounts
public import CoreLean.WilsonLoop.Core.ParentGrid
public import CoreLean.WilsonLoop.Core.ShortBox
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# The ten-layer step on a union of cubes

## Main definitions

`CubeGrid.componentStep g G Z` is the enlargement by ten layers of the cubes of `G`
meeting `Z`, for the two nested grids `g` and `G`.

## Main statements

* The step preserves touch connectivity, adds points within eleven coarse sides
  and adds at most twenty-two coarse sides to the length of a containing cube.
* Its box count is at most sixteen times the old count. At an ordinary step it is at
  most a quarter of the old count plus one.

## Implementation notes

We use the fine grid to describe both unions on the same real torus. In these units
the ratio of sides is the side of `parentGrid`. For the ordinary step we pack separated
cubes in the original union. If there are two or more, each accounts for at least four
distinct covering boxes, by the intermediate value theorem along a chain of touching cubes.

## References

Core, `def:component-sizes`(ii)–(iii), `lem:component-sizes`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Blocks

namespace Cubes

variable {m : ℕ} [NeZero m] {Z : Finset (Fin 4 → ZMod m)}

/-- Touching cubes of the union are joined in the induced graph, including in the case
of equality (Core, `def:component-weight`(ii)). -/
private theorem reachableIn_of_touch {x y : Fin 4 → ZMod m} (hx : x ∈ Z) (hy : y ∈ Z)
    (hxy : Touch x y) : (touchGraph m).ReachableIn (Z : Set _) x y := by
  rcases eq_or_ne x y with rfl | h
  · exact .rfl
  · exact (touchGraph_adj.2 ⟨h, hxy⟩).reachableIn hx hy

/-- Adding layers preserves connectivity through touching cubes (Core,
`lem:component-sizes`(iii)). -/
theorem IsTouchConn.enlargeIter (hZ : IsTouchConn Z) (k : ℕ) :
    IsTouchConn (Cubes.enlargeIter k Z) := by
  induction k with
  | zero => exact hZ
  | succ k ih =>
    rw [enlargeIter_succ]
    have hs := subset_enlarge (Cubes.enlargeIter k Z)
    refine SimpleGraph.connected_induce_iff_reachableIn.2
      ⟨coe_nonempty.2 (ih.nonempty.mono hs), fun x hx y hy ↦ ?_⟩
    obtain ⟨u, hu, hux⟩ := mem_enlarge.1 hx
    obtain ⟨v, hv, hvy⟩ := mem_enlarge.1 hy
    have huv := (SimpleGraph.connected_induce_iff_reachableIn.1 ih).2 u hu v hv
    exact (reachableIn_of_touch hx (hs hu) hux.symm).trans
      ((huv.mono le_rfl hs).trans (reachableIn_of_touch (hs hv) hy hvy))

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {X : Finset g.Idx}

/-- Taking parents preserves touch connectivity (Core, `lem:component-sizes`(iii)).
Consecutive parents may coincide. -/
theorem IsTouchConn.cover (h : g.side ∣ G.side) (hX : IsTouchConn X) :
    IsTouchConn (CubeGrid.cover g G X) := by
  obtain ⟨c, hc⟩ := hX.nonempty
  have hp : ∀ {x}, x ∈ X → parent g G x ∈ CubeGrid.cover g G X :=
    fun hx ↦ mem_cover.2 ⟨_, hx, rfl⟩
  refine SimpleGraph.connected_induce_iff_reachableIn.2 ⟨⟨_, hp hc⟩, fun a ha b hb ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_cover.1 ha
  obtain ⟨y, hy, rfl⟩ := mem_cover.1 hb
  have hxy := (SimpleGraph.connected_induce_iff_reachableIn.1 hX).2 x hx y hy
  clear hy hb
  induction hxy with
  | refl => exact .rfl
  | tail _ huv ih =>
    exact ih.trans (reachableIn_of_touch (hp huv.2.1) (hp huv.2.2)
      (CubeGrid.Touch.parent h (touchGraph_adj.1 huv.1).2))

/-- **The step preserves connectivity** (Core, `lem:component-sizes`(iii)). The meeting
cubes are the parents of the one-layer enlargement on the fine grid. -/
theorem IsTouchConn.componentStep (h : g.side ∣ G.side) (hX : IsTouchConn X) :
    IsTouchConn (CubeGrid.componentStep g G X) :=
  ((hX.enlargeIter 1).cover h).enlargeIter 10

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Z : Finset g.Idx}

/-- The step on the empty union is empty (Core, `def:component-sizes`(iii)). -/
@[simp] theorem componentStep_empty (g G : CubeGrid n) : componentStep g G ∅ = ∅ := by
  ext x
  simp [componentStep, meet_empty]

/-- **The step refined to the fine grid** (Core, `lem:component-sizes`(iii)). In the
meeting coarse cube there are at most `t - 1` fine steps to a fine cube touching `Z`.
Together with that contact and ten coarse layers this gives exactly `11t`. -/
theorem refine_componentStep_subset (h : g.side ∣ G.side) (Z : Finset g.Idx) :
    refine g G (componentStep g G Z) ⊆ enlargeIter (11 * (G.side / g.side)) Z := by
  intro x hx
  obtain ⟨Q, hQ, hQx⟩ := mem_enlargeIter.1 (mem_refine.1 hx)
  obtain ⟨q, rfl, z, hz, hzq⟩ := mem_meet.1 hQ
  obtain ⟨y, hy, hxy⟩ := (parentGrid h).exists_cubeOf_eq_dinf_le (x := x) hQx.symm
  have hyq := dinf_le_side_sub_one (g := parentGrid h) (y := q) hy
  have ht := (parentGrid h).side_pos
  refine mem_enlargeIter.2 ⟨z, hz, Cubes.Near.symm ?_⟩
  change dinf x z ≤ 11 * (parentGrid h).side
  have hqz : dinf q z ≤ 1 := hzq.symm
  have := dinf_triangle x y q
  have := dinf_triangle x q z
  omega

/-- **Every point is within eleven coarse sides of the original union** (Core,
`lem:component-sizes`(iii)). Both closed unions are represented on the real torus of
period `s * g.num`, where `s` is the fine side. Since the grids are nested, each coarse
cube is the union of its closed fine cubes, so refinement represents exactly the same
set of points. A point is translated to the same relative position in a nearby fine
cube of `Z`. -/
theorem exists_dist_le_of_mem_componentStep (h : g.side ∣ G.side) {s : ℝ} (hs : 0 < s)
    {x : Torus s g.num} (hx : x ∈ cubes s g.num (refine g G (componentStep g G Z))) :
    ∃ y ∈ cubes s g.num Z, dist x y ≤ 11 * (s * (G.side / g.side : ℕ)) := by
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨z, hz, hzc⟩ := mem_enlargeIter.1 (refine_componentStep_subset h Z hc)
  let v := x - CoreLean.centre s g.num c
  have he : v + CoreLean.centre s g.num c = x := sub_add_cancel _ _
  refine ⟨v + CoreLean.centre s g.num z, Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩, ?_⟩
  · rw [cube, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    rwa [cube, Metric.mem_closedBall, dist_eq_norm] at hxc
  · rw [← he, dist_add_left]
    refine (dist_pi_le_iff (by positivity)).2 fun μ ↦ ?_
    rw [dist_centre_apply hs]
    calc
      _ ≤ s * ((11 * (G.side / g.side) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast near_iff'.1 hzc μ) hs.le
      _ = _ := by push_cast; ring

/-- **Side of a containing cube** (Core, `lem:component-sizes`(iii)). The largest integer
number of coarse sides allowed by `a s_j + 22 s_{j+1}` is `a / t + 22`. Arcs are cyclic,
so this containment also holds when the bound reaches or exceeds the period. -/
theorem isSmall_componentStep (h : g.side ∣ G.side) {a : ℕ} (hZ : IsSmall a Z) :
    IsSmall (a / (G.side / g.side) + 22) (componentStep g G Z) := by
  obtain ⟨b, hb⟩ := isSmall_iff_exists_subset_box.1 hZ
  let K := box b fun _ ↦ a
  have hs : componentStep g G Z ⊆ componentStep g G K :=
    enlargeIter_mono (meet_mono hb) _
  have hK : IsSmall a K := isSmall_iff_exists_subset_box.2 ⟨b, Subset.rfl⟩
  obtain ⟨d, hd⟩ := hK.exists_enlargeIter_subset_box (11 * (G.side / g.side))
  obtain ⟨c, l, he⟩ := ((isBox_box b (fun _ ↦ a)).meet h).enlargeIter 10
  change componentStep g G K = box c l at he
  rw [he] at hs
  rcases (box c l).eq_empty_or_nonempty with hempty | hne
  · rw [hempty] at hs
    exact isSmall_iff_exists_subset_box.2 ⟨0, hs.trans (empty_subset _)⟩
  -- The box of parents, written in fine indices, is in the 11t-enlargement of K.
  let t := G.side / g.side
  obtain ⟨e, he'⟩ := exists_unionSites_box_eq (g := parentGrid h) c l
  have hf : (parentGrid h).unionSites (box c l) ⊆ box d fun _ ↦ a + 2 * (11 * t) := by
    intro x hx
    apply hd
    apply refine_componentStep_subset h
    rw [mem_refine, he]
    exact mem_unionSites.1 hx
  have hn := unionSites_nonempty.2 (show (box c l : Finset (parentGrid h).Idx).Nonempty from hne)
  rw [he'] at hf hn
  intro μ
  have hc := card_le_card (arc_subset_of_box_subset hn hf μ)
  rw [card_arc, card_arc] at hc
  have hlen : arcLen (Cubes.proj (componentStep g G Z) μ) ≤ G.num :=
    arcLen_le (a := 0) (by rw [arc_full]; exact subset_univ _)
  have ht : 0 < t := (odd_div_side h).pos
  have hmul : arcLen (Cubes.proj (componentStep g G Z) μ) * t ≤ a + 22 * t := by
    rw [mul_comm, show 22 * t = 2 * (11 * t) by ring]
    refine le_trans (b := min (t * l μ) g.num) (le_min ?_ ?_) (hc.trans (min_le_left _ _))
    · exact Nat.mul_le_mul_left _ (arcLen_proj_le hs μ)
    · exact (Nat.mul_le_mul_left t hlen).trans_eq (div_side_mul_num h)
  have := (Nat.le_div_iff_mul_le ht).2 hmul
  rwa [Nat.add_mul_div_right _ _ ht] at this

/-- Bound the cost of the step by covering each member of a family separately
(Core, `lem:component-sizes`(iii)). -/
private theorem boxCount_componentStep_le_of_cover {ι : Type*} (I : Finset ι)
    (U : ι → Finset g.Idx) (hZ : ∀ z ∈ Z, ∃ i ∈ I, z ∈ U i) {r : ℕ}
    (hU : ∀ i ∈ I, boxCount (componentStep g G (U i)) ≤ r) :
    boxCount (componentStep g G Z) ≤ r * #I := by
  choose A hA hc using fun i ↦ exists_boxCover (componentStep g G (U i))
  refine le_trans (b := #(I.biUnion A)) (boxCount_le_of_cover ?_) ?_
  · intro x hx
    obtain ⟨Q, hQ, hQx⟩ := mem_enlargeIter.1 hx
    obtain ⟨q, hq, z, hz, hzq⟩ := mem_meet.1 hQ
    obtain ⟨i, hi, hu⟩ := hZ z hz
    obtain ⟨a, ha, hxa⟩ := hc i x (mem_enlargeIter.2
      ⟨Q, mem_meet.2 ⟨q, hq, z, hu, hzq⟩, hQx⟩)
    exact ⟨a, mem_biUnion.2 ⟨i, hi, ha⟩, hxa⟩
  · calc
      _ ≤ ∑ i ∈ I, #(A i) := card_biUnion_le
      _ ≤ ∑ _ ∈ I, r := sum_le_sum fun i hi ↦ (hA i).trans_le (hU i hi)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The rare-step bound** (Core, `lem:component-sizes`(iii)). Each aligned covering
box contributes at most sixteen boxes, since its image fits in a cube of side at most
72. This holds for every nested pair, in particular the equal sides of a rare step. -/
theorem boxCount_componentStep_le (h : g.side ∣ G.side) (Z : Finset g.Idx) :
    boxCount (componentStep g G Z) ≤ 16 * boxCount Z := by
  obtain ⟨A, hA, hc⟩ := exists_boxCover Z
  rw [← hA]
  refine boxCount_componentStep_le_of_cover A (fun a ↦ box a fun _ ↦ 50) hc fun a _ ↦ ?_
  have hs : IsSmall 50 (box a fun _ ↦ 50) := isSmall_iff_exists_subset_box.2 ⟨a, Subset.rfl⟩
  apply IsSmall.boxCount_le
  exact fun μ ↦ (isSmall_componentStep h hs μ).trans
    (by have := Nat.div_le_self 50 (G.side / g.side); omega)

end CubeGrid

namespace Cubes

variable {m : ℕ} [NeZero m] {Z S : Finset (Fin 4 → ZMod m)}

/-- **Four separate boxes near each selected cube** (Core, `lem:component-sizes`(iii)).
Follow a chain to a second selected cube. At distances
0, 50, 100 and 150 the chain must use different aligned boxes. A box used this way
cannot serve a second selected cube, since `150 + 49 + 150 < 350`. -/
private theorem IsTouchConn.four_mul_card_le_boxCount (hZ : IsTouchConn Z) (hS : S ⊆ Z)
    (hsep : (S : Set (Fin 4 → ZMod m)).Pairwise fun x y ↦ ¬Near 350 x y) (hcard : 1 < #S) :
    4 * #S ≤ boxCount Z := by
  classical
  obtain ⟨B, hB, hc⟩ := exists_boxCover Z
  let A := fun x ↦ B.filter fun b ↦ ∃ z ∈ Z, Near 150 x z ∧ z ∈ box b fun _ ↦ 50
  have hd : (S : Set (Fin 4 → ZMod m)).PairwiseDisjoint A := by
    intro x hx y hy hne
    apply disjoint_left.2
    intro b hxb hyb
    obtain ⟨z, _, hxz, hz⟩ := (mem_filter.1 hxb).2
    obtain ⟨w, _, hyw, hw⟩ := (mem_filter.1 hyb).2
    have hzw : Near 49 z w := near_of_mem_box (fun _ ↦ le_rfl) hz hw
    exact hsep hx hy hne (((hxz.trans hzw).trans hyw.symm).mono (by norm_num))
  have hA : ∀ x ∈ S, 4 ≤ #(A x) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne hcard x
    have hxy : 350 < dinf x y := lt_of_not_ge (hsep hx hy hyx.symm)
    have hit (i : Fin 4) : ∃ z ∈ Z, dinf x z = 50 * i.val := by
      exact SimpleGraph.exists_mem_eq_of_preconnected_induce (f := dinf x) hZ.preconnected
        (fun _ _ _ _ h ↦ dinf_le_add_one_of_touchGraph_adj h)
        (hS hx) (hS hy) (by simp) (by omega)
    choose z hz he using hit
    choose b hb hbz using fun i ↦ hc (z i) (hz i)
    refine le_trans (b := #(univ : Finset (Fin 4))) (by simp) ?_
    refine card_le_card_of_injOn b (fun i _ ↦ mem_filter.2
      ⟨hb i, z i, hz i, (he i).trans_le (by omega), hbz i⟩) ?_
    intro i _ j _ hij
    have h : Near 49 (z i) (z j) := near_of_mem_box (fun _ ↦ le_rfl)
      (hbz i) (by rw [hij]; exact hbz j)
    have hij' := (dinf_triangle x (z i) (z j)).trans (Nat.add_le_add_left h _)
    have hji' := (dinf_triangle x (z j) (z i)).trans (Nat.add_le_add_left h.symm _)
    rw [he, he] at hij' hji'
    exact Fin.ext (by omega)
  calc
    4 * #S = ∑ _ ∈ S, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, #(A x) := sum_le_sum hA
    _ = #(S.biUnion A) := (card_biUnion hd).symm
    _ ≤ #B := card_le_card (biUnion_subset.2 fun _ _ ↦ filter_subset _ _)
    _ = _ := hB

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Z : Finset g.Idx}

/-- **Contraction of the box count** (Core, `lem:component-sizes`(iii)). A maximal
350-separated family covers by radius-350 neighbourhoods. Each fits in side 701 and its
step fits in a single coarse box since `⌊701 / 28⌋ + 22 ≤ 50`. The additive term
allows for the case of a single selected cube. -/
theorem four_mul_boxCount_componentStep_le (h : g.side ∣ G.side)
    (ht : 28 ≤ G.side / g.side) (hZ : IsTouchConn Z) :
    4 * boxCount (componentStep g G Z) ≤ boxCount Z + 4 := by
  obtain ⟨S, hs, hsep, hcov⟩ := exists_subset_pairwise_not_near_subset_enlargeIter Z 350
  let U := fun c : g.Idx ↦ enlargeIter 350 {c}
  have hu : ∀ z ∈ Z, ∃ c ∈ S, z ∈ U c := by
    intro z hz
    obtain ⟨c, hc, hcz⟩ := mem_enlargeIter.1 (hcov hz)
    exact ⟨c, hc, mem_enlargeIter.2 ⟨c, mem_singleton_self _, hcz⟩⟩
  have hstep : boxCount (componentStep g G Z) ≤ 1 * #S := by
    apply boxCount_componentStep_le_of_cover S U hu
    intro c _
    have hsingle : IsSmall 1 {c} := isSmall_iff_exists_subset_box.2
      ⟨c, (box_one c).symm.subset⟩
    have hU : IsSmall 701 (U c) :=
      isSmall_iff_exists_subset_box.2 (hsingle.exists_enlargeIter_subset_box 350)
    have hdiv : 701 / (G.side / g.side) < 29 :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hsmall : IsSmall 50 (componentStep g G (U c)) :=
      fun μ ↦ (isSmall_componentStep h hU μ).trans (by omega)
    obtain ⟨a, ha⟩ := isSmall_iff_exists_subset_box.1 hsmall
    exact (boxCount_le_of_cover (A := {a}) (fun z hz ↦
      ⟨a, mem_singleton_self _, ha hz⟩)).trans_eq (card_singleton _)
  rcases Nat.lt_or_ge 1 #S with hcard | hcard
  · have := hZ.four_mul_card_le_boxCount hs hsep hcard
    omega
  · omega

end CubeGrid

/-- **Ordinary step from order `j`**, including the last step into `k` (Core,
`lem:component-sizes`(iii)). Multiplying by four keeps the exact inequality. -/
theorem CubeSystem.four_mul_boxCount_componentStep_le_of_ordinary {C : CubeSystem}
    {j : ℕ} (hj : j + 1 ≤ C.k) (hL : 28 ≤ C.L) (ho : ¬ C.IsRareStep j)
    {Z : Finset (C.r j (by omega)).Idx} (hZ : IsTouchConn Z) :
    4 * boxCount (componentStep (C.r j (by omega)) (C.r (j + 1) hj) Z) ≤ boxCount Z + 4 := by
  refine four_mul_boxCount_componentStep_le (C.r_side_dvd_r_of_le (Nat.le_succ j) hj) ?_ hZ
  have he : (C.r (j + 1) hj).side = (C.r j (by omega)).side * C.L := by
    have hs := C.rSide_succ_of_not_isRareStep hj ho
    rw [C.rSide_eq hj, C.rSide_eq (Nat.le_of_succ_le hj), ← mul_assoc, mul_comm (C.L : ℝ)] at hs
    exact_mod_cast mul_right_cancel₀ (C.spacing_pos 0).ne' hs
  rwa [he, Nat.mul_div_cancel_left _ (C.r j (by omega)).side_pos]

/-- **Rare step from order `j`** (Core, `lem:component-sizes`(iii)). The sides agree,
so the nested-grid estimate applies without any connectivity hypothesis. -/
theorem CubeSystem.boxCount_componentStep_le_of_rare {C : CubeSystem}
    {j : ℕ} (hj : j + 1 ≤ C.k) (hr : C.IsRareStep j) (Z : Finset (C.r j (by omega)).Idx) :
    boxCount (componentStep (C.r j (by omega)) (C.r (j + 1) hj) Z) ≤ 16 * boxCount Z := by
  refine boxCount_componentStep_le (dvd_of_eq ?_) Z
  have hs := C.rSide_succ_of_isRareStep hj hr
  rw [C.rSide_eq hj, C.rSide_eq (Nat.le_of_succ_le hj)] at hs
  exact_mod_cast mul_right_cancel₀ (C.spacing_pos 0).ne' hs.symm

end CoreLean.WilsonLoop
