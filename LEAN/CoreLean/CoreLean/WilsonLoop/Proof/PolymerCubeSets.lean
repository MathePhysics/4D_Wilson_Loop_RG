module

public import CoreLean.WilsonLoop.Proof.ArcWindow
public import CoreLean.WilsonLoop.Proof.SiteDiameter
public import CoreLean.WilsonLoop.Proof.StepGroup

/-!
# Polymer vertices and their cube sets — [WL] `lem:cube-set-sizes`(ii)

## Main definitions

`Cubes.clusterCubeCount` counts cubes with multiplicity inside a cluster.
`MarkedConstituent.clusters` forgets which links carried a cluster. The reach
`reachHat` uses `cubeCount` and the sizes of the tagged groups. The number
`polymerCubeSize` counts `vertexCubes` and `vertexTraversals`, including the windows
of the touched members and counting overlaps once.

## Main statements

`reach_le_reachHat` bounds the diameter and `exists_dinf_le_of_mem_vertexCubes`
bounds the distance from any vertex cube to any polymer cube.
`polymerCubeSize_le` bounds the size of a marked vertex in terms of the number of
polymer and cluster cubes and the sizes of its members.

## Implementation notes

Lengths are in fine units. Thus a coarse cube has side `M L^(k+1)`.
In `reachHat` the distances are divided by this side.

## References

[WL] `sec:count`, `eq:polymer-reach`, `eq:polymer-cube-set`.
-/

@[expose] public section

open Finset
noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace Cubes

open _root_.CoreLean.PolymerGrid

variable {m : ℕ}

/-- Total cube count `N(Γ)` with multiplicities ([WL] `eq:polymer-reach`). -/
def clusterCubeCount (Γ : Multiset (Finset (Cube m))) : ℕ := (Γ.map card).sum

/-- Real-valued `N(Γ)` in [WL] `eq:vertex-constants`. -/
def clusterVolume (Γ : Multiset (Finset (Cube m))) : ℝ := clusterCubeCount Γ

/-- The volume in [WL] `eq:vertex-constants` is nonnegative. -/
theorem clusterVolume_nonneg (Γ : Multiset (Finset (Cube m))) : 0 ≤ clusterVolume Γ :=
  Nat.cast_nonneg _

end Cubes

open CubeGrid Blocks

/-- A cube in a touched member's set lies near its body, before charging that
member to the polymer ([WL] `lem:cube-set-sizes`(ii)). -/
private theorem TermGroup.exists_near_body_of_mem_cubeSet [Finite κ] (W : TermGroup C γ hk)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ a) (g : CubeGrid C.size)
    {Δ} (hd : Δ ∈ W.cubeSet g Λ) :
    ∃ x ∈ g.sites Δ, ∃ y ∈ W.body, (Blocks.dinf x y : ℝ) ≤ 2 * Λ * W.reach := by
  have := W.2.nonempty_index
  have hΛ := hγ.two_le
  by_cases hb : Δ ∈ g.meeting W.body
  · obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hb
    exact ⟨x, mem_sites_cubeOf x, x, hx, by rw [dinf_self, Nat.cast_zero]; positivity⟩
  have hw := (mem_union.1 hd).resolve_left hb
  by_cases hW : W.2.IsCross
  · rw [window, windowPlaces_of_isCross W hW] at hw
    obtain ⟨q, hq, hΔ⟩ := mem_biUnion.1 hw
    exact (hb (W.2.bondCubes_subset_meeting_dependenceSet g hq _ hΔ)).elim
  obtain ⟨I, hI⟩ := W.2.exists_intervals_eq_singleton hW
  have hi : I ∈ W.2.intervals := hI ▸ mem_singleton_self I
  rw [window, windowPlaces_of_intervals_eq_singleton W hW hI] at hw
  obtain ⟨p, hp, x, hx, y, hy, hxy⟩ :=
    hγ.exists_dinf_le_of_mem_placeCubes_extend g I.1 (W.2.len_pos I hi) _ hw
  have hp' : (⟨I.1, p⟩ : Σ c, Fin (γ c).length) ∈ W.2.places :=
    W.2.places_subset_of_mem hi (CyclicArc.mem_places_mk.2 hp)
  exact ⟨x, hx, y, W.2.ends_subset_dependenceSet hp' _ hy,
    (Nat.cast_le.mpr hxy).trans (Nat.floor_le (by positivity))⟩

namespace MarkedConstituent

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- Distinct clusters of the links and vacuum occurrences ([WL] `eq:bodies`). -/
def clusters : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) :=
  M.links.image Prod.snd ∪ M.vacuum

omit [DecidableEq κ] in
variable {M} in
/-- **A retained cluster is incompatible with its carrier** ([WL] `eq:link-factor`,
`eq:vacuum-occurrences`): the cluster of a link is incompatible with every member of its set `T`,
which contains the carrier, and a vacuum occurrence is incompatible with the carrier. -/
theorem CarriesValidly.clusterNotSim (h : M.CarriesValidly)
    {Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)} (hΓ : Γ ∈ M.clusters) :
    Cubes.ClusterNotSim Γ M.polymer := by
  rcases mem_union.1 hΓ with hΓl | hv
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hΓl
    exact h.notSim_of_mem_links l hl _ (h.polymer_mem_of_mem_links l hl)
  · exact h.notSim_of_mem_vacuum Γ hv

/-- Cube count of the polymer and its clusters, with multiplicities inside each cluster
([WL] `eq:polymer-reach`). -/
def cubeCount : ℕ :=
  #M.polymer + ∑ Γ ∈ M.clusters, Cubes.clusterCubeCount Γ

/-- The reach in coarse cube widths ([WL] `eq:polymer-reach`). -/
def reachHat (u : ℝ) : ℝ :=
  M.cubeCount + ∑ W ∈ M.touched, (u * W.2.size + 1) / C.L

omit [DecidableEq κ] in
/-- Count the distinct support cubes by the cluster counts with multiplicity
([WL] `eq:polymer-reach`). -/
theorem card_support_le : #M.support ≤ M.cubeCount := by
  have he : M.support = M.polymer ∪ M.clusters.biUnion Multiset.sup := by
    rw [← sup_eq_biUnion, clusters, sup_union, sup_image]
    exact union_assoc _ _ _
  rw [he]
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
  refine sum_le_sum fun Γ _ ↦ ?_
  let V := Γ.bind Finset.val
  have hs : Γ.sup ⊆ V.toFinset := Multiset.sup_le.2 fun Z hz x hx ↦
    Multiset.mem_toFinset.2 (Multiset.mem_bind.2 ⟨Z, hz, hx⟩)
  exact (card_le_card hs).trans (V.toFinset_card_le.trans
    (Multiset.card_bind Γ Finset.val).le)

/-- The cell width of the polymer is at least one even when capped at
half the period ([WL] `eq:bodies`). -/
theorem reach_pos : 0 < M.reach := by
  have hs := C.four_mul_pow_lt_size (Nat.zero_le _)
  rw [pow_zero] at hs
  exact lt_min (by omega : 0 < C.size / 2) (Nat.succ_pos _)

variable {M}

/-- If the initial sites of the occupied bonds are within `d(M)` of each other, the shortest arc
around these bonds has length at most `4 Λ d(M)` ([WL] `lem:arcs-around-set`). -/
theorem len_le_of_forall_dinf_site_le_reach
    (hd : ∀ p ∈ M.occupied, ∀ q ∈ M.occupied,
      Blocks.dinf ((γ p.1).get p.2).site ((γ q.1).get q.2).site ≤ M.reach)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ a) {I} (hI : M.loopArc = some I) :
    (I.2.len : ℝ) ≤ 4 * Λ * M.reach := by
  let J : CyclicArc (γ I.1).length := ⟨I.2.start, 1, I.2.start.pos⟩
  have hsub : M.occupied ⊆
      ↑(CyclicArc.places (P := fun c ↦ (γ c).length) ⟨I.1, J.extend ⌊Λ * M.reach⌋₊⟩) := by
    rintro ⟨c, q⟩ hq
    have he : c = I.1 := CyclicArc.fst_eq_of_mem_places
      (CyclicArc.subset_places_of_loopHull_eq_some hI hq)
    subst c
    exact CyclicArc.mem_places_mk.2 (hγ.mem_positions_extend_of_dinf_le I.1
      (A := J) Nat.one_pos (hd _ (start_mem_of_loopArc_eq_some hI) _ hq))
  have hlen : (I.2.len : ℝ) ≤ 1 + 2 * (⌊Λ * M.reach⌋₊ : ℝ) := by
    exact_mod_cast (MarkedConstituent.len_le_of_loopArc_eq_some hI hsub).trans (J.len_extend_le _)
  have hΛ := (hγ.chordArcLE I.1).1
  have hr : (1 : ℝ) ≤ M.reach := by exact_mod_cast M.reach_pos
  nlinarith [Nat.floor_le (by positivity : 0 ≤ Λ * M.reach)]

/-- The shortest arc around the occupied bonds has length at most `4 Λ d(M)`
([WL] `lem:arcs-around-set`, `lem:cube-set-sizes`(ii)). -/
theorem IsMarked.len_le_of_loopArc_eq_some (h : M.IsMarked TermGroup.body)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ a) {I} (hI : M.loopArc = some I) :
    (I.2.len : ℝ) ≤ 4 * Λ * M.reach :=
  len_le_of_forall_dinf_site_le_reach (fun _ hp _ hq ↦ le_min (dinf_le_half _ _)
    ((dinf_le_dinfDiam (h.ends_subset_body hp (mem_insert_self _ _))
      (h.ends_subset_body hq (mem_insert_self _ _))).trans (Nat.le_succ _))) hγ hI

variable (M)

variable [Finite κ]

/-- The cube set of a polymer vertex ([WL] `lem:cube-set-sizes`(ii)). -/
def vertexCubes (Λ : ℝ) : Finset (C.pi (k + 1) hk').Idx :=
  TermConstituent.cubeSet Λ (.inr M) ∪
    M.touched.biUnion fun W ↦ W.cubeSet (C.pi (k + 1) hk') Λ

/-- The traversals of a polymer vertex ([WL] `lem:cube-set-sizes`(ii)). -/
def vertexTraversals (Λ : ℝ) : Finset (κ × ℕ) :=
  TermConstituent.windowTraversals Λ (.inr M) ∪
    M.touched.biUnion fun W ↦ W.windowTraversals (C.L ^ (k + 1)) Λ

/-- The number `s(v)` of a polymer vertex ([WL] `eq:polymer-cube-set`). -/
def polymerCubeSize (Λ : ℝ) : ℝ :=
  #(M.vertexCubes Λ) + #(M.vertexTraversals Λ) / C.M

variable {M}

/-- Outside member windows, a polymer across loops uses only its own cubes,
both for the bond ends and for the traversals ([WL] `lem:cube-set-sizes`(ii)). -/
private theorem IsMarked.window_sdiff_subset (h : M.IsMarked TermGroup.body)
    {Λ : ℝ} (hi : M.loopArc = none) :
    placeCubes (C.pi (k + 1) hk') γ
      (M.window Λ \ M.touched.biUnion (fun W ↦ W.window Λ)) ⊆ M.polymer := by
  refine biUnion_subset_iff_forall_subset.2 fun p hp ↦ ?_
  obtain ⟨hp, hn⟩ := mem_sdiff.1 hp
  have ho : p ∈ M.occupied := M.window_of_loopArc_eq_none Λ hi ▸ mem_coe.2 hp
  rcases ho with ⟨Y, hY, hb⟩ | ho
  · exact h.bondCubes_subset_polymer hY hb
  obtain ⟨W, hw, hp'⟩ := Set.mem_iUnion₂.1 ho
  exact (hn (mem_biUnion.2 ⟨W, hw, W.places_subset_windowPlaces _ hp'⟩)).elim

/-- A cube counted outside the members is charged to the enlarged support
or to a bond outside the members' windows ([WL] `lem:cube-set-sizes`(ii)). -/
private theorem vertexCubes_sdiff_subset (Λ : ℝ) :
    M.vertexCubes Λ \ M.touched.biUnion (fun W ↦ W.cubeSet (C.pi (k + 1) hk') Λ) ⊆
      Cubes.enlarge M.support ∪ placeCubes (C.pi (k + 1) hk') γ
        (M.window Λ \ M.touched.biUnion (fun W ↦ W.window Λ)) := by
  intro Δ hd
  obtain ⟨hd, hn⟩ := mem_sdiff.1 hd
  rcases mem_union.1 ((mem_union.1 hd).resolve_right hn) with hb | hw
  · rcases mem_union.1 hb with hs | hb
    · exact mem_union_left _ hs
    obtain ⟨W, hW, hΔ⟩ := mem_biUnion.1 hb
    exact (hn (mem_biUnion.2 ⟨W, hW, mem_union_left _ hΔ⟩)).elim
  obtain ⟨p, hp, hΔ⟩ := mem_biUnion.1 hw
  refine mem_union_right _ (mem_biUnion.2 ⟨p, mem_sdiff.2 ⟨hp, ?_⟩, hΔ⟩)
  intro h
  obtain ⟨W, hW, hw⟩ := mem_biUnion.1 h
  exact hn (mem_biUnion.2 ⟨W, hW, mem_union_right _ (mem_biUnion.2 ⟨p, hw, hΔ⟩)⟩)

/-- Each traversal outside the members is witnessed outside their windows
([WL] `lem:cube-set-sizes`(ii)). -/
private theorem vertexTraversals_sdiff_subset (Λ : ℝ) :
    M.vertexTraversals Λ \ M.touched.biUnion (fun W ↦ W.windowTraversals (C.L ^ (k + 1)) Λ) ⊆
      placeTraversals γ (C.L ^ (k + 1))
        (M.window Λ \ M.touched.biUnion (fun W ↦ W.window Λ)) := by
  intro u hu
  obtain ⟨hu, hn⟩ := mem_sdiff.1 hu
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ((mem_union.1 hu).resolve_right hn)
  refine mem_image_of_mem _ (mem_sdiff.2 ⟨hp, ?_⟩)
  intro h
  obtain ⟨W, hW, hw⟩ := mem_biUnion.1 h
  exact hn (mem_biUnion.2 ⟨W, hW, mem_image_of_mem _ hw⟩)

end MarkedConstituent

namespace StepGroup

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  (A : StepGroup hk' F P)
  {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}
  [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
  (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L) (hM : .inr M ∈ A.constituents)

include hM

omit [Fintype κ] in
/-- Every touched member belongs to the old form ([WL] `lem:cube-set-sizes`(ii)). -/
theorem mem_groups_of_mem_touched {W} (hw : W ∈ M.touched) : W ∈ F.groups :=
  A.mem_groups W (A.isTerm.touchingValid.mem_of_mem_touched M hM W hw)

include hF hP

/-- The width of a connected union of cubes and member bodies in fine units
([WL] `lem:cube-set-sizes`(ii)). One site represents a unit cell. -/
theorem reach_le_sum_reach :
    M.reach ≤ M.cubeCount * (C.pi (k + 1) hk').side +
      ∑ W ∈ M.touched, (W.reach + 1) := by
  let g := C.pi (k + 1) hk'
  let B := Sum.elim g.sites (TermGroup.body (γ := γ) (hk := t.label.ord_le))
  have he : (M.support.disjSum M.touched).biUnion B = M.body := by
    rw [← sup_eq_biUnion, sup_disjSum, sup_eq_biUnion, sup_eq_biUnion,
      MarkedConstituent.body, unionSites_eq_biUnion]
    rfl
  have hc := A.connected_bodySites hF hP hM
  change ((siteGraph C.size).induce (M.body : Set (Site C.size))).Connected at hc
  rw [← he] at hc
  refine (min_le_right _ _).trans ?_
  rw [← he]
  refine (dinfDiam_biUnion_le_of_connected _ _ hc).trans ?_
  rw [sum_disjSum]
  refine Nat.add_le_add_right ?_ _
  calc
    _ ≤ ∑ _ ∈ M.support, g.side := by
      refine sum_le_sum fun d _ ↦ ?_
      have hd : dinfDiam (g.sites d) ≤ g.side - 1 :=
        dinfDiam_le_iff.2 fun _ hx _ hy ↦ dinf_le_side_sub_one_of_mem_sites hx hy
      exact (Nat.succ_le_succ hd).trans (by have := g.side_pos; omega)
    _ = #M.support * g.side := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ M.card_support_le

include hΛ hL

/-- The width of the connected union in [WL] `lem:cube-set-sizes`(ii), before using
the size clause. A touched body costs one extra old cube width for its neighbourhood. -/
theorem reach_le_sum_width :
    (M.reach : ℝ) ≤ M.cubeCount * ((C.pi (k + 1) hk').side : ℝ) +
      ∑ W ∈ M.touched, (#W.2.domain + 1 : ℝ) * C.M * C.L ^ k := by
  norm_cast
  refine (A.reach_le_sum_reach hF hP hM).trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro W hw
  have hW := A.mem_groups_of_mem_touched hM hw
  have hs : (C.groupGrid t.label.ord_le W.1).side ≤ C.M * C.L ^ k := by
    rw [CubeSystem.pi_side]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos W.1.isLt)
  have hl : 17 ≤ C.L := by exact_mod_cast (show (17 : ℝ) ≤ C.L by linarith)
  have hk₀ : 0 < k := Nat.zero_lt_of_lt W.1.isLt
  have he : 17 * C.M ≤ C.M * C.L ^ k := by
    rw [mul_comm 17]
    exact Nat.mul_le_mul_left _ (hl.trans (Nat.le_self_pow hk₀.ne' _))
  have hr := (W.reach_le (hF.isConnected_domain W hW)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
  rw [mul_assoc, add_mul, one_mul]
  have hM₀ : 0 < C.M := pow_pos C.L_pos _
  omega

/-- The diameter estimate of [WL] `lem:cube-set-sizes`(ii), in fine units. -/
theorem reach_le_reachHat :
    (M.reach : ℝ) ≤ M.reachHat (unitConstant Λ) * (C.pi (k + 1) hk').side := by
  refine (A.reach_le_sum_width hF hP hΛ hL hM).trans ?_
  rw [MarkedConstituent.reachHat, add_mul, sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun W hW ↦ ?_)
  have hg := hF.geomSize_le W (A.mem_groups_of_mem_touched hM hW)
  have h := (W.2.card_domain_le_geomSize C.M).trans hg
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [C.pi_side, Nat.cast_mul, Nat.cast_pow, pow_succ]
  refine le_trans (b := (unitConstant Λ * W.2.size + 1) * C.M * C.L ^ k) (by gcongr) ?_
  exact le_of_eq (by field_simp)

include hγ

/-- The part of the count outside the windows of touched members
([WL] `lem:cube-set-sizes`(ii)). On one loop use the length of the extended
shortest arc. Across loops count the traversals in the polymer cubes instead. -/
theorem card_vertexCubes_sdiff_add_le :
    (#(M.vertexCubes Λ \
        M.touched.biUnion fun W ↦ W.cubeSet (C.pi (k + 1) hk') Λ) : ℝ) +
      #(M.vertexTraversals Λ \
        M.touched.biUnion fun W ↦ W.windowTraversals (C.L ^ (k + 1)) Λ) / (C.M : ℝ) ≤
      33 + 81 * M.cubeCount + 80 * Λ *
        max (M.reach / ((C.pi (k + 1) hk').side : ℝ)) M.cubeCount := by
  -- Keep the common step hypotheses in the interface. Only the width uses connectivity.
  have _ := hF
  have _ := hP
  let g := C.pi (k + 1) hk'
  let S := M.window Λ \ M.touched.biUnion (fun W ↦ W.window Λ)
  have hside : g.side = C.M * C.L ^ (k + 1) := C.pi_side _
  have hL4 : 4 ≤ C.L := by exact_mod_cast (show (4 : ℝ) ≤ C.L by linarith)
  have h16 : 16 ≤ C.L ^ 2 := by nlinarith
  have hM2 : 2 ≤ C.M := (by omega : 2 ≤ C.L ^ 2).trans
    (Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega : 2 ≤ C.eM))
  have hQ : (#(Cubes.enlarge M.support) : ℝ) ≤ 81 * M.cubeCount := by
    have he := Cubes.card_enlargeIter_le_two_mul_add_one 1 M.support
    rw [Cubes.enlargeIter_one] at he
    exact_mod_cast he.trans (Nat.mul_le_mul_left 81 M.card_support_le)
  refine le_trans (b := (#(Cubes.enlarge M.support ∪ placeCubes g γ S) : ℝ) +
      #(placeTraversals γ (C.L ^ (k + 1)) S) / (C.M : ℝ)) ?_ ?_
  · exact add_le_add (Nat.cast_le.mpr (card_le_card (M.vertexCubes_sdiff_subset Λ)))
      (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (M.vertexTraversals_sdiff_subset Λ))) (by positivity))
  have hmark := A.isTerm.isMarked hM
  cases hi : M.loopArc with
  | none =>
    have hS : placeCubes g γ S ⊆ M.polymer := hmark.window_sdiff_subset hi
    rw [union_eq_left.2 (hS.trans (M.polymer_subset_support.trans (Cubes.subset_enlarge _)))]
    obtain ⟨q, -⟩ := A.arcSet_nonempty
    have : Nonempty κ := ⟨q.1⟩
    have hT : (#(placeTraversals γ (C.L ^ (k + 1)) S) : ℝ) / C.M ≤
        M.cubeCount * (4 * Λ) := by
      rw [div_le_iff₀ (by positivity), mul_assoc]
      refine (Nat.cast_le.mpr (card_le_card (placeTraversals_subset_biUnion hS))).trans ?_
      refine (hγ.card_biUnion_traversalsMeeting_le hside (by omega) ?_ M.polymer).trans ?_
      · nlinarith
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_le_card M.polymer_subset_support).trans M.card_support_le)) (by positivity)
    refine (add_le_add hQ hT).trans ?_
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by positivity : 0 ≤ 80 * Λ)) _)
    nlinarith [Nat.cast_nonneg (α := ℝ) M.cubeCount]
  | some I =>
    let J := I.2.extend ⌊2 * Λ * M.reach⌋₊
    have hJ : (J.len : ℝ) ≤ 8 * Λ * M.reach := by
      have he : (J.len : ℝ) ≤ I.2.len + 2 * (⌊2 * Λ * M.reach⌋₊ : ℝ) := by
        exact_mod_cast I.2.len_extend_le _
      linarith [hmark.len_le_of_loopArc_eq_some hγ hi,
        Nat.floor_le (by positivity : 0 ≤ 2 * Λ * M.reach)]
    have hS : S ⊆ CyclicArc.places (P := fun c ↦ (γ c).length) ⟨I.1, J⟩ :=
      sdiff_subset.trans_eq (M.window_of_loopArc_eq_some Λ hi)
    obtain ⟨hK, hT⟩ := hγ.card_placeCubes_and_traversals_le hside hM2
      (Nat.mul_le_mul_right _ h16) I.1 J
    have hc : (#(Cubes.enlarge M.support ∪ placeCubes g γ S) : ℝ) ≤
        81 * M.cubeCount + (9 * (J.len / (g.side : ℝ)) + 32) := by
      refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
      rw [Nat.cast_add]
      exact add_le_add hQ ((Nat.cast_le.mpr (card_le_card (placeCubes_mono hS))).trans hK)
    refine (add_le_add hc ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (image_mono _ hS))) (by positivity)).trans hT)).trans ?_
    have hlen := div_le_div_of_nonneg_right hJ (Nat.cast_nonneg (α := ℝ) g.side)
    rw [mul_div_assoc] at hlen
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by positivity : 0 ≤ 80 * Λ)) _)
    linarith

/-- The window count of [WL] `lem:cube-set-sizes`(ii), before charging the members.
Only the part outside the windows of touched members needs the arc count. -/
theorem polymerCubeSize_le_of_reach :
    M.polymerCubeSize Λ ≤
      33 + 81 * M.cubeCount + 80 * Λ *
        max (M.reach / ((C.pi (k + 1) hk').side : ℝ)) M.cubeCount +
        ∑ W ∈ M.touched, W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ := by
  have h := A.card_vertexCubes_sdiff_add_le hF hP hγ hΛ hL hM
  refine le_trans ?_ (add_le_add_left h _)
  simp only [MarkedConstituent.polymerCubeSize, TermGroup.cubeSize, sum_add_distrib, ← sum_div]
  rw [add_add_add_comm, ← add_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by positivity))
  all_goals
    norm_cast
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_biUnion_le _)

/-- [WL] `eq:polymer-cube-set`, with the class size of the tagged members. -/
theorem polymerCubeSize_le :
    M.polymerCubeSize Λ ≤ 33 + 121 * Λ * M.cubeCount +
      ∑ W ∈ M.touched, (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L) := by
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hd := (div_le_iff₀ (Nat.cast_pos.mpr (C.pi (k + 1) hk').side_pos)).2
    (A.reach_le_reachHat hF hP hΛ hL hM)
  have hc : (M.cubeCount : ℝ) ≤ M.reachHat (unitConstant Λ) := by
    refine le_add_of_nonneg_right (sum_nonneg fun W hw ↦ ?_)
    have hs := (W.2.one_le_geomSize C.M).trans
      (hF.geomSize_le W (A.mem_groups_of_mem_touched hM hw))
    exact div_nonneg (by linarith) hL₀.le
  refine (A.polymerCubeSize_le_of_reach hF hP hγ hΛ hL hM).trans
    ((add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (max_le hd hc) (by positivity : 0 ≤ 80 * Λ)) _) _).trans ?_)
  rw [MarkedConstituent.reachHat, mul_add, mul_sum, ← add_assoc, add_assoc _ (∑ _ ∈ _, _),
    ← sum_add_distrib]
  refine add_le_add ?_ (sum_le_sum fun W hW ↦ ?_)
  · nlinarith [Nat.cast_nonneg (α := ℝ) M.cubeCount]
  have hw := A.mem_groups_of_mem_touched hM hW
  refine (add_le_add_right (W.cubeSize_le hk' hγ (hF.isConnected_domain W hw) hL) _).trans ?_
  have hs := hF.geomSize_le W hw
  have h1 := (W.2.one_le_geomSize C.M).trans hs
  have h80 : (80 : ℝ) ≤ C.L := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Λ),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Λ),
    mul_le_mul_of_nonneg_left h80 (by positivity : 0 ≤ Λ), hΛ]

/-- A cube of a polymer vertex is within one window length of the body
([WL] `lem:cube-set-sizes`(ii), last paragraph). -/
theorem exists_near_body_of_mem_vertexCubes {Δ} (h : Δ ∈ M.vertexCubes Λ) :
    ∃ x ∈ (C.pi (k + 1) hk').sites Δ, ∃ y ∈ M.body,
      (Blocks.dinf x y : ℝ) ≤ 8 * Λ * M.reach := by
  -- This part of the step estimate also works without connectivity or scale separation.
  have _ := hF
  have _ := hP
  have _ := hL
  let g := C.pi (k + 1) hk'
  have h1 : (1 : ℝ) ≤ M.reach := by exact_mod_cast M.reach_pos
  have hbound : (1 : ℝ) ≤ 8 * Λ * M.reach := by nlinarith
  by_cases hw : Δ ∈ M.touched.biUnion (fun W ↦ W.cubeSet g Λ)
  · obtain ⟨W, hW, hd⟩ := mem_biUnion.1 hw
    obtain ⟨x, hx, y, hy, hxy⟩ := W.exists_near_body_of_mem_cubeSet hγ g hd
    have hb := MarkedConstituent.body_subset_of_mem_touched hW
    have hr : W.reach ≤ M.reach := le_min
      (dinfDiam_le_iff.2 fun x _ y _ ↦ dinf_le_half x y)
      ((dinfDiam_mono hb).trans (Nat.le_succ _))
    refine ⟨x, hx, y, hb hy, hxy.trans ?_⟩
    gcongr
    linarith
  have hmark := A.isTerm.isMarked hM
  have near (hd : Δ ∈ Cubes.enlarge M.support) :
      ∃ x ∈ g.sites Δ, ∃ y ∈ M.body, (dinf x y : ℝ) ≤ 8 * Λ * M.reach := by
    obtain ⟨Q, hQ, ht⟩ := Cubes.mem_enlarge.1 hd
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_dinf_le_one_of_touch (g := g) (Cubes.Near.symm ht)
    have hy' : y ∈ g.unionSites M.support := mem_unionSites.2 ((mem_sites.1 hy).symm ▸ hQ)
    exact ⟨x, hx, y, mem_union_left _ hy', (by exact_mod_cast hxy : (dinf x y : ℝ) ≤ 1).trans
      hbound⟩
  rcases mem_union.1 (M.vertexCubes_sdiff_subset Λ (mem_sdiff.2 ⟨h, hw⟩)) with hd | hd
  · exact near hd
  cases hi : M.loopArc with
  | none =>
    exact near (Cubes.subset_enlarge _
      (M.polymer_subset_support (hmark.window_sdiff_subset hi hd)))
  | some I =>
    have hd' := placeCubes_mono sdiff_subset hd
    rw [M.window_of_loopArc_eq_some Λ hi] at hd'
    obtain ⟨x, hx, y, hy, hxy⟩ := hγ.exists_dinf_le_start_of_mem_window g I.1 I.2 _ hd'
    have hs := MarkedConstituent.start_mem_of_loopArc_eq_some hi
    refine ⟨x, hx, y, hmark.ends_subset_body hs hy, (Nat.cast_le.mpr hxy).trans ?_⟩
    rw [Nat.cast_add]
    linarith [hmark.len_le_of_loopArc_eq_some hγ hi,
      Nat.floor_le (by positivity : 0 ≤ 2 * Λ * M.reach)]

/-- [WL] `lem:cube-set-sizes`(ii), distance from every cube of the marked polymer.
We exhibit sites of the two cubes, in fine units. -/
theorem exists_dinf_le_of_mem_vertexCubes {Δ Δ'} (h : Δ ∈ M.vertexCubes Λ) (h' : Δ' ∈ M.polymer) :
    ∃ x ∈ (C.pi (k + 1) hk').sites Δ, ∃ y ∈ (C.pi (k + 1) hk').sites Δ',
      (Blocks.dinf x y : ℝ) ≤
        9 * Λ * M.reachHat (unitConstant Λ) * (C.pi (k + 1) hk').side := by
  obtain ⟨x, hx, z, hz, hxz⟩ := A.exists_near_body_of_mem_vertexCubes hF hP hγ hΛ hL hM h
  let g := C.pi (k + 1) hk'
  have hy : g.centre Δ' ∈ M.body := mem_union_left _ (CubeGrid.mem_unionSites.2 (by
    rw [g.cubeOf_centre]
    exact mem_union_left _ (M.polymer_subset_domain h')))
  have hzy : Blocks.dinf z (g.centre Δ') ≤ M.reach :=
    le_min (Blocks.dinf_le_half _ _) ((Blocks.dinf_le_dinfDiam hz hy).trans (Nat.le_succ _))
  refine ⟨x, hx, _, g.centre_mem_sites Δ', ?_⟩
  rw [mul_assoc (9 * Λ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.reach_le_reachHat hF hP hΛ hL hM)
    (by positivity))
  have ht := Blocks.dinf_triangle x z (g.centre Δ')
  have ht' : (Blocks.dinf x (g.centre Δ') : ℝ) ≤ Blocks.dinf x z + (M.reach : ℝ) := by
    exact_mod_cast ht.trans (Nat.add_le_add_left hzy _)
  nlinarith [Nat.cast_nonneg (α := ℝ) M.reach]

end StepGroup

end CoreLean.WilsonLoop
