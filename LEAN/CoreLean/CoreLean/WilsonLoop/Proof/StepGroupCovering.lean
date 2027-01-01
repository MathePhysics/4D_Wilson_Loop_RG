module

public import CoreLean.WilsonLoop.Proof.LoopGaps
public import CoreLean.WilsonLoop.Proof.StepGroup

/-!
# The covering of a group of the step — [WL] `lem:group-covering`(ii)–(iv)

## Main definitions

* `TermConstituent.IsGapSide`: a constituent on one side of an added arc, with its arc, a set
  of sites of its body containing the end sites of the arc, and a reach whose window extension
  lies in its window.

## Main statements

* `StepGroup.exists_mem_window_of_mem_arcGap`: an arc added between two sides lies in the
  window of the side of larger reach, and the cubes of its bonds are joined in the domain to the
  bodies of both ([WL] `lem:group-covering`(ii)).
* `StepGroup.exists_reachableIn_of_mem_marked_piece`, `exists_mem_window_of_occurrence_gap`,
  `exists_mem_window_of_gap`: the three cases of the arc set before filling
  ([WL] `lem:group-covering`(i)–(iii)), assembled in `exists_mem_window`.
* `StepGroup.connected_pointGraph` gives the chains of (iii). The four conclusions of (iv) are
  `isTouchConn_domain`, `card_domain_le`, `traversals_le` and `extent_le`.

## Implementation notes

The distances of [WL] `lem:group-covering`(ii) are measured between the start sites of the two
arcs, which lie in the bodies by (i). A contact through a cube or a wall costs one fine step,
which the reach of a marked polymer (`MarkedConstituent.reach`) pays. For an occurrence vertex
the reach is that of the group of its cluster which carries the arc.

## References

[WL] `def:groups-of-step`, `sec:count`, `lem:group-covering`.
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

open CyclicArc CubeGrid Cubes

namespace TermGroup

/-- The window of a group on one loop extends its arc at both ends ([WL] `sec:count`). -/
theorem window_of_loopArc_eq_some {W : TermGroup C γ hk} {I : Σ c, CyclicArc (γ c).length}
    (h : W.2.loopArc = some I) (Λ : ℝ) :
    W.window Λ = places ⟨I.1, I.2.extend ⌊2 * Λ * W.reach⌋₊⟩ := by
  have hi := InsertionGroup.loopArc_eq_some_iff.1 h
  refine W.windowPlaces_of_intervals_eq_singleton (W.2.not_isCross_iff.2 ?_) hi _
  simp [InsertionGroup.loops, hi]

end TermGroup

namespace MarkedConstituent

variable {M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
  {B : Finset (Site C.size)} {x y : Site C.size}

/-- **A contact through a cube or a wall**: a site of the body of a marked polymer and a site
of a set meeting its domain are within the reach plus the diameter of the set
([WL] `lem:group-covering`(ii), ties (iii)). -/
theorem DomainMeetsSites.dinf_le (h : M.DomainMeetsSites B) (hx : x ∈ M.body) (hy : y ∈ B) :
    Blocks.dinf x y ≤ M.reach + Blocks.dinfDiam B := by
  obtain ⟨s, hs, t, ht, hst⟩ := h
  exact Blocks.dinf_le_min_add_dinfDiam_of_dinf_le_one hx hy
    (unionSites_domain_subset_body hs) ht (touch_of_eq_or_adj hst)

/-- **Two marked polymers with supports sharing a cube or a wall**: sites of their bodies are
within the sum of their reaches ([WL] `lem:group-covering`(ii), ties (ii), (iv)). -/
theorem dinf_le_reach_add_reach_of_notSim
    {M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
    (h : PolymerGrid.NotSim M.support M'.support) (hx : x ∈ M.body) (hy : y ∈ M'.body) :
    Blocks.dinf x y ≤ M.reach + M'.reach := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  obtain ⟨s, hs, t, ht, hst⟩ :=
    (C.pi (k + 1) hk').exists_dinf_le_one_of_touch (touch_of_eq_or_adj hab)
  have hs' : s ∈ M.body :=
    subset_union_left (mem_unionSites.2 (mem_sites.1 hs ▸ ha))
  have ht' : t ∈ M'.body :=
    subset_union_left (mem_unionSites.2 (mem_sites.1 ht ▸ hb))
  exact (Blocks.dinf_le_min_add_dinfDiam_of_dinf_le_one hx hy hs' ht' hst).trans
    (Nat.add_le_add_left M'.dinfDiam_body_le_reach _)

end MarkedConstituent

namespace TermConstituent

variable [Finite κ] (Λ : ℝ)

/-- **A side of an added arc** ([WL] `lem:group-covering`(i)–(ii)): the constituent `w` lies on
a loop with the nonempty arc `I`; the sites `B` lie in its body, among them the end sites of
`I`; and the extension of `I` by `⌊2 Λ̄ r⌋` bonds lies in its window. For a member or a marked
polymer `B` is the body and `r` the reach; for an occurrence vertex they are those of the group
of its cluster which carries `I`. -/
structure IsGapSide (w : TermConstituent γ hk hk') (I : Σ c, CyclicArc (γ c).length)
    (B : Finset (Site C.size)) (r : ℕ) : Prop where
  len_pos : 0 < I.2.len
  extend_subset_window : places ⟨I.1, I.2.extend ⌊2 * Λ * r⌋₊⟩ ⊆ window Λ w
  meeting_subset_bodyCubes : (C.pi (k + 1) hk').meeting B ⊆ bodyCubes w
  ends_subset : {I.2.startSite (γ I.1), I.2.endSite (γ I.1)} ⊆ B

variable {Λ} {w w' : TermConstituent γ hk hk'} {I : Σ c, CyclicArc (γ c).length}
  {B : Finset (Site C.size)} {r : ℕ}

/-- A side of an arc for a constituent is one for any constituent with a larger window and
larger body cubes. -/
theorem IsGapSide.mono (h : IsGapSide Λ w I B r) (hw : window Λ w ⊆ window Λ w')
    (hb : bodyCubes w ⊆ bodyCubes w') : IsGapSide Λ w' I B r :=
  ⟨h.len_pos, h.extend_subset_window.trans hw, h.meeting_subset_bodyCubes.trans hb,
    h.ends_subset⟩

/-- The cube of an end site of the arc of a side is a cube of its body. -/
theorem IsGapSide.cubeOf_mem_bodyCubes (h : IsGapSide Λ w I B r) {y : Site C.size}
    (hy : y ∈ ({I.2.startSite (γ I.1), I.2.endSite (γ I.1)} : Finset _)) :
    (C.pi (k + 1) hk').cubeOf y ∈ bodyCubes w :=
  h.meeting_subset_bodyCubes (mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, h.ends_subset hy, rfl⟩)

/-- **[WL] `lem:group-covering`(ii), the window of the added arc**: if the start sites of two
sides are within the sum of their reaches, the arc added between them lies in the window of the
first when its reach is at least that of the second (`d(c) ≥ d(c')` in [WL]). With the sides
exchanged (`CyclicArc.arcGap_comm`) it lies in the window of the second otherwise; its length
is bounded by `IsStepLoops.card_arcGap_le`. -/
theorem IsGapSide.arcGap_subset_window {s m r₀ : ℕ} [NeZero m] {h : s * m = C.size}
    {ℓ : κ → Loop m} (hγ : IsStepLoops γ s m h ℓ Λ r₀) {v : TermConstituent γ hk hk'}
    {J : Σ c, CyclicArc (γ c).length} {B' : Finset (Site C.size)} {r' : ℕ}
    (hw : IsGapSide Λ w I B r) (hv : IsGapSide Λ v J B' r')
    (hd : Blocks.dinf (I.2.startSite (γ I.1)) (J.2.startSite (γ J.1)) ≤ r + r') (hr : r' ≤ r) :
    arcGap (some I) (some J) ⊆ window Λ w :=
  (hγ.arcGap_subset_extend hw.len_pos hv.len_pos hd hr).trans hw.extend_subset_window

variable (hγ : ∀ c, ∃ x, IsPathFromTo x (γ c) x)
include hγ

/-- **A member on one loop is a side of its arc**, with its body and reach
([WL] `lem:group-covering`(i): the body of a group contains its intervals). -/
theorem isGapSide_member {W : TermGroup C γ hk} (hI : W.2.loopArc = some I) :
    IsGapSide Λ (.inl (.inl W) : TermConstituent γ hk hk') I W.body W.reach := by
  obtain ⟨c, a⟩ := I
  have hpl := InsertionGroup.places_eq_of_loopArc_eq_some hI
  have hlen : 0 < a.len :=
    W.2.len_pos ⟨c, a⟩ (by simp [InsertionGroup.loopArc_eq_some_iff.1 hI])
  have hend {i} (hi : i < a.len) := W.2.ends_subset_dependenceSet (q := ⟨c, a.pos i⟩)
    (by rw [hpl]; exact mem_places_mk.2 (pos_mem_positions hi)) (8 * C.M)
  obtain ⟨x, hx⟩ := hγ c
  refine ⟨hlen, (TermGroup.window_of_loopArc_eq_some hI Λ).symm.subset, subset_rfl, ?_⟩
  refine insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩
  · simpa only [pos_zero, startSite, TermGroup.body] using hend hlen (mem_insert_self _ _)
  · rw [endSite_eq_plus hx hlen]
    exact hend (Nat.sub_lt hlen Nat.one_pos) (by simp)

/-- **A group of an old occurrence on one loop makes its vertex a side of its arc**, with the
body and reach of the group. -/
theorem isGapSide_occurrence {o : Multiset (TermGroup C γ hk) × ℕ} {q : TermGroup C γ hk}
    (hq : q ∈ o.1) (hI : q.2.loopArc = some I) :
    IsGapSide Λ (.inl (.inr o) : TermConstituent γ hk hk') I q.body q.reach := by
  classical
  have hq' := Multiset.mem_toFinset.2 hq
  exact (isGapSide_member hγ hI).mono (fun _ h ↦ mem_biUnion.2 ⟨q, hq', h⟩)
    (fun _ h ↦ mem_biUnion.2 ⟨q, hq', h⟩)

/-- **A marked polymer on one loop is a side of its arc** ([WL] `lem:group-covering`(i): "its
piece `I_i(M)` begins and ends with such bonds", which lie in its body). -/
theorem isGapSide_marked
    {M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
    (hM : M.IsMarked TermGroup.body) (hI : M.loopArc = some I) :
    IsGapSide Λ (.inr M) I M.body M.reach := by
  obtain ⟨c, a⟩ := I
  have hs := MarkedConstituent.start_mem_of_loopArc_eq_some hI
  have hlen : 0 < a.len :=
    len_pos_of_mem ((mem_places_mk (P := fun c ↦ (γ c).length)).1
      (subset_places_of_loopHull_eq_some hI hs))
  obtain ⟨x, hx⟩ := hγ c
  refine ⟨hlen, (MarkedConstituent.window_of_loopArc_eq_some _ Λ hI).symm.subset,
    (bodyCubes_bounds (.inr M)).1, insert_subset_iff.2 ⟨hM.ends_subset_body hs
    (mem_insert_self _ _), singleton_subset_iff.2 ?_⟩⟩
  rw [endSite_eq_plus hx hlen]
  exact hM.ends_subset_body (MarkedConstituent.pos_pred_len_mem_of_loopArc_eq_some hI) (by simp)

end TermConstituent

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (hk')
  (P : Finset (Finset (C.pi (k + 1) hk').Idx))

open TermConstituent

namespace StepGroup

variable {F hk' P} (A : StepGroup hk' F P)

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

omit [Fintype κ] in
include hγ in
/-- **[WL] `lem:group-covering`(ii), the added arcs**: an arc added between two sides whose
start sites are within the sum of their reaches lies in the window of the side of larger
reach (the first at equal reaches), and each cube of each of its bonds is joined, through cubes
of the domain, to a cube of the body of that side. -/
theorem exists_mem_window_of_mem_arcGap [Finite κ] {u v : TermConstituent γ t.label.ord_le hk'}
    {I J : Σ c, CyclicArc (γ c).length} {Bu Bv : Finset (Site C.size)} {ru rv : ℕ}
    (hu : IsGapSide Λ u I Bu ru) (hv : IsGapSide Λ v J Bv rv)
    (hd : Blocks.dinf (I.2.startSite (γ I.1)) (J.2.startSite (γ J.1)) ≤ ru + rv)
    (hX : ∀ q ∈ arcGap (some I) (some J), q ∈ (mergeData F.Incompatible).arcSet A.constituents)
    {p} (hp : p ∈ arcGap (some I) (some J)) :
    ∃ w ∈ ({u, v} : Set _), p ∈ window Λ w ∧
      ∀ Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2),
        ∃ x ∈ bodyCubes w, (touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  have hXd q (hq : q ∈ arcGap (some I) (some J)) :=
    coe_subset.2 (A.toInsertionGroup.bondCubes_subset_domain
      (A.mem_places_toInsertionGroup.2 (hX q hq)))
  have walk {Δ} (hΔ : Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2)) :=
    exists_reachableIn_of_mem_arcGap hγ.exists_isPathFromTo hXd hp hΔ
  rcases le_total rv ru with h | h
  · refine ⟨u, .inl rfl, hu.arcGap_subset_window hγ hv hd h hp, fun Δ hΔ ↦ ?_⟩
    obtain ⟨y, hy, hr⟩ := (walk hΔ).1
    exact ⟨_, hu.cubeOf_mem_bodyCubes hy, hr⟩
  · rw [arcGap_comm] at hp
    refine ⟨v, .inr rfl, hv.arcGap_subset_window hγ hu (by rwa [Blocks.dinf_comm, add_comm]) h hp,
      fun Δ hΔ ↦ ?_⟩
    obtain ⟨y, hy, hr⟩ := (walk hΔ).2
    exact ⟨_, hv.cubeOf_mem_bodyCubes hy, hr⟩

omit [Fintype κ] in
include hγ in
/-- **The cubes of a marked piece are joined to the body** ([WL] `lem:group-covering`(i),(iii)):
each cube of a bond of a piece of a marked polymer is joined, through cubes of the domain, to a
cube of its body. Off a loop the piece consists of occupied bonds, whose cubes meet the body; on
one loop the path runs back along the arc to its start site, an end of an occupied bond. -/
theorem exists_reachableIn_of_mem_marked_piece [Finite κ] {M} (hM : .inr M ∈ A.constituents)
    {p} (hp : p ∈ M.pieces) (Δ) (hΔ : Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2)) :
    ∃ x ∈ bodyCubes (.inr M), (touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  have hm := A.isTerm.isMarked hM
  have hb := (bodyCubes_bounds (.inr M)).1
  cases h : M.loopArc with
  | none =>
    rw [MarkedConstituent.pieces, hullPlaces_of_loopHull_eq_none h] at hp
    rw [bondCubes_eq_meeting] at hΔ
    exact ⟨Δ, hb (meeting_mono (hm.ends_subset_body hp) hΔ), .rfl⟩
  | some I =>
    obtain ⟨c, a⟩ := I
    have hpc := MarkedConstituent.pieces_eq_of_loopArc_eq_some h
    rw [hpc] at hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hq
    obtain ⟨x, hx⟩ := hγ.exists_isPathFromTo c
    refine ⟨_, hb (mem_meeting_iff_exists_cubeOf_eq.2 ⟨_, hm.ends_subset_body
      (MarkedConstituent.start_mem_of_loopArc_eq_some h) (mem_insert_self _ _), rfl⟩),
      reachableIn_cubeOf_startSite hx (fun q hq ↦ coe_subset.2 ?_) hi hΔ⟩
    refine A.toInsertionGroup.bondCubes_subset_domain (q := ⟨c, q⟩)
      (A.mem_places_toInsertionGroup.2 ?_)
    refine ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible) (mem_coe.2 hM) ?_
    change _ ∈ M.pieces
    rw [hpc]
    exact mem_places_mk.2 hq

include hF hγ

/-- **The arcs inside an occurrence vertex** ([WL] `lem:group-covering`(ii)–(iii)): an arc
added between two incompatible groups of the cluster lies in the window of the vertex (in that
of the group of larger reach, `exists_mem_window_of_mem_arcGap`), and each cube of each of its
bonds is joined, through cubes of the domain, to a cube of the body of the vertex. -/
theorem exists_mem_window_of_occurrence_gap {o} (ho : .inl (.inr o) ∈ A.constituents)
    {W V} (hw : W ∈ o.1) (hv : V ∈ o.1) (he : F.Incompatible W V) {p}
    (hp : p ∈ CyclicArc.arcGap W.2.loopArc V.2.loopArc) :
    p ∈ window Λ (.inl (.inr o) : TermConstituent γ t.label.ord_le hk') ∧
    ∀ Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2),
      ∃ x ∈ bodyCubes (.inl (.inr o) : TermConstituent γ t.label.ord_le hk'),
        (touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  have hm := (A.isTerm.isValidConstituent_inl_inr ho).2.2
  obtain ⟨I, J, hI, hJ⟩ := exists_eq_some_of_mem_arcGap hp
  have hX q (hq : q ∈ arcGap (some I) (some J)) :
      q ∈ (mergeData F.Incompatible).arcSet A.constituents := by
    refine ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible) (mem_coe.2 ho)
      (Or.inr (Set.mem_iUnion₂.2 ⟨W, hw, Set.mem_iUnion₂.2 ⟨V, hv, Set.mem_iUnion.2 ⟨he, ?_⟩⟩⟩))
    rwa [hI, hJ]
  rw [hI, hJ] at hp
  have sW := isGapSide_occurrence (Λ := Λ) (hk' := hk') hγ.exists_isPathFromTo hw hI
  have sV := isGapSide_occurrence (Λ := Λ) (hk' := hk') hγ.exists_isPathFromTo hv hJ
  obtain ⟨x, hxW, hxV⟩ := hF.exists_mem_body_of_incompatible (hm W hw).1 (hm V hv).1 he
  obtain ⟨w, hw', h⟩ := A.exists_mem_window_of_mem_arcGap hγ sW sV
    (Blocks.dinf_le_dinfDiam_add_of_mem (sW.ends_subset (mem_insert_self _ _))
      (sV.ends_subset (mem_insert_self _ _)) hxW hxV) hX hp
  obtain rfl | rfl := hw' <;> exact h

/-- An arc added in one direction between two tied vertices belongs to a window of one of them,
with paths along it to its body ([WL] `lem:group-covering`(ii), through the cases of the ties). -/
private theorem exists_mem_window_of_directedGap {u v} (hu : u ∈ A.constituents)
    (hv : v ∈ A.constituents) (he : (ties F.Incompatible).Adj u v) {p}
    (hp : p ∈ directedGap F.Incompatible u v) :
    ∃ w ∈ ({u, v} : Set _), p ∈ window Λ w ∧
      ∀ Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2),
        ∃ x ∈ bodyCubes w, (touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  have hX : directedGap F.Incompatible u v ⊆ (mergeData F.Incompatible).arcSet A.constituents :=
    Set.subset_union_left.trans
      (ArcMergeData.gap_subset_arcSet (D := mergeData F.Incompatible) hu hv he)
  have hcyc := hγ.exists_isPathFromTo
  rcases (ties_adj _).1 he with ⟨-, ht⟩
  rcases u with ((W | o) | M) <;> rcases v with ((V | o') | M') <;>
    simp only [directedGap, Set.mem_empty_iff_false] at hp
  · -- an old occurrence and a member, tie (v)
    obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨hqV, hp⟩ := Set.mem_iUnion.1 hp
    obtain ⟨I, J, hI, hJ⟩ := exists_eq_some_of_mem_arcGap hp
    have hX' x (hx : x ∈ arcGap (some I) (some J)) := hX
      (Set.mem_iUnion₂.2 ⟨q, hq, Set.mem_iUnion.2 ⟨hqV, by rwa [hI, hJ]⟩⟩)
    rw [hI, hJ] at hp
    have sq := isGapSide_occurrence (Λ := Λ) (hk' := hk') hcyc hq hI
    have sV := isGapSide_member (Λ := Λ) (hk' := hk') hcyc hJ
    obtain ⟨x, hxq, hxV⟩ := hF.exists_mem_body_of_incompatible
      ((A.isTerm.isValidConstituent_inl_inr hu).2.2 q hq).1 (A.mem_groups V hv) hqV
    exact A.exists_mem_window_of_mem_arcGap hγ sq sV
      (Blocks.dinf_le_dinfDiam_add_of_mem (sq.ends_subset (mem_insert_self _ _))
        (sV.ends_subset (mem_insert_self _ _)) hxq hxV) hX' hp
  · -- a marked polymer and a member, ties (i) and (iii)
    obtain ⟨I, J, hI, hJ⟩ := exists_eq_some_of_mem_arcGap hp
    have hX' x (hx : x ∈ arcGap (some I) (some J)) :=
      hX (show x ∈ (arcGap M.loopArc V.2.loopArc : Set _) by rwa [hI, hJ])
    rw [hI, hJ] at hp
    have sM := isGapSide_marked (Λ := Λ) hcyc (A.isTerm.isMarked hu) hI
    have sV := isGapSide_member (Λ := Λ) (hk' := hk') hcyc hJ
    have hxM := sM.ends_subset (mem_insert_self _ _)
    have hxV := sV.ends_subset (mem_insert_self _ _)
    refine A.exists_mem_window_of_mem_arcGap hγ sM sV ?_ hX' hp
    rcases ht with (h | h) | h
    · have hVM := MarkedConstituent.body_subset_of_mem_touched
        (A.isTerm.touchingValid.mem_touched M hu V hv h)
      exact (Blocks.dinf_le_dinfDiam_add_of_mem hxM hxV (hVM hxV) hxV).trans
        (Nat.add_le_add_right M.dinfDiam_body_le_reach _)
    · exact h.dinf_le hxM hxV
    · exact h.elim
  · -- a marked polymer and an old occurrence, tie (iii)
    obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨hMq, hp⟩ := Set.mem_iUnion.1 hp
    obtain ⟨I, J, hI, hJ⟩ := exists_eq_some_of_mem_arcGap hp
    have hX' x (hx : x ∈ arcGap (some I) (some J)) := hX
      (Set.mem_iUnion₂.2 ⟨q, hq, Set.mem_iUnion.2 ⟨hMq, by rwa [hI, hJ]⟩⟩)
    rw [hI, hJ] at hp
    have sM := isGapSide_marked (Λ := Λ) hcyc (A.isTerm.isMarked hu) hI
    have sq := isGapSide_occurrence (Λ := Λ) (hk' := hk') hcyc hq hJ
    exact A.exists_mem_window_of_mem_arcGap hγ sM sq
      (hMq.dinf_le (sM.ends_subset (mem_insert_self _ _)) (sq.ends_subset (mem_insert_self _ _)))
      hX' hp
  · -- two marked polymers, ties (ii) and (iv)
    obtain ⟨I, J, hI, hJ⟩ := exists_eq_some_of_mem_arcGap hp
    have hX' x (hx : x ∈ arcGap (some I) (some J)) :=
      hX (show x ∈ (arcGap M.loopArc M'.loopArc : Set _) by rwa [hI, hJ])
    rw [hI, hJ] at hp
    have sM := isGapSide_marked (Λ := Λ) hcyc (A.isTerm.isMarked hu) hI
    have sM' := isGapSide_marked (Λ := Λ) hcyc (A.isTerm.isMarked hv) hJ
    have hxM := sM.ends_subset (mem_insert_self _ _)
    have hxM' := sM'.ends_subset (mem_insert_self _ _)
    refine A.exists_mem_window_of_mem_arcGap hγ sM sM' ?_ hX' hp
    rcases ht with h | h
    · exact MarkedConstituent.dinf_le_reach_add_reach_of_notSim
        (A.notSim_support_of_tie hu h) hxM hxM'
    · rw [Blocks.dinf_comm, add_comm]
      exact MarkedConstituent.dinf_le_reach_add_reach_of_notSim
        (A.notSim_support_of_tie hv h) hxM' hxM

/-- **The arcs between tied constituents** ([WL] `lem:group-covering`(ii)–(iii)): an arc added
between two tied constituents lies in the window of one of them (that of larger reach,
`exists_mem_window_of_mem_arcGap`), and each cube of each of its bonds is joined, through cubes
of the domain, to a cube of the body of that constituent. -/
theorem exists_mem_window_of_gap {u v} (hu : u ∈ A.constituents) (hv : v ∈ A.constituents)
    (he : (ties F.Incompatible).Adj u v) {p} (hp : p ∈ gap F.Incompatible u v) :
    ∃ w ∈ ({u, v} : Set _), p ∈ window Λ w ∧
      ∀ Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2),
        ∃ x ∈ bodyCubes w, (touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  rcases hp with hp | hp
  · exact A.exists_mem_window_of_directedGap hF hγ hu hv he hp
  obtain ⟨w, hw, h⟩ := A.exists_mem_window_of_directedGap hF hγ hv hu he.symm hp
  exact ⟨w, Set.pair_comm v u ▸ hw, h⟩

/-- Every pre-filling place is in a window or a piece of its own set of constituents.
Its cubes are joined to that body in the domain ([WL] `lem:group-covering`(ii)–(iv)). -/
theorem exists_mem_window {S : Set (TermConstituent γ t.label.ord_le hk')}
    (hS : S ⊆ A.constituents) {p} (hp : p ∈ (mergeData F.Incompatible).preArcSet S) :
    ∃ u ∈ S, p ∈ window Λ u ∧ ∀ Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2),
      ∃ x ∈ bodyCubes u, (Cubes.touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  classical
  rcases hp with hp | hp
  · obtain ⟨u, hu, hp⟩ := Set.mem_iUnion₂.1 hp
    refine ⟨u, hu, ?_⟩
    rcases u with ((W | o) | M)
    · exact ⟨W.places_subset_windowPlaces _ hp, fun _ hΔ ↦
        ⟨_, W.2.bondCubes_subset_meeting_dependenceSet _ hp _ hΔ, .rfl⟩⟩
    · rcases hp with hp | hp
      · obtain ⟨W, hw, hp⟩ := Set.mem_iUnion₂.1 hp
        have h := Multiset.mem_toFinset.2 hw
        exact ⟨mem_biUnion.2 ⟨W, h, W.places_subset_windowPlaces _ hp⟩,
          fun _ hΔ ↦ ⟨_, mem_biUnion.2 ⟨W, h,
            W.2.bondCubes_subset_meeting_dependenceSet _ hp _ hΔ⟩, .rfl⟩⟩
      obtain ⟨W, hw, hp⟩ := Set.mem_iUnion₂.1 hp
      obtain ⟨V, hv, hp⟩ := Set.mem_iUnion₂.1 hp
      obtain ⟨he, hp⟩ := Set.mem_iUnion.1 hp
      exact A.exists_mem_window_of_occurrence_gap hF hγ (hS hu) hw hv he hp
    exact ⟨M.pieces_subset_window Λ hp, A.exists_reachableIn_of_mem_marked_piece hγ (hS hu) hp⟩
  obtain ⟨u, hu, hp⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨v, hv, hp⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨he, hp⟩ := Set.mem_iUnion.1 hp
  obtain ⟨w, hw, h⟩ := A.exists_mem_window_of_gap hF hγ (hS hu) (hS hv) he hp
  exact ⟨w, Set.insert_subset hu (Set.singleton_subset_iff.2 hv) hw, h⟩

/-- A cube of the filled arc set is covered by a constituent in the same set and joined
inside the domain to its body ([WL] `lem:group-covering`(iii)–(iv)). -/
theorem exists_reachableIn_bodyCubes {S : Set (TermConstituent γ t.label.ord_le hk')}
    (hS : S ⊆ A.constituents) {p} (hp : p ∈ (mergeData F.Incompatible).arcSet S)
    {Δ} (hΔ : Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2)) :
    ∃ u ∈ S, Δ ∈ TermConstituent.cubeSet Λ u ∧ ∃ x ∈ bodyCubes u,
      (Cubes.touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  rw [ArcMergeData.arcSet_apply, mergeData_fill, CubeSystem.pi_side_div_M] at hp
  obtain ⟨q, hq, hqΔ⟩ := hγ.exists_mem_bondCubes_of_mem_traversalFill hp hΔ
  obtain ⟨u, hu, hw, hr⟩ := A.exists_mem_window hF hγ hS hq
  refine ⟨u, hu, ?_, hr Δ hqΔ⟩
  rw [cubeSet_eq]
  exact mem_union_right _ (mem_biUnion.2 ⟨q, hw, hqΔ⟩)

/-- Each domain cube comes from a body or an arc ([WL] `lem:group-covering`(iii)–(iv)). -/
private theorem exists_reachableIn_of_mem_domain {Δ} (hΔ : Δ ∈ A.toInsertionGroup.domain) :
    ∃ u ∈ A.constituents, Δ ∈ TermConstituent.cubeSet Λ u ∧ ∃ x ∈ bodyCubes u,
      (Cubes.touchGraph _).ReachableIn A.toInsertionGroup.domain Δ x := by
  rcases A.toInsertionGroup.mem_domain.1 hΔ with ⟨Y, hY, hy⟩ | ⟨p, hp, h⟩
  · rw [A.domains_toInsertionGroup] at hY
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hY
    exact ⟨u, hu, bodyCubes_subset_cubeSet Λ u hy, _, hy, .rfl⟩
  · exact A.exists_reachableIn_bodyCubes hF hγ (Set.Subset.refl _)
      (A.mem_places_toInsertionGroup.1 hp) h

/-- The domain lies in the union of the cube sets ([WL] `lem:group-covering`(iii)). -/
theorem domain_subset :
    A.toInsertionGroup.domain ⊆ A.constituents.biUnion (TermConstituent.cubeSet Λ) := by
  intro Δ hΔ
  obtain ⟨u, hu, h, -⟩ := A.exists_reachableIn_of_mem_domain hF hγ hΔ
  exact mem_biUnion.2 ⟨u, hu, h⟩

include hP in
/-- The two chains of [WL] `lem:group-covering`(iii)–(iv). Intersect the equivalences
"joined by common cube sets" and "bodies in the same component of the domain". Both are
preserved at each merger, including mergers along filled bonds. -/
private theorem connected :
    ((pointGraph (TermConstituent.cubeSet Λ)).induce
      (A.constituents : Set (TermConstituent γ t.label.ord_le hk'))).Connected ∧
      Cubes.IsTouchConn A.toInsertionGroup.domain := by
  classical
  let D := mergeData (hk' := hk') F.Incompatible
  let X := A.toInsertionGroup.domain
  let K := TermConstituent.cubeSet (γ := γ) (hk := t.label.ord_le) (hk' := hk') Λ
  let T := Cubes.touchGraph (C.pi (k + 1) hk').num
  have hb := fun u hu ↦ A.isTouchConn_bodyCubes hF hP (u := u) hu
  let f := fun u ↦ if hu : u ∈ A.constituents then (hb u hu).nonempty.choose else 0
  have hf u (hu : u ∈ A.constituents) : f u ∈ bodyCubes u := by
    simp only [f, dite_eq_left hu]
    exact (hb u hu).nonempty.choose_spec
  have hreach u (hu : u ∈ A.constituents) x (hx : x ∈ bodyCubes u) :
      T.ReachableIn X x (f u) :=
    ((connected_induce_iff_reachableIn.1 (hb u hu)).2 x hx _ (hf u hu)).mono le_rfl
      (coe_subset.2 (A.bodyCubes_subset_domain hu))
  let R := (pointGraph K).reachableInSetoid A.constituents ⊓
    Setoid.comap f (T.reachableInSetoid X)
  have join u (hu : u ∈ A.constituents) v (hv : v ∈ A.constituents) x
      (hxu : x ∈ K u) (hxv : x ∈ K v) (hu' : T.ReachableIn X x (f u))
      (hv' : T.ReachableIn X x (f v)) : R u v := by
    rcases eq_or_ne u v with rfl | hne
    · exact R.refl' _
    exact ⟨(pointGraph_adj.2 ⟨hne, x, hxu, hxv⟩).reachableIn hu hv, hu'.symm.trans hv'⟩
  have closed : A.constituents.IsMergeClosed D.merging R := by
    apply ArcMergeData.isMergeClosed_merging
    · intro u hu v hv huv
      obtain ⟨x, hxu, hxv⟩ := not_disjoint_iff.1 (A.bodyCubes_meet hF hu hv huv)
      exact join u hu v hv x (bodyCubes_subset_cubeSet Λ u hxu)
        (bodyCubes_subset_cubeSet Λ v hxv) (hreach u hu x hxu) (hreach v hv x hxv)
    · intro u hu v hv huv
      obtain ⟨p, hp, hp'⟩ := Set.not_disjoint_iff.1 huv
      obtain ⟨x, hx⟩ := (C.pi (k + 1) hk').bondCubes_nonempty ((γ p.1).get p.2)
      obtain ⟨i, ⟨hi, hui⟩, hxi, y, hy, hxy⟩ :=
        A.exists_reachableIn_bodyCubes hF hγ
          (S := {z | z ∈ A.constituents ∧ R u z}) (fun _ h ↦ h.1) hp hx
      obtain ⟨j, ⟨hj, hvj⟩, hxj, z, hz, hxz⟩ :=
        A.exists_reachableIn_bodyCubes hF hγ
          (S := {z | z ∈ A.constituents ∧ R v z}) (fun _ h ↦ h.1) hp' hx
      exact R.trans' hui (R.trans' (join i hi j hj x hxi hxj
        (hxy.trans (hreach i hi y hy)) (hxz.trans (hreach j hj z hz))) (R.symm' hvj))
  have all u hu v hv : R u v :=
    Setoid.le_def.1 (Finset.mergeSetoid_le closed) (A.isMergeConnected.2 u hu v hv)
  refine ⟨connected_induce_iff_reachableIn.2 ⟨coe_nonempty.2 A.isMergeConnected.1,
    fun u hu v hv ↦ (all u hu v hv).1⟩, connected_induce_iff_reachableIn.2
    ⟨coe_nonempty.2 A.toInsertionGroup.domain_nonempty, ?_⟩⟩
  have key x (hx : x ∈ X) : ∃ u ∈ A.constituents, T.ReachableIn X x (f u) := by
    obtain ⟨u, hu, _, y, hy, hxy⟩ := A.exists_reachableIn_of_mem_domain hF hγ hx
    exact ⟨u, hu, hxy.trans (hreach u hu y hy)⟩
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := key x hx
  obtain ⟨v, hv, hyv⟩ := key y hy
  exact hxu.trans (ReachableIn.trans (all u hu v hv).2 hyv.symm)

include hP in
/-- The constituents form a connected set for the graph of overlapping cube sets
([WL] `lem:group-covering`(iii), in the form for `thm:size-bound`). -/
theorem connected_pointGraph :
    ((pointGraph (TermConstituent.cubeSet Λ)).induce
      (A.constituents : Set (TermConstituent γ t.label.ord_le hk'))).Connected :=
  (A.connected hF hP hγ).1

include hP in
/-- The domain is connected through touching cubes ([WL] `lem:group-covering`(iv)). -/
theorem isTouchConn_domain : Cubes.IsTouchConn A.toInsertionGroup.domain :=
  (A.connected hF hP hγ).2

/-- The cube count of [WL] `lem:group-covering`(iv), with overlaps counted only once. -/
theorem card_domain_le :
    #A.toInsertionGroup.domain ≤ #(A.constituents.biUnion (TermConstituent.cubeSet Λ)) :=
  card_le_card (A.domain_subset hF hγ)

/-- Every group traversal comes from a constituent window ([WL] `lem:group-covering`(iv)). -/
theorem traversals_subset :
    A.toInsertionGroup.traversals C.M ⊆ A.constituents.biUnion (windowTraversals Λ) := by
  have hs := CubeSystem.pi_side_div_M hk'
  rw [InsertionGroup.traversals_eq_placeTraversals, hs]
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
  have hp' := A.mem_places_toInsertionGroup.1 hp
  rw [ArcMergeData.arcSet_apply, mergeData_fill, hs] at hp'
  obtain ⟨q, hq, e⟩ := Set.exists_blk_eq_of_mem_blockFill hp'
  obtain ⟨u, hu, hqu, -⟩ := A.exists_mem_window hF hγ (Set.Subset.refl _) hq
  exact mem_biUnion.2 ⟨u, hu, mem_image.2 ⟨q, hqu, e⟩⟩

/-- The traversal count of [WL] `lem:group-covering`(iv). -/
theorem traversals_le :
    #(A.toInsertionGroup.traversals C.M) ≤
      ∑ u ∈ A.constituents, #(windowTraversals Λ u) :=
  (card_le_card (A.traversals_subset hF hγ)).trans card_biUnion_le

include hP in
/-- The extent bound of [WL] `lem:group-covering`(iv). -/
theorem extent_le :
    A.toInsertionGroup.extent C.M (boxConstant * C.M) ≤
      2 * (#A.toInsertionGroup.domain : ℝ) + 3 * boxConstant + 1 :=
  InsertionGroup.extent_le_of_isTouchConn (C.pi_side hk') hγ
    (A.isTouchConn_domain hF hP hγ)

end StepGroup

end CoreLean.WilsonLoop
