module

public import CoreLean.WilsonLoop.Cluster.MergeClasses
public import CoreLean.WilsonLoop.Core.SiteGraph
public import CoreLean.WilsonLoop.Core.VacuumClusters
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ConnectedUnion
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.Proof.GroupExtent
public import CoreLean.WilsonLoop.Proof.MarkedComponentContact
public import CoreLean.WilsonLoop.Proof.PieceStarts

/-!
# Bodies and arcs of a merge class — [WL] `lem:group-covering`

## Connected bodies

Connect the old dependence sets, the components of a marked polymer together
with the touched members, and the supports of the clusters it carries.
The incompatibility graph is used for both reference and vacuum clusters.

## The arc set of a group on one loop

Label each covered place by its maximal arc. The label is constant across
neighbouring places and hence across tied pieces and their gaps. Tracing
starts back through traversal filling shows that equality of labels is closed
under the merging rule, so the entire class lies in one maximal arc.

## References

[WL] `prop:marked-polymers`, `eq:bodies`, `def:groups-of-step`, `lem:group-covering`(i)–(iii).
-/

@[expose] public section

open Finset SimpleGraph

namespace CoreLean.WilsonLoop

open CubeGrid Cubes

/-- A cluster of connected sets whose incompatible pairs touch has connected union
([WL] `lem:group-covering`(i), `sec:reference-gas`). -/
theorem HardCoreGas.IsCluster.connected_induce_biUnion {Q V : Type*} [DecidableEq Q]
    [DecidableEq V] {H : HardCoreGas Q} {Γ : Multiset Q} (h : H.IsCluster Γ)
    {G : SimpleGraph V} {A : Q → Finset V}
    (hc : ∀ i ∈ Γ, (G.induce (A i : Set V)).Connected)
    (he : ∀ i ∈ Γ, ∀ j ∈ Γ, H.Incompatible i j →
      ∃ x ∈ A i, ∃ y ∈ A j, x = y ∨ G.Adj x y) :
    (G.induce (Γ.toFinset.biUnion A : Set V)).Connected := by
  let K := SimpleGraph.fromRel H.Incompatible
  refine SimpleGraph.connected_induce_biUnion (H := K) ?_
    (fun i hi ↦ hc i (Multiset.mem_toFinset.1 hi)) ?_
  · obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero h.1
    refine connected_induce_iff_reachableIn.2 ⟨⟨i, Multiset.mem_toFinset.2 hi⟩,
      fun u hu v hv ↦ h.rel (K.reachableInSetoid Γ.toFinset) ?_
        (Multiset.mem_toFinset.1 hu) (Multiset.mem_toFinset.1 hv)⟩
    intro a ha b hb hab
    rcases eq_or_ne a b with rfl | hn
    · exact .rfl
    exact (show K.Adj a b from (fromRel_adj ..).2 ⟨hn, .inl hab⟩).reachableIn
      (Multiset.mem_toFinset.2 ha) (Multiset.mem_toFinset.2 hb)
  intro i hi j hj hij
  exact he i (Multiset.mem_toFinset.1 hi) j (Multiset.mem_toFinset.1 hj)
    (((fromRel_adj ..).1 hij).2.elim id (H.incompatible_symm j i))

/-- A cluster of connected polymers has wall-connected support
([WL] `lem:group-covering`(i)). -/
theorem Cubes.IsCluster.isConn_sup {m : ℕ} [NeZero m] {P : Finset (Finset (Fin 4 → ZMod m))}
    {Γ : Multiset (Finset (Fin 4 → ZMod m))} (h : IsCluster P Γ)
    (hP : ∀ Z ∈ P, IsConn Z) : IsConn Γ.sup := by
  have eq : Γ.sup = Γ.toFinset.biUnion id := Subset.antisymm
    (Multiset.sup_le.2 fun Z hZ ↦ subset_biUnion_of_mem id (Multiset.mem_toFinset.2 hZ))
    (biUnion_subset.2 fun _ hZ ↦ Multiset.le_sup (Multiset.mem_toFinset.1 hZ))
  rw [eq]
  exact h.1.connected_induce_biUnion (A := id) (fun Z hZ ↦ hP Z (h.2 Z hZ))
    fun Z hZ _ _ ↦ (unionGas_incompatible_iff (hP Z (h.2 Z hZ)).nonempty).1

section Sites

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- Closed neighbourhoods preserve site connectivity ([WL] `lem:group-covering`(i)). -/
theorem connected_induce_siteNbhd {S : Finset (Site n)}
    (h : ((siteGraph n).induce (S : Set (Site n))).Connected) (r : ℕ) :
    ((siteGraph n).induce (siteNbhd S r : Set (Site n))).Connected := by
  exact connected_induce_biUnion (A := fun x ↦ siteBox x r) h
    (fun x _ ↦ (connected_iff _).2 ⟨isDinfPreconnected_siteBox x r,
      ⟨⟨x, self_mem_siteBox x r⟩⟩⟩)
    fun x _ y _ e ↦ ⟨x, self_mem_siteBox x r, y, self_mem_siteBox y r, .inr e⟩

/-- The marked polymer and the dependence sets of its touched members together
are connected ([WL] `prop:marked-polymers`, `lem:group-covering`(i)). -/
theorem MarkedConstituent.IsMarked.connected_induce_union_touched {Q : Type*}
    {dep : Q → Finset (Site n)} {M : MarkedConstituent g G Q} (h : M.IsMarked dep)
    (hd : g.side ∣ G.side) (ht : ∀ W ∈ M.touched, M.TouchesSites (dep W))
    (hc : ∀ W ∈ M.touched, ((siteGraph n).induce (dep W : Set (Site n))).Connected) :
    ((siteGraph n).induce
      (G.unionSites M.polymer ∪ M.touched.biUnion dep : Finset (Site n))).Connected := by
  let A := Sum.elim G.unionSites dep
  have he : G.unionSites M.polymer ∪ M.touched.biUnion dep =
      ((Cubes.components M.polymer).disjSum M.touched).biUnion A := by
    ext x
    have hcub := congrArg (fun s ↦ G.cubeOf x ∈ s) (biUnion_components M.polymer)
    simp only [mem_biUnion, id] at hcub
    simp only [mem_union, mem_biUnion, Sum.exists, inl_mem_disjSum, inr_mem_disjSum, A,
      Sum.elim_inl, Sum.elim_inr, mem_unionSites, hcub]
  rw [he]
  refine connected_induce_biUnion
    (h.connected_induce_components_meeting (Γ := pointGraph A) hd ht ?_) ?_ ?_
  · intro X _ W _ hw
    obtain ⟨d, hdX, hdW⟩ := not_disjoint_iff.1 hw
    obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hdW
    exact pointGraph_adj.2 ⟨by simp, x, mem_unionSites.2 hdX, hx⟩
  · rintro (X | W) hmem
    · have hX := isConn_of_mem_components (inl_mem_disjSum.1 hmem)
      exact (connected_iff _).2 ⟨G.isDinfPreconnected_unionSites_of_isConn hX,
        (coe_nonempty.2 (unionSites_nonempty.2 hX.nonempty)).to_subtype⟩
    exact hc W (inr_mem_disjSum.1 hmem)
  · intro i _ j _ e
    obtain ⟨x, hx, hy⟩ := (pointGraph_adj.1 e).2
    exact ⟨x, hx, x, hy, .inl rfl⟩

/-- Adjoining a family of connected supports sharing a cube or wall with a
polymer preserves connectivity ([WL] `eq:bodies`, `lem:group-covering`(i)). -/
theorem connected_induce_unionSites_sup {ι : Type*} {s : Finset ι} {f : ι → Finset g.Idx}
    {B : Finset (Site n)} {X : Finset g.Idx}
    (hb : ((siteGraph n).induce (B : Set (Site n))).Connected)
    (hx : g.unionSites X ⊆ B)
    (hs : ∀ i ∈ s, IsConn (f i) ∧ PolymerGrid.NotSim (f i) X) :
    ((siteGraph n).induce (B ∪ g.unionSites (s.sup f) : Finset (Site n))).Connected := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sup_eq_biUnion, biUnion_empty, unionSites_empty, union_empty]; exact hb
  | @insert i s hi ih =>
    obtain ⟨hc, a, ha, b, hb', hab⟩ := hs i (mem_insert_self ..)
    obtain ⟨x, hx', y, hy, hxy⟩ := g.exists_dinf_le_one_of_touch (touch_of_eq_or_adj hab)
    have h₁ : x ∈ g.unionSites (f i) := mem_unionSites.2 (mem_sites.1 hx' ▸ ha)
    have h₂ : y ∈ B := hx (mem_unionSites.2 (mem_sites.1 hy ▸ hb'))
    have hu := ih fun j hj ↦ hs j (mem_insert_of_mem hj)
    rw [sup_insert, unionSites_union, union_left_comm]
    refine (connected_iff _).2 ⟨IsDinfPreconnected.union
      (g.isDinfPreconnected_unionSites_of_isConn hc)
      hu.preconnected ⟨x, h₁, y, mem_union_left _ h₂, hxy⟩,
      ⟨⟨x, mem_union_left _ h₁⟩⟩⟩

end Sites

/-- The dependence set of an old group with connected domain is connected
([WL] `def:dressed-loop`(vii), `lem:group-covering`(i)). -/
theorem TermGroup.connected_body {C : CubeSystem} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k}
    {W : TermGroup C γ hk} (h : IsTouchConn W.2.domain) :
    ((siteGraph C.size).induce (W.body : Set (Site C.size))).Connected := by
  let g := C.groupGrid hk W.1
  obtain ⟨b, hb⟩ := h.nonempty
  apply connected_induce_siteNbhd
  refine (connected_iff _).2 ⟨g.isDinfPreconnected_unionSites Touch (fun _ _ e ↦ e) b ?_,
    (coe_nonempty.2 (unionSites_nonempty.2 h.nonempty)).to_subtype⟩
  intro d hd
  exact ((reachable_iff_reflTransGen _ _).1 (h.preconnected ⟨b, hb⟩ ⟨d, hd⟩)).lift
    Subtype.val fun i j e ↦ ⟨i.2, j.2, (touchGraph_adj.1 e).2⟩

/-! ### Labels along arcs -/

open Fin.NatCast Fin.CommRing

variable {κ : Type*}

namespace CyclicArc

variable {P : κ → ℕ} {S : Set (Σ c, Fin (P c))} {c : κ} {β : Type*}
  {f : (Σ c, Fin (P c)) → β}
  (step : ∀ p ∈ S, prevPlace p ∈ S → f p = f (prevPlace p))

include step in
/-- A label constant at consecutive covered positions is constant along a
covered arc, up to and including its end if covered ([WL] `def:groups-of-step`). -/
theorem eq_head_of_pos_mem {a : CyclicArc (P c)} (ha : (places (P := P) ⟨c, a⟩ : Set _) ⊆ S)
    {i : ℕ} (hi : i ≤ a.len) (hp : ⟨c, a.pos i⟩ ∈ S) :
    f ⟨c, a.pos i⟩ = f ⟨c, a.start⟩ := by
  have := a.start.neZero
  induction i with
  | zero => rw [pos_zero]
  | succ i ih =>
    have h : (⟨c, a.pos i⟩ : Σ c, Fin (P c)) ∈ S :=
      ha (mem_places_mk.2 (pos_mem_positions hi))
    have he : prevPlace (P := P) ⟨c, a.pos (i + 1)⟩ = ⟨c, a.pos i⟩ := by
      change (⟨c, a.pos (i + 1) - 1⟩ : Σ c, Fin (P c)) = _
      rw [pos_eq_add, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right,
        pos_eq_add]
    rw [step _ hp (by rwa [he]), he, ih (by omega) h]

include step in
/-- A covered arc has the label of its head ([WL] `def:groups-of-step`). -/
theorem eq_head_of_mem_places {I : Σ c, CyclicArc (P c)}
    (hs : (places I : Set _) ⊆ S) {p} (hp : p ∈ places I) : f p = f (head I) := by
  rcases I with ⟨c, a⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hp
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 (show x ∈ a.positions from hx)
  exact eq_head_of_pos_mem step hs hi.le (hs (mem_places_mk.2 (pos_mem_positions hi)))

include step in
/-- Two pieces on a loop have the same label if the intervening gap is
covered ([WL] `def:groups-of-step`). This includes the empty gap. -/
theorem eq_head_of_arcGap_subset [DecidableEq κ] {a b : CyclicArc (P c)}
    (ha : 0 < a.len) (hb : 0 < b.len)
    (sa : (places (P := P) ⟨c, a⟩ : Set _) ⊆ S)
    (sb : (places (P := P) ⟨c, b⟩ : Set _) ⊆ S)
    (hg : (arcGap (some ⟨c, a⟩) (some ⟨c, b⟩) : Set _) ⊆ S) :
    f ⟨c, a.start⟩ = f ⟨c, b.start⟩ := by
  rw [arcGap_some_some] at hg
  by_cases hd : Disjoint a.positions b.positions
  · rw [ite_eq_left hd] at hg
    have after {x y : CyclicArc (P c)} (hy : 0 < y.len)
        (sx : (places (P := P) ⟨c, x⟩ : Set _) ⊆ S)
        (sy : (places (P := P) ⟨c, y⟩ : Set _) ⊆ S)
        (sg : (places (P := P) ⟨c, gapAfter x y⟩ : Set _) ⊆ S) :
        f ⟨c, x.start⟩ = f ⟨c, y.start⟩ := by
      have he : (⟨c, (gapAfter x y).pos (gapAfter x y).len⟩ : Σ c, Fin (P c)) ∈ S := by
        rw [pos_len_gapAfter]
        exact sy (head_mem_places hy)
      have hs : (⟨c, x.pos x.len⟩ : Σ c, Fin (P c)) ∈ S := by
        rcases (gapAfter x y).len.eq_zero_or_pos with h | h
        · rwa [h, pos_zero, start_gapAfter] at he
        exact sg (head_mem_places h)
      have eq := eq_head_of_pos_mem step sg le_rfl he
      rw [pos_len_gapAfter, start_gapAfter] at eq
      exact (eq.trans (eq_head_of_pos_mem step sx le_rfl hs)).symm
    rcases shorterGap_eq_or a b with h | h <;> rw [h] at hg
    · exact after hb sa sb hg
    exact (after ha sb sa hg).symm
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.1 hd
  exact (eq_head_of_mem_places step sa (mem_places_mk.2 hx)).symm.trans
    (eq_head_of_mem_places step sb (mem_places_mk.2 hy))

/-- A full interval covers each place on its loop ([WL] `def:groups-of-step`). -/
theorem mem_places_of_len_eq {I : Σ c, CyclicArc (P c)} (hl : I.2.len = P I.1)
    {p : Σ c, Fin (P c)} (hp : p.1 = I.1) : p ∈ places I := by
  rcases I with ⟨i, a⟩
  rcases p with ⟨j, x⟩
  obtain rfl : j = i := hp
  exact mem_places_mk.2 (mem_positions_iff_val_sub_lt.2 (hl.symm ▸ Fin.isLt _))

/-- To prove that the hull adds nothing it suffices, on a single incompletely
covered loop, to propagate any label constant across covered neighbours
([WL] `def:groups-of-step`). -/
theorem hullPlaces_eq_of_constant
    (h : ∀ i, (∀ p ∈ S, p.1 = i) → ∀ x : Fin (P i), ⟨i, x⟩ ∉ S →
      ∀ F : (Σ c, Fin (P c)) → (Σ c, CyclicArc (P c)),
      (∀ p ∈ S, prevPlace p ∈ S → F p = F (prevPlace p)) →
      ∀ p ∈ S, ∀ q ∈ S, F p = F q) :
    hullPlaces S = S := by
  classical
  cases he : loopHull S with
  | none => exact hullPlaces_of_loopHull_eq_none he
  | some I =>
    have one := (fst_eq_and_eq_hull_of_loopHull_eq_some he).1
    have sub := subset_hullPlaces S
    rw [hullPlaces_of_loopHull_eq_some he] at sub ⊢
    by_cases hall : ∀ x, (⟨I.1, x⟩ : Σ c, Fin (P c)) ∈ S
    · refine Set.Subset.antisymm ?_ sub
      rintro ⟨i, x⟩ hx
      obtain rfl : i = I.1 := fst_eq_of_mem_places hx
      exact hall x
    obtain ⟨x, hx⟩ := not_forall.1 hall
    let F p := if hp : p ∈ S then (exists_mem_maximalArcSet (E := ∅) hp).choose else I
    have spec p (hp : p ∈ S) : F p ∈ maximalArcSet S ∅ ∧ p ∈ places (F p) := by
      simp only [F, dite_eq_left hp]
      exact (exists_mem_maximalArcSet (E := ∅) hp).choose_spec
    have step p (hp : p ∈ S) (hq : prevPlace p ∈ S) : F p = F (prevPlace p) := by
      obtain ⟨hi, hp'⟩ := spec p hp
      obtain ⟨hj, hq'⟩ := spec _ hq
      by_contra hn
      apply disjoint_left.1 (pairwiseDisjoint_maximalArcSet hi hj hn) _ hq'
      rcases (F p).2.len_le.eq_or_lt with hl | hl
      · exact mem_places_of_len_eq hl (fst_eq_of_mem_places (q := p) hp')
      exact (head_eq_or_prevPlace_mem hp').resolve_left fun e ↦
        prevPlace_head_notMem_of_mem_maximalArcSet hi hl (e.symm ▸ hq)
    have h₀ := start_mem_of_loopHull_eq_some he
    have hJ := (spec (head I) h₀).1
    generalize hj : F (head I) = J at hJ
    have hs : S ⊆ (places J : Set _) := by
      intro p hp
      rw [← hj, h _ one x hx F step (head I) h₀ p hp]
      exact (spec p hp).2
    rcases J with ⟨j, a⟩
    obtain rfl : I.1 = j := fst_eq_of_mem_places (hs h₀)
    have le := len_le_of_loopHull_eq_some he hs
    have hsub := coe_subset.1 (hJ.2.1.trans sub)
    have eq := eq_of_subset_of_card_le hsub (by rw [card_places, card_places]; exact le)
    exact Set.Subset.antisymm (eq ▸ hJ.2.1) sub

end CyclicArc

open CyclicArc

namespace TermConstituent

variable {C : CubeSystem} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}
  {Inc : TermGroup C γ hk → TermGroup C γ hk → Prop}
  {u v : TermConstituent γ hk hk'}

/-- Each tie supplies two constituent arcs, possibly absent for cross groups,
whose gap is among the added places ([WL] `def:groups-of-step`). -/
theorem exists_arcGap_subset_of_tie (h : Tie Inc u v) :
    ∃ I ∈ loopArcs u, ∃ J ∈ loopArcs v, (arcGap I J : Set _) ⊆ directedGap Inc u v := by
  rcases u with ((W | o) | M) <;> rcases v with ((V | w) | N) <;> simp only [Tie] at h
  · obtain ⟨q, hq, e⟩ := h
    exact ⟨_, ⟨q, hq, rfl⟩, _, Set.mem_singleton _, fun _ hp ↦
      Set.mem_iUnion₂.2 ⟨q, hq, Set.mem_iUnion.2 ⟨e, hp⟩⟩⟩
  · exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, Set.Subset.rfl⟩
  · obtain ⟨q, hq, e⟩ := h
    exact ⟨_, Set.mem_singleton _, _, ⟨q, hq, rfl⟩, fun _ hp ↦
      Set.mem_iUnion₂.2 ⟨q, hq, Set.mem_iUnion.2 ⟨e, hp⟩⟩⟩
  · exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, Set.Subset.rfl⟩

/-- On a single loop every arc option represented by a constituent
is a nonempty arc of this loop ([WL] `def:groups-of-step`). -/
theorem exists_loopArc_of_one_loop
    {c : κ} (h : ∀ p ∈ pieces Inc u, p.1 = c) (hn : (pieces Inc u).Nonempty)
    {I} (hi : I ∈ loopArcs u) :
    ∃ a : CyclicArc (γ c).length, I = some ⟨c, a⟩ ∧ 0 < a.len ∧
      (places (P := fun i ↦ (γ i).length) ⟨c, a⟩ : Set _) ⊆ pieces Inc u := by
  have old (W : TermGroup C γ hk) (hi : W.2.loopArc = I)
      (hw : (W.2.places : Set _) ⊆ pieces Inc u) :
      ∃ a : CyclicArc (γ c).length, I = some ⟨c, a⟩ ∧ 0 < a.len ∧
        (places (P := fun i ↦ (γ i).length) ⟨c, a⟩ : Set _) ⊆ pieces Inc u := by
    have one J (hj : J ∈ W.2.intervals) : J.1 = c :=
      h _ (hw (W.2.places_subset_of_mem hj (head_mem_places (W.2.len_pos J hj))))
    obtain ⟨⟨i, a⟩, ha⟩ := W.2.intervals_nonempty
    obtain rfl : i = c := one _ ha
    have eq := W.2.subsingleton_of_forall_fst_eq fun J hj K hk ↦
      (one _ hj).trans (one _ hk).symm
    exact ⟨a, hi.symm.trans (InsertionGroup.loopArc_eq_some_iff.2
      (eq_singleton_iff_unique_mem.2 ⟨ha, fun _ hj ↦ eq hj ha⟩)), W.2.len_pos _ ha,
      fun _ hp ↦ hw (W.2.places_subset_of_mem ha hp)⟩
  rcases u with ((W | o) | M)
  · exact old W (Eq.symm hi) Set.Subset.rfl
  · obtain ⟨W, hW, e⟩ := hi
    exact old W e fun _ hx ↦ .inl (Set.mem_iUnion₂.2 ⟨W, hW, hx⟩)
  change M.pieces.Nonempty at hn
  cases he : M.loopArc with
  | none =>
    rw [MarkedConstituent.pieces, hullPlaces_of_loopHull_eq_none he] at hn
    obtain ⟨⟨i, x⟩, hx⟩ := hn
    have one p (hp : p ∈ M.occupied) := h p (M.occupied_subset_pieces hp)
    obtain rfl : i = c := one _ hx
    have he' : M.loopArc.isSome := isSome_loopHull_iff.2 ⟨i, ⟨x, hx⟩, one⟩
    simp [he] at he'
  | some J =>
    rcases J with ⟨i, a⟩
    obtain rfl : i = c := h _ (M.occupied_subset_pieces
      (MarkedConstituent.start_mem_of_loopArc_eq_some he))
    have hs := MarkedConstituent.pieces_eq_of_loopArc_eq_some he
    rw [hs] at hn
    have hlen := card_pos.2 (coe_nonempty.1 hn)
    rw [card_places] at hlen
    exact ⟨a, Eq.trans hi he, hlen, hs.symm.subset⟩

/-- A start candidate belongs to an arc of the constituent on a single
loop ([WL] `def:groups-of-step`). -/
theorem exists_loopArc_of_startsOf {c : κ} (h : ∀ p ∈ pieces Inc u, p.1 = c)
    (hn : (pieces Inc u).Nonempty) {p} (hp : p ∈ startsOf u) :
    ∃ I, some I ∈ loopArcs u ∧ p ∈ places I := by
  have key := fun {I} (hi : I ∈ loopArcs u) ↦ exists_loopArc_of_one_loop h hn hi
  have old {W : TermGroup C γ hk} (hp : p ∈ head '' (W.2.intervals : Set _))
      (hi : W.2.loopArc ∈ loopArcs u) : ∃ I, some I ∈ loopArcs u ∧ p ∈ places I := by
    obtain ⟨a, ha, -, -⟩ := key hi
    obtain ⟨J, hj, rfl⟩ := hp
    refine ⟨J, ?_, head_mem_places (W.2.len_pos J hj)⟩
    have e := mem_singleton.1 (InsertionGroup.loopArc_eq_some_iff.1 ha ▸ mem_coe.1 hj)
    rw [e, ← ha]
    exact hi
  rcases u with ((W | o) | M)
  · exact old (W := W) hp (Set.mem_singleton _)
  · obtain ⟨W, hw, hp⟩ := Set.mem_iUnion₂.1 hp
    exact old (W := W) hp ⟨W, hw, rfl⟩
  obtain ⟨a, ha, -, -⟩ := key (I := M.loopArc) (Set.mem_singleton _)
  exact ⟨_, ha.symm, subset_places_of_loopHull_eq_some ha hp.1⟩

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)}
  {s : Finset (TermConstituent γ t.label.ord_le hk')}
  {IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop}
  (ht : IsTerm F.Incompatible F.IsReferenceCluster IsVac s)
  (hne : ∀ u ∈ s, (pieces F.Incompatible u).Nonempty)

include ht hne in
/-- On one loop the hull adds no places to a merge class
([WL] `def:groups-of-step`, `lem:group-covering`(iii)). -/
theorem hullPlaces_arcSet_of_isMergeConnected
    (hc : s.IsMergeConnected (mergeData F.Incompatible).merging) :
    hullPlaces ((mergeData F.Incompatible).arcSet s) = (mergeData F.Incompatible).arcSet s := by
  classical
  apply hullPlaces_eq_of_constant
  intro c one x hx f step
  let D := mergeData (hk' := hk') F.Incompatible
  let S := D.arcSet s
  -- Give each loop arc the label of its head. A tie equates the two labels.
  let val := fun I : Option (Σ i, CyclicArc (γ i).length) ↦ I.elim (f ⟨c, x⟩) (f ∘ head)
  have sub u (hu : u ∈ s) : pieces F.Incompatible u ⊆ S :=
    ArcMergeData.pieces_subset_arcSet (D := D) hu
  have loop u (hu : u ∈ s) p hp := one p (sub u hu hp)
  have bridge u (hu : u ∈ s) v (hv : v ∈ s) I (hi : I ∈ loopArcs u) J (hj : J ∈ loopArcs v)
      (hg : (arcGap I J : Set _) ⊆ S) : val I = val J := by
    obtain ⟨a, rfl, ha, sa⟩ := exists_loopArc_of_one_loop (loop u hu) (hne u hu) hi
    obtain ⟨b, rfl, hb, sb⟩ := exists_loopArc_of_one_loop (loop v hv) (hne v hv) hj
    exact eq_head_of_arcGap_subset step ha hb (sa.trans (sub u hu)) (sb.trans (sub v hv)) hg
  -- The several groups encoded in one occurrence have a common label.
  let label (u : TermConstituent γ t.label.ord_le hk') := val '' loopArcs u
  have uniq u (hu : u ∈ s) : (label u).Subsingleton := by
    rintro _ ⟨I, hi, rfl⟩ _ ⟨J, hj, rfl⟩
    rcases u with ((W | o) | M)
    · exact congrArg val (Eq.trans hi (Eq.symm hj))
    · obtain ⟨q, hq, rfl⟩ := hi
      obtain ⟨r, hr, rfl⟩ := hj
      have cl := (ht.isValidConstituent_inl_inr hu).2.1
      refine cl.rel (Setoid.ker fun q ↦ val q.2.loopArc) ?_ hq hr
      exact fun i hᵢ j hⱼ hij ↦ bridge _ hu _ hu _ ⟨i, hᵢ, rfl⟩ _ ⟨j, hⱼ, rfl⟩
        fun _ hp ↦ sub _ hu (.inr (Set.mem_iUnion₂.2 ⟨i, hᵢ, Set.mem_iUnion₂.2
          ⟨j, hⱼ, Set.mem_iUnion.2 ⟨hij, hp⟩⟩⟩))
    exact congrArg val (Eq.trans hi (Eq.symm hj))
  have join u (hu : u ∈ s) v (hv : v ∈ s) z (hz : z ∈ label u) (hz' : z ∈ label v) :
      label u = label v :=
    Set.Subset.antisymm (fun _ hi ↦ (uniq u hu hi hz).symm ▸ hz')
      (fun _ hj ↦ (uniq v hv hj hz').symm ▸ hz)
  have tied u (hu : u ∈ s) v (hv : v ∈ s) (e : Tie F.Incompatible u v)
      (hg : directedGap F.Incompatible u v ⊆ S) : label u = label v := by
    obtain ⟨I, hi, J, hj, hij⟩ := exists_arcGap_subset_of_tie e
    exact join u hu v hv _ ⟨I, hi, bridge u hu v hv I hi J hj (hij.trans hg)⟩ ⟨J, hj, rfl⟩
  -- Trace back through the maximal interval of the smaller arc set. Its
  -- head is supplied by a constituent, since even the whole class misses x.
  have trace {U} (hs : U ⊆ (s : Set _)) {p} (hp : p ∈ D.arcSet U) :
      ∃ u ∈ U, f p ∈ label u := by
    obtain ⟨I, hi, hp'⟩ := exists_mem_maximalArcSet (E := ∅) hp
    have si := hi.2.1.trans (D.arcSet.monotone hs)
    have hl : I.2.len < (γ I.1).length := by
      refine I.2.len_le.lt_of_ne fun e ↦ hx (si (mem_places_of_len_eq e ?_))
      exact ((one p (D.arcSet.monotone hs hp)).symm.trans (fst_eq_of_mem_places hp'))
    obtain ⟨u, hu, h⟩ := exists_mem_startsOf_of_mem_arcSet (hi.2.1 (head_mem_places hi.1))
      (prevPlace_head_notMem_of_mem_maximalArcSet hi hl)
    obtain ⟨J, hj, hm⟩ := exists_loopArc_of_startsOf (loop _ (hs hu)) (hne _ (hs hu)) h
    obtain ⟨a, e, _, sa⟩ := exists_loopArc_of_one_loop (loop _ (hs hu)) (hne _ (hs hu)) hj
    obtain rfl := Option.some.inj e
    exact ⟨u, hu, _, hj, ((eq_head_of_mem_places step si hp').trans
      (eq_head_of_mem_places step (sa.trans (sub _ (hs hu))) hm)).symm⟩
  -- Equal labels define a merge-closed equivalence relation.
  have closed : s.IsMergeClosed D.merging (Setoid.ker label) := by
    apply ArcMergeData.isMergeClosed_merging
    · intro u hu v hv e
      have hg := ArcMergeData.gap_subset_arcSet (D := D) hu hv e
      rcases (ties_adj _).1 e with ⟨-, h | h⟩
      · exact tied u hu v hv h (Set.Subset.trans Set.subset_union_left hg)
      exact (tied v hv u hu h (Set.Subset.trans Set.subset_union_right hg)).symm
    intro u _ v _ h
    obtain ⟨p, hp, hq⟩ := Set.not_disjoint_iff.1 h
    obtain ⟨i, ⟨hi, hui⟩, hpi⟩ := trace (U := {z | z ∈ s ∧ label u = label z})
      (fun _ h ↦ h.1) hp
    obtain ⟨j, ⟨hj, hvj⟩, hpj⟩ := trace (U := {z | z ∈ s ∧ label v = label z})
      (fun _ h ↦ h.1) hq
    exact Eq.trans hui ((join i hi j hj _ hpi hpj).trans (Eq.symm hvj))
  intro p hp q hq
  obtain ⟨i, hi, hpi⟩ := trace (Set.Subset.refl _) hp
  obtain ⟨j, hj, hqj⟩ := trace (Set.Subset.refl _) hq
  have e : label i = label j := Setoid.le_def.1 (mergeSetoid_le closed) (hc.2 i hi j hj)
  exact uniq j hj (e ▸ hpi) hqj

end TermConstituent

end CoreLean.WilsonLoop
