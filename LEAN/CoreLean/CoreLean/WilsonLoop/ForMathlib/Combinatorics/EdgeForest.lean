module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Order.Lattice.Nat

/-!
# Rooted forests of edges of a multigraph

A multigraph is given here by a map `e : β → Sym2 V` which assigns to each edge its unordered pair
of ends.  A set `T` of edges is a *forest which spans a set `A` of vertices and is rooted outside
`A`* (`EdgeForest e A T`) if every vertex of `A` has a parent edge in `T`, which joins it to its
parent, the parent lies outside `A` or lower in the forest, and every edge of `T` is the parent
edge of a vertex of `A`.  It is the structure on which one solves, along the forest from the roots,
a system of equations with one equation for each edge of `T` between the values at its two ends and
prescribed values outside `A`: there is exactly one solution (`EdgeForest.existsUnique_transport`).
For the action of the functions `V → K` on the functions `β → K` of a group `K`, the gauge
transformations of a gauge field, this fixes a gauge (`EdgeForest.existsUnique_mul_mul_inv_eq`).

A set of edges is such a forest as soon as it joins every vertex of `A` to a vertex outside `A` and
has no more edges than `A` has vertices (`EdgeForest.nonempty_of_reachable`).  This is how forests
are put together: it needs no choice of the parents, which change along a whole path when a tree is
hung up at a vertex other than its root.  The case used here is a family of trees, each of which is
joined by one link to a tree of lower rank or to a vertex outside all of them
(`EdgeForest.nonempty_iUnion`).

## Main definitions

* `EdgeForest e A T`: a forest of the edges `T` which spans `A` and is rooted outside `A`, with its
  parents, parent edges and heights.
* `EdgeForest.edgeGraph e T`: the simple graph on the vertices whose adjacent pairs are the ends of
  the edges of `T`.
* `EdgeForest.transport`: the solution of the equations of the edges, built from the roots.
* `EdgeForest.copy` keeps the same parents and heights on equal sets.
* `EdgeForest.comap` pulls a forest back along equivalences preserving the ends.
* `EdgeForest.map` maps a forest along a function injective on its vertices and their parents.

## Main statements

* `EdgeForest.induction`: induction along a forest from the roots.
* `EdgeForest.existsUnique_transport`, `EdgeForest.existsUnique_mul_mul_inv_eq`: the equations of
  the edges have exactly one solution with prescribed values outside `A`.
* `EdgeForest.ncard_eq`: `T` has as many edges as `A` has vertices.
* `EdgeForest.exists_notMem_reachable`: every vertex is joined to a root.
* `EdgeForest.reachable_root`: a tree which spans `S` joins every vertex of `S` to its root.
* `EdgeForest.nonempty_of_reachable`: the criterion by connectedness and the number of edges.
* `EdgeForest.nonempty_iUnion`: trees joined by links form a forest.

## Implementation notes

* Mathlib has acyclic simple graphs and trees (`SimpleGraph.IsAcyclic`, `SimpleGraph.IsTree`),
  arborescences of quivers (`Quiver.Arborescence`) and multigraphs with labelled edges
  (`Graph α β`).  The first have no parallel edges and no name for an edge other than its ends, the
  second fix the orientation of the edges towards the root, and for the third there are no forests.
  None has a set of roots.  Here the edges carry data and may point either way.
* The multigraph is given by `e : β → Sym2 V` and not by a `Graph V β`: in the uses all the elements
  of a type `β` of bonds are edges, whose ends are computed by a function, and only the set `T`
  varies.  Upstream's `CoreLean.TreeGraph` (`CoreLean/ClusterTreeGraph.lean`), on the tree-graph
  inequality, has the same encoding `ends : β → Sym2 α`, with finite sets of vertices and edges; its
  trees are the connected sets with one edge less than vertices, without roots or parents.
* The structure carries its parent function, which is explicit for the trees in use and on which
  `transport` recurses.
-/

@[expose] public section

variable {V β V' β' : Type*}

/-- **A forest of edges which spans a set `A` of vertices and is rooted outside `A`**, in the
multigraph whose edge `b : β` has the ends `e b`: every `x ∈ A` has a parent edge
`parentEdge x ∈ T`, which joins `x` to its parent `parent x`; the parent lies outside `A` or has a
smaller height; and every edge of `T` is the parent edge of a vertex of `A`. -/
structure EdgeForest (e : β → Sym2 V) (A : Set V) (T : Set β) where
  /-- The parent of a vertex of `A`. -/
  parent : V → V
  /-- The edge which joins a vertex of `A` to its parent. -/
  parentEdge : V → β
  /-- The height of a vertex, which decreases from a vertex of `A` to its parent in `A`. -/
  height : V → ℕ
  /-- The parent edges are edges of the forest. -/
  parentEdge_mem : ∀ x ∈ A, parentEdge x ∈ T
  /-- The parent edge of a vertex joins it to its parent. -/
  ends_parentEdge : ∀ x ∈ A, e (parentEdge x) = s(parent x, x)
  /-- The parent of a vertex is lower in the forest, unless it is a root. -/
  height_lt : ∀ x ∈ A, parent x ∈ A → height (parent x) < height x
  /-- Every edge of the forest is a parent edge. -/
  exists_parentEdge_eq : ∀ b ∈ T, ∃ x ∈ A, parentEdge x = b

namespace EdgeForest

/-! ### Induction from the roots -/

section Induction

variable {e : β → Sym2 V} {A : Set V} {T : Set β}

/-- A vertex of `A` is not its own parent. -/
theorem parent_ne (F : EdgeForest e A T) {x : V} (hx : x ∈ A) : F.parent x ≠ x := fun h ↦
  (F.height_lt x hx (h.symm ▸ hx)).ne (by rw [h])

/-- **Induction along a forest**: a property which holds at the vertices outside `A`, among them the
roots, and passes from the parent of a vertex of `A` to the vertex, holds at every vertex. -/
@[elab_as_elim]
protected theorem induction (F : EdgeForest e A T) {motive : V → Prop} (notMem : ∀ x ∉ A, motive x)
    (parent : ∀ x ∈ A, motive (F.parent x) → motive x) (x : V) : motive x := by
  induction hk : F.height x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hx : x ∈ A
    · refine parent x hx ?_
      by_cases hp : F.parent x ∈ A
      · exact ih _ (hk ▸ F.height_lt x hx hp) _ rfl
      · exact notMem _ hp
    · exact notMem x hx

end Induction

/-! ### The equations of the edges

The edges are oriented by maps `src`, `tgt` to the vertices with `e b = s(src b, tgt b)`; the
orientation is independent of the direction to the roots. -/

section Transport

variable {e : β → Sym2 V} {src tgt : β → V} {A : Set V} {T : Set β} (F : EdgeForest e A T)
  (he : ∀ b, e b = s(src b, tgt b)) {K : Type*} (φ : β → K ≃ K) (u₀ : V → K)

open Classical in
/-- The value at a vertex `x` which the equation `u (tgt b) = φ b (u (src b))` of its parent edge
`b` prescribes, as a function of the value at the parent. -/
noncomputable def step (tgt : β → V) (x : V) : K ≃ K :=
  if tgt (F.parentEdge x) = x then φ (F.parentEdge x) else (φ (F.parentEdge x)).symm

include he in
/-- The equation of the parent edge of `x` gives the value at `x` from the value at the parent. -/
theorem apply_tgt_parentEdge_iff {x : V} (hx : x ∈ A) (u : V → K) :
    u (tgt (F.parentEdge x)) = φ (F.parentEdge x) (u (src (F.parentEdge x))) ↔
      u x = F.step φ tgt x (u (F.parent x)) := by
  have hE := F.ends_parentEdge x hx
  rw [he, Sym2.eq_iff] at hE
  rw [step]
  rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h2, h1, h2]
  · rw [ite_eq_right (h2.trans_ne (F.parent_ne hx)), h1, h2, Equiv.eq_symm_apply, eq_comm]

open Classical in
/-- **The solution of the equations of the edges of a forest**, built from the roots: `u₀` outside
`A`, and the value which the equation of the parent edge prescribes on `A`. -/
noncomputable def transport (tgt : β → V) (x : V) : K :=
  if _ : x ∈ A then
    F.step φ tgt x (if _ : F.parent x ∈ A then transport tgt (F.parent x) else u₀ (F.parent x))
  else u₀ x
termination_by F.height x
decreasing_by exact F.height_lt x ‹_› ‹_›

/-- The solution is `u₀` outside `A`. -/
theorem transport_of_notMem {x : V} (hx : x ∉ A) : F.transport φ u₀ tgt x = u₀ x := by
  rw [transport, dite_eq_right hx]

/-- On `A` the solution is given by its value at the parent. -/
theorem transport_of_mem {x : V} (hx : x ∈ A) :
    F.transport φ u₀ tgt x = F.step φ tgt x (F.transport φ u₀ tgt (F.parent x)) := by
  rw [transport, dite_eq_left hx]
  split_ifs with hp
  · rfl
  · rw [F.transport_of_notMem φ u₀ hp]

include he in
/-- `transport` solves the equations of the edges of the forest. -/
theorem transport_tgt {b : β} (hb : b ∈ T) :
    F.transport φ u₀ tgt (tgt b) = φ b (F.transport φ u₀ tgt (src b)) := by
  obtain ⟨x, hx, rfl⟩ := F.exists_parentEdge_eq b hb
  exact (F.apply_tgt_parentEdge_iff he φ hx _).2 (F.transport_of_mem φ u₀ hx)

include he in
/-- `transport` is the only solution of the equations of the edges with the values `u₀` outside
`A`. -/
theorem eq_transport {u : V → K} (hu : ∀ x ∉ A, u x = u₀ x)
    (h : ∀ b ∈ T, u (tgt b) = φ b (u (src b))) : u = F.transport φ u₀ tgt := by
  refine funext (F.induction (fun x hx ↦ ?_) fun x hx ih ↦ ?_)
  · rw [hu x hx, F.transport_of_notMem φ u₀ hx]
  · rw [(F.apply_tgt_parentEdge_iff he φ hx u).1 (h _ (F.parentEdge_mem x hx)),
      F.transport_of_mem φ u₀ hx, ih]

include F he in
/-- **The equations of the edges of a forest have exactly one solution with prescribed values at
the roots**: for bijections `φ b` of `K`, there is exactly one `u : V → K` which equals `u₀` outside
`A` and satisfies `u (tgt b) = φ b (u (src b))` for every edge `b ∈ T`. -/
theorem existsUnique_transport :
    ∃! u : V → K, (∀ x ∉ A, u x = u₀ x) ∧ ∀ b ∈ T, u (tgt b) = φ b (u (src b)) :=
  ⟨F.transport φ u₀ tgt,
    ⟨fun _ hx ↦ F.transport_of_notMem φ u₀ hx, fun _ hb ↦ F.transport_tgt he φ u₀ hb⟩,
    fun _ hu ↦ F.eq_transport he φ u₀ hu.1 hu.2⟩

include F he in
/-- **A forest fixes a gauge**: for functions `U`, `W` on the edges with values in a group, there is
exactly one `u : V → K` which equals `u₀` outside `A` and whose gauge transform
`u (src b) * U b * (u (tgt b))⁻¹` of `U` equals `W` on the edges of the forest. -/
theorem existsUnique_mul_mul_inv_eq {K : Type*} [Group K] (U W : β → K) (u₀ : V → K) :
    ∃! u : V → K, (∀ x ∉ A, u x = u₀ x) ∧ ∀ b ∈ T, u (src b) * U b * (u (tgt b))⁻¹ = W b := by
  have h (u : V → K) (b : β) : u (src b) * U b * (u (tgt b))⁻¹ = W b ↔
      u (tgt b) = ((Equiv.mulRight (U b)).trans (Equiv.mulLeft (W b)⁻¹)) (u (src b)) := by
    rw [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft, mul_inv_eq_iff_eq_mul,
      eq_inv_mul_iff_mul_eq, eq_comm]
  simp only [h]
  exact F.existsUnique_transport he _ u₀

end Transport

/-! ### The graph of a set of edges -/

variable {e : β → Sym2 V} {e' : β' → Sym2 V'} {A S : Set V} {T T' : Set β}

/-- **The simple graph of a set `T` of edges**: two vertices are adjacent if they are distinct and
the ends of an edge of `T`. -/
def edgeGraph (e : β → Sym2 V) (T : Set β) : SimpleGraph V := SimpleGraph.fromEdgeSet (e '' T)

theorem edgeGraph_adj {x y : V} : (edgeGraph e T).Adj x y ↔ (∃ b ∈ T, e b = s(x, y)) ∧ x ≠ y := by
  simp [edgeGraph]

theorem edgeGraph_mono (h : T ⊆ T') : edgeGraph e T ≤ edgeGraph e T' :=
  SimpleGraph.fromEdgeSet_mono (Set.image_mono h)

/-- The ends of an edge of `T` are joined in its graph. -/
theorem edgeGraph_reachable_of_mem {b : β} (hb : b ∈ T) {x y : V} (h : e b = s(x, y)) :
    (edgeGraph e T).Reachable x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact .rfl
  · exact (edgeGraph_adj.2 ⟨⟨b, hb, h⟩, hxy⟩).reachable

/-- A path of edges of `T` which starts in a set that contains the ends of the edges of `T` stays
in this set. -/
theorem mem_of_edgeGraph_reachable (hT : ∀ b ∈ T, ∀ x ∈ e b, x ∈ S) {x y : V} (hx : x ∈ S)
    (h : (edgeGraph e T).Reachable x y) : y ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih =>
    obtain ⟨⟨b, hb, hbe⟩, -⟩ := edgeGraph_adj.1 hadj
    exact ih (hT b hb _ (hbe ▸ Sym2.mem_mk_right _ _))

/-- Every vertex is joined by the edges of the forest to a vertex outside `A`, the root of its
tree. -/
theorem exists_notMem_reachable (F : EdgeForest e A T) (x : V) :
    ∃ y ∉ A, (edgeGraph e T).Reachable x y := by
  induction x using F.induction with
  | notMem x hx => exact ⟨x, hx, .rfl⟩
  | parent x hx ih =>
    obtain ⟨y, hy, hpy⟩ := ih
    exact ⟨y, hy, (edgeGraph_reachable_of_mem (F.parentEdge_mem x hx)
      ((F.ends_parentEdge x hx).trans Sym2.eq_swap)).trans hpy⟩

/-- **A tree which spans `S`, with its root `r ∈ S`, joins every vertex of `S` to its root.** -/
theorem reachable_root {r : V} (F : EdgeForest e (S \ {r}) T) (hT : ∀ b ∈ T, ∀ x ∈ e b, x ∈ S)
    {x : V} (hx : x ∈ S) : (edgeGraph e T).Reachable x r := by
  obtain ⟨y, hy, hxy⟩ := F.exists_notMem_reachable x
  have : y = r := by simpa [mem_of_edgeGraph_reachable hT hx hxy] using hy
  exact this ▸ hxy

/-- The ends of a parent edge determine the child. Reversing the roles of parent and child
would contradict the decrease of height (Core, remark after `def:box-fluctuation`). -/
theorem injOn_ends_parentEdge (F : EdgeForest e A T) : Set.InjOn (e ∘ F.parentEdge) A := by
  intro x hx y hy hxy
  have h := (F.ends_parentEdge x hx).symm.trans (hxy.trans (F.ends_parentEdge y hy))
  rw [Sym2.eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · have hx' := F.height_lt x hx (h1 ▸ hy)
    have hy' := F.height_lt y hy (h2 ▸ hx)
    rw [h1] at hx'
    rw [← h2] at hy'
    exact absurd hx' hy'.not_gt

/-- Distinct vertices of `A` have distinct parent edges. -/
theorem injOn_parentEdge (F : EdgeForest e A T) : Set.InjOn F.parentEdge A :=
  fun _ hx _ hy h ↦ F.injOn_ends_parentEdge hx hy (congrArg e h)

/-- Every edge has an end in the spanned set, as used for the slice of
`def:box-background`(ii). -/
theorem exists_mem_ends_of_mem (F : EdgeForest e A T) {b : β} (hb : b ∈ T) :
    ∃ x ∈ e b, x ∈ A := by
  obtain ⟨x, hx, rfl⟩ := F.exists_parentEdge_eq b hb
  exact ⟨x, by simp [F.ends_parentEdge x hx], hx⟩

/-- The edges of a forest are the parent edges of the vertices which it spans. -/
theorem image_parentEdge (F : EdgeForest e A T) : F.parentEdge '' A = T :=
  Set.Subset.antisymm (Set.image_subset_iff.2 F.parentEdge_mem) F.exists_parentEdge_eq

/-- **A forest has as many edges as vertices outside its roots.** -/
theorem ncard_eq (F : EdgeForest e A T) : T.ncard = A.ncard := by
  rw [← F.image_parentEdge, F.injOn_parentEdge.ncard_image]

/-- **A set of edges which joins every vertex of a set `A` to a vertex outside `A`, and has
no more edges than `A` has vertices, is a forest which spans `A` and is rooted outside `A`.**  The
height of a vertex is the least length of a path which leads out of `A`, and its parent is the next
vertex of such a path. -/
theorem nonempty_of_reachable [Nonempty β] (hT : T.Finite)
    (h : ∀ x ∈ A, ∃ y ∉ A, (edgeGraph e T).Reachable x y) (hcard : T.ncard ≤ A.ncard) :
    Nonempty (EdgeForest e A T) := by
  -- the lengths of the paths which lead from `x` out of `A`
  let D : V → Set ℕ := fun x ↦ {k | ∃ y ∉ A, ∃ p : (edgeGraph e T).Walk x y, p.length = k}
  have key : ∀ x, ∃ z b, x ∈ A → b ∈ T ∧ e b = s(z, x) ∧ sInf (D z) < sInf (D x) := by
    intro x
    by_cases hx : x ∈ A
    swap
    · exact ⟨x, Classical.arbitrary β, fun h ↦ absurd h hx⟩
    obtain ⟨y, hy, ⟨p⟩⟩ := h x hx
    obtain ⟨y, hy, p, hp⟩ : sInf (D x) ∈ D x := Nat.sInf_mem ⟨_, y, hy, p, rfl⟩
    cases p with
    | nil => exact absurd hx hy
    | cons hadj q =>
      obtain ⟨⟨b, hb, hbe⟩, -⟩ := edgeGraph_adj.1 hadj
      refine ⟨_, b, fun _ ↦ ⟨hb, hbe.trans Sym2.eq_swap, ?_⟩⟩
      rw [← hp, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le (Nat.sInf_le ⟨y, hy, q, rfl⟩)
  choose parent parentEdge hmem hends hlt using key
  -- the parent edges form a forest, which has as many edges as `T`
  let F : EdgeForest e A (parentEdge '' A) :=
    ⟨parent, parentEdge, fun x ↦ sInf (D x), fun x hx ↦ ⟨x, hx, rfl⟩, hends, fun x hx _ ↦ hlt x hx,
      fun _ hb ↦ hb⟩
  have hT' : parentEdge '' A = T :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 hmem) (hcard.trans F.ncard_eq.ge) hT
  exact ⟨hT' ▸ F⟩

/-! ### Changing the vertex and edge sets, images and unions of forests -/

/-- A forest on equal sets with the same parents and heights (Core, `def:box-background`(ii)). -/
@[simps parent parentEdge height]
def copy (F : EdgeForest e A T) {A' : Set V} {T' : Set β} (hA : A' = A) (hT : T' = T) :
    EdgeForest e A' T' where
  parent := F.parent
  parentEdge := F.parentEdge
  height := F.height
  parentEdge_mem := by subst hA hT; exact F.parentEdge_mem
  ends_parentEdge := by subst hA; exact F.ends_parentEdge
  height_lt := by subst hA; exact F.height_lt
  exists_parentEdge_eq := by subst hA hT; exact F.exists_parentEdge_eq

/-- Pull a forest back along equivalences of vertices and edges preserving the ends. This
includes the lattice symmetries of `def:box-background`(ii) and `def:box-fluctuation`(ii). -/
@[simps parent parentEdge height]
def comap (F : EdgeForest e A T) (f : V' ≃ V) (g : β' ≃ β)
    (hfg : ∀ b, e (g b) = (e' b).map f) : EdgeForest e' (f ⁻¹' A) (g ⁻¹' T) where
  parent x := f.symm (F.parent (f x))
  parentEdge x := g.symm (F.parentEdge (f x))
  height x := F.height (f x)
  parentEdge_mem x hx := by simpa using F.parentEdge_mem _ hx
  ends_parentEdge x hx := by
    apply Sym2.map.injective f.injective
    rw [← hfg, Equiv.apply_symm_apply, F.ends_parentEdge _ hx, Sym2.map_mk,
      Equiv.apply_symm_apply]
  height_lt x hx hp := by simpa using F.height_lt _ hx (by simpa using hp)
  exists_parentEdge_eq b hb := by
    obtain ⟨y, hy, hyb⟩ := F.exists_parentEdge_eq _ hb
    exact ⟨f.symm y, by simpa using hy, by simp [hyb]⟩

/-- Map a forest along a map injective on the spanned vertices and their parents, with
an edge map preserving the ends on `T` (Core, `def:box-fluctuation`(iii)). -/
@[simps]
noncomputable def map [Nonempty V] (F : EdgeForest e A T) {f : V → V'}
    (hf : Set.InjOn f (A ∪ F.parent '' A)) {g : β → β'} (hfg : ∀ b ∈ T, e' (g b) = (e b).map f) :
    EdgeForest e' (f '' A) (g '' T) where
  parent y := f (F.parent (Function.invFunOn f (A ∪ F.parent '' A) y))
  parentEdge y := g (F.parentEdge (Function.invFunOn f (A ∪ F.parent '' A) y))
  height y := F.height (Function.invFunOn f (A ∪ F.parent '' A) y)
  parentEdge_mem := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.leftInvOn_invFunOn (Or.inl hx)]
    exact Set.mem_image_of_mem _ (F.parentEdge_mem x hx)
  ends_parentEdge := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.leftInvOn_invFunOn (Or.inl hx), hfg _ (F.parentEdge_mem x hx),
      F.ends_parentEdge x hx, Sym2.map_mk]
  height_lt := by
    rintro _ ⟨x, hx, rfl⟩ hp
    rw [hf.leftInvOn_invFunOn (Or.inl hx)] at hp ⊢
    have hmem : F.parent x ∈ A ∪ F.parent '' A := Or.inr (Set.mem_image_of_mem _ hx)
    rw [hf.leftInvOn_invFunOn hmem]
    exact F.height_lt x hx (hf.mem_of_mem_image Set.subset_union_left hmem hp)
  exists_parentEdge_eq := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨x, hx, rfl⟩ := F.exists_parentEdge_eq b hb
    exact ⟨f x, Set.mem_image_of_mem f hx, by rw [hf.leftInvOn_invFunOn (Or.inl hx)]⟩

/-- Mapping a forest rooted at `r` commutes with removing the root from the spanned set
(Core, `def:box-fluctuation`(iii)). -/
theorem nonempty_map_sdiff_singleton {r : V} (F : EdgeForest e (S \ {r}) T) {f : V → V'}
    (hf : Set.InjOn f (insert r S ∪ F.parent '' (S \ {r}))) {g : β → β'}
    (hfg : ∀ b ∈ T, e' (g b) = (e b).map f) :
    Nonempty (EdgeForest e' (f '' S \ {f r}) (g '' T)) := by
  have : Nonempty V := ⟨r⟩
  have him := (hf.mono Set.subset_union_left).image_sdiff_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert r S))
  rw [Set.insert_sdiff_of_mem _ (Set.mem_singleton r), Set.image_insert_eq, Set.image_singleton,
    Set.insert_sdiff_of_mem _ (Set.mem_singleton (f r))] at him
  rw [← him]
  exact ⟨F.map (hf.mono (Set.union_subset_union (Set.sdiff_subset.trans
    (Set.subset_insert r S)) Set.Subset.rfl)) hfg⟩

/-- **Trees joined by links form a forest.**  Let the finite sets `S i` be pairwise disjoint, `T i`
a tree which spans `S i` with the root `r i`, and let a link `l i` join a vertex of `S i` to a
vertex which lies in none of the sets `S j` but those of lower rank.  Then the trees and the links
form a forest which spans `⋃ i, S i` and is rooted outside it.  The end of the link in `S i` need
not be the root `r i`. -/
theorem nonempty_iUnion [Nonempty β] {ι : Type*} [Finite ι] {S : ι → Set V} {T : ι → Set β}
    {r : ι → V} (F : ∀ i, EdgeForest e (S i \ {r i}) (T i)) (hr : ∀ i, r i ∈ S i)
    (hS : ∀ i, (S i).Finite)
    (hdisj : Pairwise (Function.onFun Disjoint S)) (hT : ∀ i, ∀ b ∈ T i, ∀ x ∈ e b, x ∈ S i)
    (l : ι → β) (rank : ι → ℕ)
    (hl : ∀ i, ∃ x ∈ S i, ∃ y, e (l i) = s(x, y) ∧ ∀ j, y ∈ S j → rank j < rank i) :
    Nonempty (EdgeForest e (⋃ i, S i) (⋃ i, insert (l i) (T i))) := by
  have := Fintype.ofFinite ι
  have hTfin (i : ι) : (T i).Finite :=
    (F i).image_parentEdge ▸ ((hS i).subset Set.sdiff_subset).image _
  have hTcard (i : ι) : (insert (l i) (T i)).ncard ≤ (S i).ncard := by
    refine (Set.ncard_insert_le _ _).trans ?_
    rw [(F i).ncard_eq, Set.ncard_sdiff_singleton_add_one (hr i) (hS i)]
  refine nonempty_of_reachable
    (Set.finite_iUnion fun i ↦ (hTfin i).insert _) ?_ ?_
  · -- a vertex of `S i` is joined to the link `l i`, which leads out or to a lower tree
    suffices ∀ k i, rank i = k → ∀ x ∈ S i, ∃ y ∉ ⋃ i, S i,
        (edgeGraph e (⋃ i, insert (l i) (T i))).Reachable x y by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact this _ i rfl x hi
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hk x hx
      obtain ⟨z, hz, y, hzy, hy⟩ := hl i
      have hTi : T i ⊆ ⋃ i, insert (l i) (T i) :=
        (Set.subset_insert _ _).trans (Set.subset_iUnion (fun i ↦ insert (l i) (T i)) i)
      have hxz : (edgeGraph e (⋃ i, insert (l i) (T i))).Reachable x z :=
        (((F i).reachable_root (hT i) hx).trans ((F i).reachable_root (hT i) hz).symm).mono
          (edgeGraph_mono hTi)
      have hxy := hxz.trans
        (edgeGraph_reachable_of_mem (Set.mem_iUnion.2 ⟨i, Set.mem_insert _ _⟩) hzy)
      by_cases hyS : y ∈ ⋃ i, S i
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hyS
        obtain ⟨w, hw, hyw⟩ := ih _ (hk ▸ hy j hj) j rfl y hj
        exact ⟨w, hw, hxy.trans hyw⟩
      · exact ⟨y, hyS, hxy⟩
  · calc (⋃ i, insert (l i) (T i)).ncard ≤ ∑ i, (insert (l i) (T i)).ncard :=
          Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ i, (S i).ncard := Finset.sum_le_sum fun i _ ↦ hTcard i
      _ = (⋃ i, S i).ncard := by
          rw [Set.ncard_iUnion_of_finite hS hdisj, finsum_eq_sum_of_fintype]

end EdgeForest
