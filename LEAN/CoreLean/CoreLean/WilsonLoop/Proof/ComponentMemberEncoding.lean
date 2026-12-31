module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsInIso
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.Proof.MarkedComponentContact

/-!
# The vertex sets of the components and members of a marked polymer

The count of [WL] `prop:rooted-sums`(v) bounds the sum over the polymers `M` with touched members
`T = 𝔅(M) ≠ ∅` which contain a cube `Δ₀` of the products `∏_P ω(P) ∏_{W ∈ T} ω(W)` over the
connected components `P` of `M` by the tree bound (`lem:tree-bound`(ii)) applied to "the graph of
all the connected unions `P` of cubes and all the groups `W` of the term": the connected
components of `M` and its touched members form a connected vertex set of that graph which
contains the component `P₀ ∋ Δ₀` and at least one member. This file transfers a rooted bound
over such typed vertex sets to the pairs `(M, T)`.

## Main definitions

* `Cubes.componentMemberSet U X T`: the connected components of `X`, as connected unions, and the
  members of `T` in `U`, a finite set of vertices of the typed graph.

## Main statements

* `Cubes.injOn_componentMemberSet`: a pair `(X, T)` with `T ⊆ U` is recovered from its vertex set.
* `MarkedConstituent.IsMarked.connected_induce_componentMemberSet`: the vertex set of a marked
  polymer and its touched members is connected in the typed graph ([WL] `prop:rooted-sums`(v)).
* `MarkedConstituent.rootedSumLE_polymer_touched`: a rooted bound over the connected typed vertex
  sets with a member bounds the rooted sums over the pairs `(M, T)` of the marked polymers with
  touched members `T ⊆ U`, of the products over the components of `M` and the members of `T`.

## Implementation notes

The vertices of the tree bound are the connected unions `{Q // Cubes.IsConn Q}` of cubes and the
members of a set `U` (in [WL] the groups of the term), two vertices on opposite sides being
adjacent when the union meets the dependence set of the member (`SimpleGraph.pointGraph` of the
cubes of the union and the cubes which meet the dependence set, intersected with the complete
bipartite graph). Forgetting the types (`Sum.map Subtype.val Subtype.val`) sends this graph to the
graph on all the finite sets of cubes and all the members, in which
`MarkedConstituent.IsMarked.connected_induce_components_meeting` proves the connectedness
(`SimpleGraph.comap_sumMap_pointGraph_inf_completeBipartiteGraph`,
`SimpleGraph.connected_induce_comap_iff`); the rooted bound is pulled back along the encoding by
`SimpleGraph.RootedSumLE.comap`. The
weights are arbitrary real numbers: the transfer is injective on the pairs, and no sign is used.
Distinct marked polymers with the same pair `(M, T)` give the same summand; the sum over them at
fixed `(M, T)` comes before this transfer.

## References

[WL] `lem:group-covering`(i), `lem:tree-bound`(ii), `prop:rooted-sums`(v).
-/

@[expose] public section

open Finset SimpleGraph

namespace CoreLean.WilsonLoop

/-! ### The typed vertex set of a polymer and its members -/

namespace Cubes

variable {m : ℕ} [NeZero m] {ι : Type*} {U : Set ι} {X : Finset (Fin 4 → ZMod m)} {T : Finset ι}

open Classical in
/-- **The vertex set of a union of cubes and a set of members** ([WL] `prop:rooted-sums`(v), the
vertices of `lem:tree-bound`(ii)): the connected components of `X`, as connected unions, and the
members of `T` which lie in `U`. -/
noncomputable def componentMemberSet (U : Set ι) (X : Finset (Fin 4 → ZMod m)) (T : Finset ι) :
    Finset ({Q : Finset (Fin 4 → ZMod m) // IsConn Q} ⊕ U) :=
  ((components X).subtype IsConn).disjSum (T.subtype (· ∈ U))

/-- The connected components of `X` are the left vertices of its vertex set. -/
theorem map_toLeft_componentMemberSet :
    (componentMemberSet U X T).toLeft.map (Function.Embedding.subtype _) = components X := by
  classical
  rw [componentMemberSet, toLeft_disjSum]
  exact subtype_map_of_mem fun _ ↦ isConn_of_mem_components

omit [NeZero m] in
/-- The members of `T` are the right vertices of its vertex set, if they lie in `U`. -/
theorem map_toRight_componentMemberSet (hT : ↑T ⊆ U) :
    (componentMemberSet U X T).toRight.map (Function.Embedding.subtype _) = T := by
  classical
  rw [componentMemberSet, toRight_disjSum]
  exact subtype_map_of_mem fun _ h ↦ hT h

/-- **The union of the left vertices of the vertex set of `X` is `X`.** -/
theorem biUnion_toLeft_componentMemberSet :
    (componentMemberSet U X T).toLeft.biUnion Subtype.val = X := by
  ext x
  conv_rhs => rw [← biUnion_components X, ← map_toLeft_componentMemberSet (U := U) (T := T)]
  simp [mem_biUnion]

/-- The product over the left vertices of the vertex set of `X` is the product over the connected
components of `X`. -/
theorem prod_toLeft_componentMemberSet {M : Type*} [CommMonoid M]
    (a : Finset (Fin 4 → ZMod m) → M) :
    ∏ Q ∈ (componentMemberSet U X T).toLeft, a Q.val = ∏ Q ∈ components X, a Q := by
  rw [← map_toLeft_componentMemberSet (U := U) (T := T), prod_map]
  rfl

omit [NeZero m] in
/-- The product over the right vertices of the vertex set of `(X, T)` is the product over `T`, if
`T` lies in `U`. -/
theorem prod_toRight_componentMemberSet {M : Type*} [CommMonoid M] (hT : ↑T ⊆ U) (b : ι → M) :
    ∏ W ∈ (componentMemberSet U X T).toRight, b W.val = ∏ W ∈ T, b W := by
  conv_rhs => rw [← map_toRight_componentMemberSet (X := X) hT, prod_map]
  rfl

/-- **Forgetting the types, the vertex set of `(X, T)` is the set of the connected components of
`X` and the members of `T`**, if `T` lies in `U`. -/
theorem image_sumMap_componentMemberSet (hT : ↑T ⊆ U) :
    Sum.map Subtype.val Subtype.val ''
        (↑(componentMemberSet U X T) : Set ({Q : Finset (Fin 4 → ZMod m) // IsConn Q} ⊕ U)) =
      ((components X).disjSum T : Set (Finset (Fin 4 → ZMod m) ⊕ ι)) := by
  ext (Q | W)
  · simpa [componentMemberSet, Sum.exists] using fun h ↦ isConn_of_mem_components (Y := Q) h
  · simpa [componentMemberSet, Sum.exists] using fun h ↦ hT (mem_coe.2 h)

/-- **A pair `(X, T)` with `T ⊆ U` is recovered from its vertex set.** -/
theorem injOn_componentMemberSet :
    Set.InjOn (fun z : Finset (Fin 4 → ZMod m) × Finset ι ↦ componentMemberSet U z.1 z.2)
      {z | ↑z.2 ⊆ U} := by
  rintro ⟨X, T⟩ hT ⟨X', T'⟩ hT' h
  have hX := congrArg (fun s ↦ s.toLeft.biUnion Subtype.val) h
  have hT'' := congrArg (fun s ↦ s.toRight.map (Function.Embedding.subtype (· ∈ U))) h
  simp only [biUnion_toLeft_componentMemberSet, map_toRight_componentMemberSet hT,
    map_toRight_componentMemberSet hT'] at hX hT''
  exact Prod.ext hX hT''

end Cubes

/-! ### The rooted sums over the polymers and their touched members -/

namespace MarkedConstituent

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {ι : Type*}

/-- **The vertex set of a marked polymer and its touched members is connected in the typed graph**
([WL] `prop:rooted-sums`(v): "It is connected, by the proof of `lem:group-covering`(i)"): in the
graph of the connected unions of cubes and the members of `U`, a union and a member being adjacent
when the union meets the dependence set of the member, the connected components of a marked
polymer and its touched members, if they lie in `U` and are touched, form a connected set. -/
theorem IsMarked.connected_induce_componentMemberSet {dep : ι → Finset (Site n)} {U : Set ι}
    {M : MarkedConstituent g G ι} (hgG : g.side ∣ G.side) (h : M.IsMarked dep)
    (ht : ∀ W ∈ M.touched, M.TouchesSites (dep W)) (hU : ↑M.touched ⊆ U) :
    ((pointGraph (Sum.elim Subtype.val fun W : ↥U ↦ G.meeting (dep W.val)) ⊓
      completeBipartiteGraph {Q : Finset G.Idx // Cubes.IsConn Q} ↥U).induce
        ↑(Cubes.componentMemberSet U M.polymer M.touched)).Connected := by
  have hΓ : (pointGraph (Sum.elim id fun W ↦ G.meeting (dep W)) ⊓
      completeBipartiteGraph _ _).comap (Sum.map Subtype.val Subtype.val) =
        pointGraph (Sum.elim Subtype.val fun W : ↥U ↦ G.meeting (dep W.val)) ⊓
          completeBipartiteGraph {Q : Finset G.Idx // Cubes.IsConn Q} ↥U := by
    rw [comap_sumMap_pointGraph_inf_completeBipartiteGraph _ Subtype.val_injective
      Subtype.val_injective, Sum.elim_comp_map]
    rfl
  rw [← hΓ, connected_induce_comap_iff (Sum.map_injective.2 ⟨Subtype.val_injective,
    Subtype.val_injective⟩), Cubes.image_sumMap_componentMemberSet hU]
  exact h.connected_induce_components_meeting hgG ht fun Q _ W _ hQW ↦ by
    simpa [not_disjoint_iff] using hQW

/-- **The transfer of the count of [WL] `prop:rooted-sums`(v) from vertex sets to pairs**: if the
rooted sums of the products `∏_P a(P) ∏_W b(W)` over the finite sets of connected unions `P` of
cubes and members `W ∈ U` which are connected in the graph in which a union and a member are
adjacent when the union meets the dependence set of the member, and which contain a member, are at
most `E` at the cubes of their unions, then so are the rooted sums of `∏_{P} a(P) ∏_{W ∈ T} b(W)`,
over the connected components `P` of `M`, over the pairs `(M, T)` of a marked polymer `M` and its
touched members `T ≠ ∅`, `T ⊆ U`, which touch the dependence sets of their members, at the cubes
of `M` ([WL] `lem:group-covering`(i): the vertex set of the pair is connected; the weights are
arbitrary real numbers). -/
theorem rootedSumLE_polymer_touched (dep : ι → Finset (Site n)) (U : Set ι)
    (a : Finset G.Idx → ℝ) (b : ι → ℝ) (E : ℝ) (hgG : g.side ∣ G.side)
    (h : RootedSumLE
      (fun s : Finset ({Q : Finset G.Idx // Cubes.IsConn Q} ⊕ ↥U) ↦ s.toLeft.biUnion Subtype.val)
      (fun s ↦ ((pointGraph (Sum.elim Subtype.val (fun W : ↥U ↦ G.meeting (dep W.val))) ⊓
        completeBipartiteGraph _ _).induce
          (s : Set ({Q : Finset G.Idx // Cubes.IsConn Q} ⊕ ↥U))).Connected ∧ s.toRight.Nonempty)
      (fun s ↦ (∏ Q ∈ s.toLeft, a Q.val) * ∏ W ∈ s.toRight, b W.val) E) :
    RootedSumLE (fun z : Finset G.Idx × Finset ι ↦ z.1)
      (fun z ↦ z.2.Nonempty ∧ ↑z.2 ⊆ U ∧ ∃ v : MarkedConstituent g G ι,
        v.polymer = z.1 ∧ v.touched = z.2 ∧ v.IsMarked dep ∧
        ∀ W ∈ v.touched, v.TouchesSites (dep W))
      (fun z ↦ (∏ Q ∈ Cubes.components z.1, a Q) * ∏ W ∈ z.2, b W) E := by
  refine h.comap (fun z ↦ Cubes.componentMemberSet U z.1 z.2)
    (Cubes.injOn_componentMemberSet.mono fun z hz ↦ hz.2.1) (fun z _ ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
  · rw [Cubes.biUnion_toLeft_componentMemberSet]
  · obtain ⟨hne, hU, v, hP, hT, hv, ht⟩ := hz
    refine ⟨?_, ?_⟩
    · rw [← hP, ← hT]
      exact hv.connected_induce_componentMemberSet hgG ht (hT ▸ hU)
    · rw [← map_nonempty, Cubes.map_toRight_componentMemberSet hU]
      exact hne
  · rw [Cubes.prod_toLeft_componentMemberSet, Cubes.prod_toRight_componentMemberSet hz.2.1]

end MarkedConstituent

end CoreLean.WilsonLoop
