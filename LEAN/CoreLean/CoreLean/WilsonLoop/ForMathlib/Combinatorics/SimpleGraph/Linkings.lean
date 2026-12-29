module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Linkings of a family of connected sets

A piece of the expansion of a term (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:term-pieces`) uses several connected sets of cubes, the set of its term and the clusters of its
parameters, which need not touch each other.  The Core joins them by *links*, chains of a bounded
number of cubes, and assigns the piece to the unions which the smallest sets of links make connected
(`lem:piece-domain`).  This file has the notion for a finite family `𝒩` of finite sets of vertices
of any graph.

## Main definitions

* `SimpleGraph.IsChainSet Γ W n L`: `L ⊆ W` is a connected set of at most `n` vertices.
* `SimpleGraph.ChainIn Γ W n a b`: the vertices `a` and `b` lie in such a set.
* `SimpleGraph.IsLink Γ W n P Q L`: such a set `L` meets the different sets `P` and `Q`.
* `SimpleGraph.linkGraph Γ W n`: two sets are joined if there is a link between them.
* `SimpleGraph.linkedUnion 𝒩 Λ`: the union of the members of `𝒩` and of the links `Λ`.
* `SimpleGraph.linkings Γ W n 𝒩`: the sets of links whose union with the members is connected, with
  the least number of links.

## Main statements

* `SimpleGraph.linkings_nonempty_and_card_le`: `lem:piece-domain`(i), if `linkGraph` connects the
  members there are linkings, and each has at most `#𝒩 - 1` links.
* `SimpleGraph.map_mem_linkings_iff`: `lem:piece-domain`(iv), an isomorphism of graphs carries
  linkings to linkings.

## Implementation notes

A chain of the Core is a path of vertices; only the set of its vertices enters its statements.  Here
a chain is any connected set of at most `n` vertices (`SimpleGraph.IsChainSet`), so that the
vertices of a path of at most `n` vertices are one.

## References

* Core, `lem:piece-domain`(i), (iv).
-/

@[expose] public section

open Finset

noncomputable section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {W P Q L : Finset V} {n : ℕ}
  {𝒩 : Finset (Finset V)} {Λ : Finset (Finset V)}

/-! ### Chains -/

variable (Γ W n) in
/-- **A chain** (Core, `lem:piece-domain`): a connected set of at most `n` vertices of `W`. -/
structure IsChainSet (L : Finset V) : Prop where
  /-- The chain is connected. -/
  connected : (Γ.induce (L : Set V)).Connected
  /-- The chain has at most `n` vertices. -/
  card_le : #L ≤ n
  /-- The chain lies in `W`. -/
  subset : L ⊆ W

variable (Γ W n) in
/-- `a` and `b` are joined by a chain of at most `n` vertices of `W`. -/
def ChainIn (a b : V) : Prop :=
  ∃ L, Γ.IsChainSet W n L ∧ a ∈ L ∧ b ∈ L

namespace ChainIn

variable {W' : Finset V} {n' : ℕ} {a b c : V}

omit [DecidableEq V] in
theorem mono (h : Γ.ChainIn W n a b) (hW : W ⊆ W') (hn : n ≤ n') : Γ.ChainIn W' n' a b :=
  let ⟨L, hL, ha, hb⟩ := h
  ⟨L, ⟨hL.connected, hL.card_le.trans hn, hL.subset.trans hW⟩, ha, hb⟩

omit [DecidableEq V] in
theorem symm (h : Γ.ChainIn W n a b) : Γ.ChainIn W n b a :=
  let ⟨L, hL, ha, hb⟩ := h
  ⟨L, hL, hb, ha⟩

omit [DecidableEq V] in
theorem trans (h : Γ.ChainIn W n a b) (h' : Γ.ChainIn W n' b c) : Γ.ChainIn W (n + n') a c := by
  classical
  obtain ⟨L, hL, ha, hb⟩ := h
  obtain ⟨L', hL', hb', hc⟩ := h'
  refine ⟨L ∪ L', ⟨?_, ?_, union_subset hL.subset hL'.subset⟩, mem_union_left _ ha,
    mem_union_right _ hc⟩
  · rw [coe_union]
    exact induce_union_connected hL.connected.preconnected hL'.connected.preconnected ⟨b, hb, hb'⟩
  · exact (card_union_le _ _).trans (add_le_add hL.card_le hL'.card_le)

end ChainIn

/-! ### Links -/

variable (Γ W n) in
/-- **A link between two sets** (Core, `lem:piece-domain`): a chain of at most `n` vertices of `W`
which meets the different sets `P` and `Q`. -/
structure IsLink (P Q L : Finset V) : Prop extends Γ.IsChainSet W n L where
  /-- The two sets are different. -/
  ne : P ≠ Q
  /-- The link meets the first set. -/
  left : (P ∩ L).Nonempty
  /-- The link meets the second set. -/
  right : (Q ∩ L).Nonempty

theorem IsLink.symm (h : Γ.IsLink W n P Q L) : Γ.IsLink W n Q P L :=
  { h with ne := h.ne.symm, left := h.right, right := h.left }

variable (Γ W n) in
/-- **The graph of the links**: two different sets are joined if there is a link between them. -/
def linkGraph : SimpleGraph (Finset V) where
  Adj P Q := ∃ L, Γ.IsLink W n P Q L
  symm.symm _ _ := fun ⟨L, h⟩ ↦ ⟨L, h.symm⟩
  loopless.irrefl _ := fun ⟨_, h⟩ ↦ h.ne rfl

@[simp]
theorem linkGraph_adj : (Γ.linkGraph W n).Adj P Q ↔ ∃ L, Γ.IsLink W n P Q L := Iff.rfl

/-- Two sets are joined by a link if they are different and a vertex of the first is joined to a
vertex of the second by a chain. -/
theorem linkGraph_adj_iff_chainIn :
    (Γ.linkGraph W n).Adj P Q ↔ P ≠ Q ∧ ∃ p ∈ P, ∃ q ∈ Q, Γ.ChainIn W n p q := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨p, hp⟩ := h.left
    obtain ⟨q, hq⟩ := h.right
    rw [mem_inter] at hp hq
    exact ⟨h.ne, p, hp.1, q, hq.1, L, h.toIsChainSet, hp.2, hq.2⟩
  · rintro ⟨hne, p, hp, q, hq, L, hL, hpL, hqL⟩
    exact ⟨L, { hL with
      ne := hne, left := ⟨p, mem_inter.2 ⟨hp, hpL⟩⟩, right := ⟨q, mem_inter.2 ⟨hq, hqL⟩⟩ }⟩

/-- The union of the members of `𝒩` and of the links `Λ`: the domain of a linking (Core,
`lem:piece-domain`). -/
def linkedUnion (𝒩 Λ : Finset (Finset V)) : Finset V :=
  𝒩.biUnion id ∪ Λ.biUnion id

theorem mem_linkedUnion {v : V} : v ∈ linkedUnion 𝒩 Λ ↔ (∃ P ∈ 𝒩, v ∈ P) ∨ ∃ L ∈ Λ, v ∈ L := by
  simp [linkedUnion]

theorem subset_linkedUnion (h : P ∈ 𝒩) : P ⊆ linkedUnion 𝒩 Λ :=
  fun _ hv ↦ mem_linkedUnion.2 (.inl ⟨P, h, hv⟩)

theorem subset_linkedUnion_of_mem_links (h : L ∈ Λ) : L ⊆ linkedUnion 𝒩 Λ :=
  fun _ hv ↦ mem_linkedUnion.2 (.inr ⟨L, h, hv⟩)

variable (Γ W n) in
/-- A set of links between members of `𝒩` whose union with the members is connected. -/
structure IsLinkingSet (𝒩 Λ : Finset (Finset V)) : Prop where
  /-- Every element is a link between two members. -/
  isLink : ∀ L ∈ Λ, ∃ P ∈ 𝒩, ∃ Q ∈ 𝒩, Γ.IsLink W n P Q L
  /-- The union with the members is connected. -/
  connected : (Γ.induce (linkedUnion 𝒩 Λ : Set V)).Connected

/-! ### Existence -/

/-- **A connected graph of links gives a set of at most `#𝒩 - 1` links** whose union with the
members is connected: the links of a spanning tree (Core, the proof of `lem:piece-domain`(i)). -/
theorem exists_isLinkingSet (h𝒩 : ∀ P ∈ 𝒩, (Γ.induce (P : Set V)).Connected)
    (hH : ((Γ.linkGraph W n).induce (𝒩 : Set (Finset V))).Connected) :
    ∃ Λ, Γ.IsLinkingSet W n 𝒩 Λ ∧ #Λ ≤ #𝒩 - 1 := by
  classical
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  have hlink : ∀ e ∈ T.edgeSet, ∃ L, ∃ P Q : (𝒩 : Set (Finset V)), e = s(P, Q) ∧
      Γ.IsLink W n P Q L := fun e ↦ by
    induction e with
    | h P Q => exact fun he ↦ (hTH he).imp fun L hL ↦ ⟨P, Q, rfl, hL⟩
  choose! f hf using hlink
  have hcard : #(T.edgeFinset.image f) ≤ #𝒩 - 1 := by
    refine card_image_le.trans ?_
    have := hT.card_edgeFinset
    simp only [coe_sort_coe, Fintype.card_coe] at this
    omega
  refine ⟨T.edgeFinset.image f, ⟨fun L hL ↦ ?_, ?_⟩, hcard⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hL
    obtain ⟨P, Q, -, h⟩ := hf e (mem_edgeFinset.1 he)
    exact ⟨P, P.2, Q, Q.2, h⟩
  set U := linkedUnion 𝒩 (T.edgeFinset.image f)
  have hmem : ∀ P ∈ 𝒩, ∀ a ∈ P, ∀ b ∈ P, Γ.ReachableIn (U : Set V) a b := fun P hP a ha b hb ↦
    ((connected_induce_iff_reachableIn.1 (h𝒩 P hP)).2 a ha b hb).mono le_rfl
      (coe_subset.2 (subset_linkedUnion hP))
  have hL : ∀ P Q L, L ∈ T.edgeFinset.image f → Γ.IsLink W n P Q L → ∀ a ∈ L, ∀ b ∈ L,
      Γ.ReachableIn (U : Set V) a b := fun P Q L hL h a ha b hb ↦
    ((connected_induce_iff_reachableIn.1 h.connected).2 a ha b hb).mono le_rfl
      (coe_subset.2 (subset_linkedUnion_of_mem_links hL))
  -- the members are joined along the tree
  have hjoin : ∀ P Q : (𝒩 : Set (Finset V)), T.Reachable P Q → ∀ a ∈ P.1, ∀ b ∈ Q.1,
      Γ.ReachableIn (U : Set V) a b := by
    intro P Q hPQ
    rw [reachable_iff_reflTransGen] at hPQ
    induction hPQ with
    | refl => exact hmem P P.2
    | @tail Q R _ hQR ih =>
      intro a ha b hb
      obtain ⟨P', Q', he, h⟩ := hf s(Q, R) hQR
      have hfm : f s(Q, R) ∈ T.edgeFinset.image f := mem_image_of_mem f (mem_edgeFinset.2 hQR)
      have h' : Γ.IsLink W n Q R (f s(Q, R)) := by
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h, h.symm]
      obtain ⟨q, hq⟩ := h'.left
      obtain ⟨r, hr⟩ := h'.right
      rw [mem_inter] at hq hr
      exact (ih a ha q hq.1).trans ((hL _ _ _ hfm h' q hq.2 r hr.2).trans (hmem R R.2 r hr.1 b hb))
  -- every vertex is joined to a member
  have hto : ∀ a ∈ U, ∃ P ∈ 𝒩, ∃ b ∈ P, Γ.ReachableIn (U : Set V) a b := fun a ha ↦ by
    obtain ⟨P, hP, haP⟩ | ⟨L, hLf, haL⟩ := mem_linkedUnion.1 ha
    · exact ⟨P, hP, a, haP, .rfl⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hLf
      obtain ⟨P, Q, -, h⟩ := hf e (mem_edgeFinset.1 he)
      obtain ⟨p, hp⟩ := h.left
      rw [mem_inter] at hp
      exact ⟨P, P.2, p, hp.1, hL _ _ _ hLf h a haL p hp.2⟩
  obtain ⟨⟨P, hP⟩⟩ := hH.nonempty
  obtain ⟨⟨p, hp⟩⟩ := (h𝒩 P hP).nonempty
  refine connected_induce_iff_reachableIn.2 ⟨⟨p, subset_linkedUnion hP hp⟩, fun a ha b hb ↦ ?_⟩
  obtain ⟨P, hP, p, hp, hap⟩ := hto a ha
  obtain ⟨Q, hQ, q, hq, hbq⟩ := hto b hb
  exact hap.trans ((hjoin ⟨P, hP⟩ ⟨Q, hQ⟩ (hT.connected.preconnected _ _) p hp q hq).trans hbq.symm)

/-! ### Linkings -/

variable [Fintype V]

open Classical in
variable (Γ W n) in
/-- **The linkings** (Core, `lem:piece-domain`): the sets of links whose union with the members of
`𝒩` is connected and which have the least possible number of links. -/
def linkings (𝒩 : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  {Λ | Γ.IsLinkingSet W n 𝒩 Λ ∧ ∀ Λ', Γ.IsLinkingSet W n 𝒩 Λ' → #Λ ≤ #Λ'}

theorem mem_linkings : Λ ∈ Γ.linkings W n 𝒩 ↔
    Γ.IsLinkingSet W n 𝒩 Λ ∧ ∀ Λ', Γ.IsLinkingSet W n 𝒩 Λ' → #Λ ≤ #Λ' := by
  simp [linkings]

/-- **There are linkings, and each has at most `#𝒩 - 1` links** (Core, `lem:piece-domain`(i)), if
the graph of the links connects the members. -/
theorem linkings_nonempty_and_card_le (h𝒩 : ∀ P ∈ 𝒩, (Γ.induce (P : Set V)).Connected)
    (hH : ((Γ.linkGraph W n).induce (𝒩 : Set (Finset V))).Connected) :
    (Γ.linkings W n 𝒩).Nonempty ∧ ∀ Λ ∈ Γ.linkings W n 𝒩, #Λ ≤ #𝒩 - 1 := by
  classical
  obtain ⟨Λ₀, h₀, hcard⟩ := exists_isLinkingSet h𝒩 hH
  refine ⟨?_, fun Λ hΛ ↦ ((mem_linkings.1 hΛ).2 Λ₀ h₀).trans hcard⟩
  obtain ⟨Λ, hΛ, hmin⟩ := exists_min_image
    (univ.filter fun Λ ↦ Γ.IsLinkingSet W n 𝒩 Λ) card ⟨Λ₀, by simpa using h₀⟩
  exact ⟨Λ, mem_linkings.2 ⟨by simpa using hΛ, fun Λ' h' ↦ hmin Λ' (by simpa using h')⟩⟩

/-! ### Isomorphisms -/

section Iso

variable {V' : Type*} [DecidableEq V'] {Γ' : SimpleGraph V'} (e : Γ ≃g Γ')

omit [DecidableEq V] [Fintype V] [DecidableEq V'] in
/-- An isomorphism carries connected sets to connected sets. -/
theorem connected_induce_map_iff {S : Finset V} :
    (Γ'.induce (S.map e.toEquiv.toEmbedding : Set V')).Connected ↔
      (Γ.induce (S : Set V)).Connected :=
  (Iso.connected_iff (e.induce (by simpa using e.injective.injOn.bijOn_image))).symm

omit [DecidableEq V] [Fintype V] [DecidableEq V'] in
/-- An isomorphism carries chains to chains. -/
theorem isChainSet_map_iff :
    Γ'.IsChainSet (W.map e.toEquiv.toEmbedding) n (L.map e.toEquiv.toEmbedding) ↔
      Γ.IsChainSet W n L := by
  constructor
  · intro h
    exact ⟨(connected_induce_map_iff e).1 h.connected, by simpa using h.card_le,
      map_subset_map.1 h.subset⟩
  · intro h
    exact ⟨(connected_induce_map_iff e).2 h.connected, by simpa using h.card_le,
      map_subset_map.2 h.subset⟩

omit [Fintype V] in
theorem isLink_map_iff : Γ'.IsLink (W.map e.toEquiv.toEmbedding) n (P.map e.toEquiv.toEmbedding)
    (Q.map e.toEquiv.toEmbedding) (L.map e.toEquiv.toEmbedding) ↔ Γ.IsLink W n P Q L := by
  constructor
  · intro h
    exact ⟨(isChainSet_map_iff e).1 h.toIsChainSet, fun hPQ ↦ h.ne (hPQ ▸ rfl),
      by simpa [← map_inter] using h.left, by simpa [← map_inter] using h.right⟩
  · intro h
    exact ⟨(isChainSet_map_iff e).2 h.toIsChainSet, (Finset.map_injective _).ne h.ne,
      by simpa [← map_inter] using h.left, by simpa [← map_inter] using h.right⟩

omit [Fintype V] in
theorem linkedUnion_map : linkedUnion (𝒩.map (mapEmbedding e.toEquiv.toEmbedding).toEmbedding)
    (Λ.map (mapEmbedding e.toEquiv.toEmbedding).toEmbedding) =
      (linkedUnion 𝒩 Λ).map e.toEquiv.toEmbedding := by
  ext v
  simp only [mem_linkedUnion, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  grind

omit [Fintype V] in
theorem isLinkingSet_map_iff :
    Γ'.IsLinkingSet (W.map e.toEquiv.toEmbedding) n
      (𝒩.map (mapEmbedding e.toEquiv.toEmbedding).toEmbedding)
      (Λ.map (mapEmbedding e.toEquiv.toEmbedding).toEmbedding) ↔ Γ.IsLinkingSet W n 𝒩 Λ := by
  constructor
  · intro h
    refine ⟨fun L hL ↦ ?_, ?_⟩
    · obtain ⟨P', hP', Q', hQ', hl⟩ := h.isLink _ (mem_map_of_mem _ hL)
      obtain ⟨P, hP, rfl⟩ := mem_map.1 hP'
      obtain ⟨Q, hQ, rfl⟩ := mem_map.1 hQ'
      exact ⟨P, hP, Q, hQ, (isLink_map_iff e).1 hl⟩
    · have := h.connected
      rwa [linkedUnion_map, connected_induce_map_iff] at this
  · intro h
    refine ⟨fun L' hL' ↦ ?_, ?_⟩
    · obtain ⟨L, hL, rfl⟩ := mem_map.1 hL'
      obtain ⟨P, hP, Q, hQ, hl⟩ := h.isLink L hL
      exact ⟨_, mem_map_of_mem _ hP, _, mem_map_of_mem _ hQ, (isLink_map_iff e).2 hl⟩
    · rw [linkedUnion_map, connected_induce_map_iff]
      exact h.connected

/-- **An isomorphism of graphs carries linkings to linkings** (Core, `lem:piece-domain`(iv)). -/
theorem map_mem_linkings_iff [Fintype V'] :
    Λ.map (mapEmbedding e.toEquiv.toEmbedding).toEmbedding ∈
        Γ'.linkings (W.map e.toEquiv.toEmbedding) n
          (𝒩.map (mapEmbedding e.toEquiv.toEmbedding).toEmbedding) ↔ Λ ∈ Γ.linkings W n 𝒩 := by
  rw [mem_linkings, mem_linkings, isLinkingSet_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Λ' h' ↦ ?_, fun h Λ' h' ↦ ?_⟩
  · simpa using h _ ((isLinkingSet_map_iff e).2 h')
  · -- every set of sets is the image of one
    obtain ⟨Λ'', rfl⟩ : ∃ Λ'' : Finset (Finset V),
        Λ''.map (mapEmbedding e.toEquiv.toEmbedding).toEmbedding = Λ' := by
      refine ⟨Λ'.map (mapEmbedding e.symm.toEquiv.toEmbedding).toEmbedding, ?_⟩
      rw [Finset.map_map]
      convert Finset.map_refl
      ext S v
      simp only [RelEmbedding.coe_toEmbedding, Function.Embedding.trans_apply, mapEmbedding_apply,
        mem_map_equiv, Function.Embedding.refl_apply]
      change e (e.symm v) ∈ S ↔ v ∈ S
      rw [RelIso.apply_symm_apply]
    simpa using h _ ((isLinkingSet_map_iff e).1 h')

end Iso

end SimpleGraph
