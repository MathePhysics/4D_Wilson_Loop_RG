module

public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn

/-!
# The domains of the pieces of a term — the geometry of `def:term-pieces`

The operation of the order `n` expands every term of the label in the parameters of the three fields
of a chain, one set after the other (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:term-pieces`).  The configurations of the chain are formed on domains which grow with the cubes
of the parameters: a domain `D°` and a set `σ` of cubes with parameters give the next domain
`(D° ∪ σ)^∼ ∪ ⋃ I_X^∼`, the union over the components `X` of the operation whose set `I_X = X^{∼3}`
has a cube in common with `(D° ∪ σ)^∼`.  This file has these sets of cubes, for any number of
expansions, and their geometry: they lie in a neighbourhood of the *index domain* of the piece, and
the index domain is connected up to small gaps.  Everything is about the cubes of one grid, that of
`π_n`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.meetingUnion X A B`: the union of the sets `A k` over the `k` for which
  `X k` has a cube in common with `B`.
* `CoreLean.WilsonLoop.Cubes.innerCubes X`: the cubes of the sets `X^{∼3}` of the components.
* `CoreLean.WilsonLoop.Cubes.pieceBase X D`: the set `D_*`, the reading set `D` with the components
  which share a cube with `D^∼`.
* `CoreLean.WilsonLoop.Cubes.pieceDomain X D σ i`: the domains `D°_{i+1}`; so `pieceDomain X D σ 0`
  is `D_*`, and `Y_2`, `Y_3`, `Y` are the domains with `i = 1, 2, 3`.
* `CoreLean.WilsonLoop.Cubes.indexDomain X D σ r`: the index domain `Y_ι` of a piece with `r`
  expansions, `r = 3` in the Core.
* `CoreLean.WilsonLoop.Cubes.nearGraph m r`: two cubes are joined if they are `r` steps apart, that
  is, if at most `r - 1` layers of cubes lie between them.

## Main statements

* `Cubes.pieceBase_subset_indexDomain`, `Cubes.pieceDomain_subset_enlargeIter_indexDomain`:
  `lem:term-pieces`(ii), `D_* ⊆ Y_ι` and `D°_{i+1} ⊆ Y_ι^{∼i}`.
* `Cubes.enlarge_pieceDomain_subset`, `Cubes.subset_pieceDomain_of_nonempty_inter`: the domains
  satisfy the conditions of `def:chain-pair` on the domains of a chain.
* `Cubes.connected_nearGraph_indexDomain`: `lem:term-pieces`(iv), the index domain is connected
  after bridging small gaps.

## Implementation notes

* **The condition of `lem:term-pieces`(iv).**  The Core states (iv) for every triple `σ`.  It holds
  for the triples of the pieces which do not vanish by (ii), and its proof uses this: for an
  arbitrary `σ` a cube of `σ` far from the reading set is a component of its own.  The condition is
  the hypothesis `hσ`: with some inner cubes, every wall-connected group of the cubes of an
  expansion meets the domain before it, enlarged by one layer.  The layer is needed for the first
  expansion, whose configuration is read on `Y_1 = D_*^⊛ ⊆ D_*^∼` and not on `D_*`; it costs
  nothing in the gaps.
* **The gaps.**  The Core bridges gaps of at most three layers of cubes; the proof gives gaps of at
  most two, the graph `nearGraph m 3`.

## References

* Core, `def:term-pieces`, `lem:term-pieces`(ii), (iv), `def:chain-pair`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ]
  {X A : κ → Finset (Fin 4 → ZMod m)} {B B' D : Finset (Fin 4 → ZMod m)}
  {σ : ℕ → Finset (Fin 4 → ZMod m)} {c d : Fin 4 → ZMod m} {i r : ℕ} {k : κ}

/-! ### The sets -/

/-- The union of the sets `A k` over the `k` for which `X k` has a cube in common with `B`. -/
def meetingUnion (X A : κ → Finset (Fin 4 → ZMod m)) (B : Finset (Fin 4 → ZMod m)) :
    Finset (Fin 4 → ZMod m) :=
  (univ.filter fun k ↦ (X k ∩ B).Nonempty).biUnion A

omit [NeZero m] in
theorem mem_meetingUnion : c ∈ meetingUnion X A B ↔ ∃ k, (X k ∩ B).Nonempty ∧ c ∈ A k := by
  simp [meetingUnion]

omit [NeZero m] in
theorem subset_meetingUnion (h : (X k ∩ B).Nonempty) : A k ⊆ meetingUnion X A B :=
  fun _ hc ↦ mem_meetingUnion.2 ⟨k, h, hc⟩

omit [NeZero m] in
theorem meetingUnion_mono (h : B ⊆ B') : meetingUnion X A B ⊆ meetingUnion X A B' := fun _ hc ↦ by
  obtain ⟨k, hk, hc⟩ := mem_meetingUnion.1 hc
  exact mem_meetingUnion.2 ⟨k, hk.mono (inter_subset_inter Subset.rfl h), hc⟩

/-- **The inner cubes** (Core, `def:term-pieces`): the cubes of the sets `X^{∼3}` of the
components. -/
def innerCubes (X : κ → Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  univ.biUnion fun k ↦ enlargeIter 3 (X k)

/-- **The set `D_*`** (Core, `def:term-pieces`): the union of the reading set `D` and of the
components of the operation which share a cube with `D^∼`.  The first domain `Y_1 = D_*^⊛` of the
chain, `D_*` with one layer of cubes of the finer grid (`def:evaluation-pairs`(ii)), is not formed
here. -/
def pieceBase (X : κ → Finset (Fin 4 → ZMod m)) (D : Finset (Fin 4 → ZMod m)) :
    Finset (Fin 4 → ZMod m) :=
  D ∪ meetingUnion X X (enlarge D)

/-- **The domains `D°_{i+1}` of the expansions of a piece** (Core, `def:term-pieces`(i)): `D°_1` is
`D_*`, and `D°_{i+1} = B_i ∪ ⋃ I_X^∼` with `B_i = (D°_i ∪ σ_i)^∼`, the union over the components
whose set `I_X = X^{∼3}` has a cube in common with `B_i`.  The expansions are counted from `0`
here. -/
def pieceDomain (X : κ → Finset (Fin 4 → ZMod m)) (D : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) : ℕ → Finset (Fin 4 → ZMod m)
  | 0 => pieceBase X D
  | i + 1 => enlarge (pieceDomain X D σ i ∪ σ i) ∪
      meetingUnion (fun k ↦ enlargeIter 3 (X k)) (fun k ↦ enlarge (enlargeIter 3 (X k)))
        (enlarge (pieceDomain X D σ i ∪ σ i))

/-- **The index domain `Y_ι` of a piece** with `r` expansions (Core, `def:term-pieces`(iii), with
`r = 3`): the union of the reading set, of the cubes of the parameters, and of the sets `X^{∼3}` of
the components which the last domain meets. -/
def indexDomain (X : κ → Finset (Fin 4 → ZMod m)) (D : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) (r : ℕ) : Finset (Fin 4 → ZMod m) :=
  D ∪ (range r).biUnion σ ∪ meetingUnion X (fun k ↦ enlargeIter 3 (X k)) (pieceDomain X D σ r)

@[simp]
theorem pieceDomain_zero : pieceDomain X D σ 0 = pieceBase X D := rfl

theorem pieceDomain_succ (i : ℕ) :
    pieceDomain X D σ (i + 1) = enlarge (pieceDomain X D σ i ∪ σ i) ∪
      meetingUnion (fun k ↦ enlargeIter 3 (X k)) (fun k ↦ enlarge (enlargeIter 3 (X k)))
        (enlarge (pieceDomain X D σ i ∪ σ i)) :=
  rfl

theorem mem_indexDomain : c ∈ indexDomain X D σ r ↔ c ∈ D ∨ (∃ i < r, c ∈ σ i) ∨
    ∃ k, (X k ∩ pieceDomain X D σ r).Nonempty ∧ c ∈ enlargeIter 3 (X k) := by
  simp only [indexDomain, mem_union, mem_biUnion, mem_range, mem_meetingUnion, or_assoc]

theorem mem_innerCubes : c ∈ innerCubes X ↔ ∃ k, c ∈ enlargeIter 3 (X k) := by
  simp [innerCubes]

theorem mem_pieceBase :
    c ∈ pieceBase X D ↔ c ∈ D ∨ ∃ k, (X k ∩ enlarge D).Nonempty ∧ c ∈ X k := by
  rw [pieceBase, mem_union, mem_meetingUnion]

/-! ### The domains of a chain -/

theorem subset_pieceBase : D ⊆ pieceBase X D := subset_union_left

/-- **The margin of the domains** (Core, `def:chain-pair`, the condition `Y_2^∼ ⊆ Y_3`,
`Y_3^∼ ⊆ Y`). -/
theorem enlarge_pieceDomain_subset (i : ℕ) :
    enlarge (pieceDomain X D σ i) ⊆ pieceDomain X D σ (i + 1) :=
  (enlarge_mono subset_union_left).trans subset_union_left

theorem pieceDomain_mono : Monotone (pieceDomain X D σ) :=
  monotone_nat_of_le_succ fun i ↦ (subset_enlarge _).trans (enlarge_pieceDomain_subset i)

theorem indexDomain_mono : Monotone (indexDomain X D σ) := fun i j h c hc ↦ by
  rw [mem_indexDomain] at hc ⊢
  obtain hc | ⟨l, hl, hc⟩ | ⟨k, hk, hc⟩ := hc
  · exact .inl hc
  · exact .inr (.inl ⟨l, hl.trans_le h, hc⟩)
  · exact .inr (.inr ⟨k, hk.mono (inter_subset_inter Subset.rfl (pieceDomain_mono h)), hc⟩)

theorem subset_indexDomain (r : ℕ) : D ⊆ indexDomain X D σ r :=
  fun _ hc ↦ mem_indexDomain.2 (.inl hc)

theorem subset_indexDomain_of_lt (h : i < r) : σ i ⊆ indexDomain X D σ r :=
  fun _ hc ↦ mem_indexDomain.2 (.inr (.inl ⟨i, h, hc⟩))

theorem enlargeIter_three_subset_indexDomain (h : (X k ∩ pieceDomain X D σ r).Nonempty) :
    enlargeIter 3 (X k) ⊆ indexDomain X D σ r :=
  fun _ hc ↦ mem_indexDomain.2 (.inr (.inr ⟨k, h, hc⟩))

/-- If the set `X^{∼3}` of a component has a cube in common with `B_i`, the component lies in the
next domain, and in particular meets it. -/
theorem nonempty_inter_pieceDomain_succ
    (h : (enlargeIter 3 (X k) ∩ enlarge (pieceDomain X D σ i ∪ σ i)).Nonempty) :
    (X k ∩ pieceDomain X D σ (i + 1)).Nonempty := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd, -⟩ := mem_enlargeIter.1 (mem_inter.1 hc).1
  refine ⟨d, mem_inter.2 ⟨hd, mem_union_right _ (mem_meetingUnion.2 ⟨k, ⟨c, hc⟩, ?_⟩)⟩⟩
  exact subset_enlarge _ (subset_enlargeIter 3 _ hd)

/-- **`D_* ⊆ Y_ι`** (Core, `lem:term-pieces`(ii)). -/
theorem pieceBase_subset_indexDomain : pieceBase X D ⊆ indexDomain X D σ r := by
  refine union_subset (subset_indexDomain r) fun c hc ↦ ?_
  obtain ⟨k, hk, hc⟩ := mem_meetingUnion.1 hc
  refine enlargeIter_three_subset_indexDomain ⟨c, mem_inter.2 ⟨hc, ?_⟩⟩ (subset_enlargeIter 3 _ hc)
  exact pieceDomain_mono r.zero_le (mem_union_right _ (mem_meetingUnion.2 ⟨k, hk, hc⟩))

/-- **`Y_1 ⊆ Y_ι^∼`** (Core, `lem:term-pieces`(ii)), for the enlargement `D_*^∼`, which contains the
first domain `Y_1 = D_*^⊛` of the chain. -/
theorem enlarge_pieceBase_subset :
    enlarge (pieceBase X D) ⊆ enlarge (indexDomain X D σ r) :=
  enlarge_mono pieceBase_subset_indexDomain

/-- **`D°_{i+1} ⊆ Y_ι^{∼i}`** (Core, `lem:term-pieces`(ii)): the domains `Y_2 ⊆ Y_ι^∼`,
`Y_3 ⊆ Y_ι^{∼2}` and `Y ⊆ Y_ι^{∼3}` of the three expansions. -/
theorem pieceDomain_subset_enlargeIter_indexDomain (h : i ≤ r) :
    pieceDomain X D σ i ⊆ enlargeIter i (indexDomain X D σ r) := by
  induction i with
  | zero => exact pieceBase_subset_indexDomain
  | succ i ih =>
    refine union_subset ?_ fun c hc ↦ ?_
    · rw [enlargeIter_succ]
      exact enlarge_mono (union_subset (ih (by omega))
        ((subset_indexDomain_of_lt (by omega)).trans (subset_enlargeIter i _)))
    · obtain ⟨k, hk, hc⟩ := mem_meetingUnion.1 hc
      have hk' := (nonempty_inter_pieceDomain_succ hk).mono
        (inter_subset_inter Subset.rfl (pieceDomain_mono h))
      exact enlargeIter_mono_left (Nat.le_add_left 1 i) _
        (enlarge_mono (enlargeIter_three_subset_indexDomain hk') hc)

/-! ### Separated components -/

section Separated

variable (hsep : Pairwise fun k l ↦ Disjoint (enlarge (enlargeIter 3 (X k))) (enlargeIter 3 (X l)))

include hsep

/-- For separated components, a component meets a domain only if its set `X^{∼3}` meets the
set `B_i` from which the domain is formed. -/
theorem nonempty_enlargeIter_inter_of_pieceDomain_succ
    (h : (X k ∩ pieceDomain X D σ (i + 1)).Nonempty) :
    (enlargeIter 3 (X k) ∩ enlarge (pieceDomain X D σ i ∪ σ i)).Nonempty := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hcX, hc⟩ := mem_inter.1 hc
  have hcI := subset_enlargeIter 3 _ hcX
  obtain hc | hc := mem_union.1 hc
  · exact ⟨c, mem_inter.2 ⟨hcI, hc⟩⟩
  · obtain ⟨l, hl, hc⟩ := mem_meetingUnion.1 hc
    obtain rfl : l = k := by
      by_contra hlk
      exact disjoint_left.1 (hsep hlk) hc hcI
    exact hl

/-- For separated components, a component meets `D_*` only if it meets `D^∼`. -/
theorem nonempty_inter_enlarge_of_pieceBase (h : (X k ∩ pieceBase X D).Nonempty) :
    (X k ∩ enlarge D).Nonempty := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hcX, hc⟩ := mem_inter.1 hc
  obtain hc | ⟨l, hl, hc⟩ := mem_pieceBase.1 hc
  · exact ⟨c, mem_inter.2 ⟨hcX, subset_enlarge _ hc⟩⟩
  · obtain rfl : l = k := by
      by_contra hlk
      exact disjoint_left.1 (hsep hlk) (subset_enlarge _ (subset_enlargeIter 3 _ hc))
        (subset_enlargeIter 3 _ hcX)
    exact hl

/-- **A domain contains every component with which it shares a cube** (Core, `def:chain-pair`), if
the components are separated. -/
theorem subset_pieceDomain_of_nonempty_inter (h : (X k ∩ pieceDomain X D σ i).Nonempty) :
    X k ⊆ pieceDomain X D σ i := by
  cases i with
  | zero =>
    exact (subset_meetingUnion (nonempty_inter_enlarge_of_pieceBase hsep h)).trans
      subset_union_right
  | succ i =>
    refine Subset.trans ?_ ((subset_meetingUnion (A := fun k ↦ enlarge (enlargeIter 3 (X k)))
      (nonempty_enlargeIter_inter_of_pieceDomain_succ hsep h)).trans subset_union_right)
    exact (subset_enlargeIter 3 _).trans (subset_enlarge _)

end Separated

/-! ### The index domain is connected up to gaps -/

variable (m) in
/-- **The graph of the cubes up to gaps**: two cubes are joined if they are at most `r` steps apart,
so that at most `r - 1` layers of cubes lie between them. -/
def nearGraph (r : ℕ) : SimpleGraph (Fin 4 → ZMod m) := SimpleGraph.fromRel (Near r)

@[simp]
theorem nearGraph_adj : (nearGraph m r).Adj c d ↔ c ≠ d ∧ Near r c d := by
  rw [nearGraph, SimpleGraph.fromRel_adj, or_iff_left_of_imp fun h ↦ Near.symm h]

theorem nearGraph_mono {r r' : ℕ} (h : r ≤ r') : nearGraph m r ≤ nearGraph m r' :=
  fun _ _ hcd ↦ nearGraph_adj.2 ((nearGraph_adj.1 hcd).imp_right (·.mono h))

theorem wallGraph_le_nearGraph (h : 1 ≤ r) : wallGraph (ZMod m) ≤ nearGraph m r :=
  fun _ _ hcd ↦ nearGraph_adj.2 ⟨hcd.ne, (touch_of_adj hcd).mono h⟩

theorem Near.reachableIn {s : Set (Fin 4 → ZMod m)} (h : Near r c d) (hc : c ∈ s) (hd : d ∈ s) :
    (nearGraph m r).ReachableIn s c d := by
  obtain rfl | hcd := eq_or_ne c d
  · exact .refl _
  · exact SimpleGraph.Adj.reachableIn (Γ := nearGraph m r) (nearGraph_adj.2 ⟨hcd, h⟩) hc hd

/-- Two cubes of a connected union `Z` are joined in every larger set, up to gaps. -/
theorem IsConn.reachableIn_nearGraph {Z : Finset (Fin 4 → ZMod m)} {s : Set (Fin 4 → ZMod m)}
    (hZ : IsConn Z) (hr : 1 ≤ r) (hs : (Z : Set (Fin 4 → ZMod m)) ⊆ s) (hc : c ∈ Z) (hd : d ∈ Z) :
    (nearGraph m r).ReachableIn s c d :=
  ((SimpleGraph.connected_induce_iff_reachableIn.1 hZ).2 c hc d hd).mono
    (wallGraph_le_nearGraph hr) hs

section Connected

/-- `c` is joined to the reading set by a chain of cubes of the index domain of `r` expansions with
steps of at most `max r 1`. -/
private def IsJoinedToReading (X : κ → Finset (Fin 4 → ZMod m)) (D : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) (r : ℕ) (c : Fin 4 → ZMod m) : Prop :=
  ∃ d ∈ D, (nearGraph m (max r 1)).ReachableIn ↑(indexDomain X D σ r) c d

private theorem IsJoinedToReading.succ (h : IsJoinedToReading X D σ r c) :
    IsJoinedToReading X D σ (r + 1) c :=
  let ⟨d, hd, hcd⟩ := h
  ⟨d, hd, hcd.mono (nearGraph_mono (by omega)) (coe_subset.2 (indexDomain_mono r.le_succ))⟩

private theorem IsJoinedToReading.of_reachableIn (h : IsJoinedToReading X D σ r d)
    (hcd : (nearGraph m (max r 1)).ReachableIn ↑(indexDomain X D σ r) c d) :
    IsJoinedToReading X D σ r c :=
  let ⟨e, he, hde⟩ := h
  ⟨e, he, hcd.trans hde⟩

/-- A cube of an index domain next to a cube of the domain before the last expansion is joined to
the reading set, if the cubes of the index domain before it are. -/
private theorem isJoinedToReading_of_near
    (ih : ∀ q ∈ indexDomain X D σ r, IsJoinedToReading X D σ r q)
    (hc : c ∈ indexDomain X D σ (r + 1)) (hd : d ∈ pieceDomain X D σ r) (hcd : Near 1 c d) :
    IsJoinedToReading X D σ (r + 1) c := by
  obtain ⟨q, hq, hqd⟩ := mem_enlargeIter.1 (pieceDomain_subset_enlargeIter_indexDomain le_rfl hd)
  exact (ih q hq).succ.of_reachableIn (Near.reachableIn
    ((hcd.trans hqd.symm).mono (by omega)) hc (indexDomain_mono r.le_succ hq))

variable (hsep : Pairwise fun k l ↦ Disjoint (enlarge (enlargeIter 3 (X k))) (enlargeIter 3 (X l)))
  (hD : IsConn D) (hX : ∀ k, IsConn (X k))

include hsep hD hX

omit hD hX in
/-- The cubes of the parameters of the last expansion are joined to the reading set, if they are
joined, with some inner cubes, to the domain before them. -/
private theorem isJoinedToReading_of_mem
    (ih : ∀ q ∈ indexDomain X D σ r, IsJoinedToReading X D σ r q)
    (hσ : ∃ S ⊆ innerCubes X, ∀ c ∈ σ r, ∃ d ∈ enlarge (pieceDomain X D σ r),
      (wallGraph (ZMod m)).ReachableIn ↑(σ r ∪ S) c d)
    (hc : c ∈ σ r) : IsJoinedToReading X D σ (r + 1) c := by
  obtain ⟨S, hS, hreach⟩ := hσ
  obtain ⟨e, he, hce⟩ := hreach c hc
  -- the cubes of the chain are cubes of the parameters or of reached inner sets
  set T : Set (Fin 4 → ZMod m) := {u | u ∈ σ r ∨ ∃ k, u ∈ enlargeIter 3 (X k) ∧
    (enlargeIter 3 (X k) ∩ enlarge (pieceDomain X D σ r ∪ σ r)).Nonempty} with hT
  have hclosed : ∀ u ∈ T, ∀ v ∈ (↑(σ r ∪ S) : Set (Fin 4 → ZMod m)),
      (wallGraph (ZMod m)).Adj u v → v ∈ T := fun u hu v hv huv ↦ by
    obtain hv | hv := mem_union.1 (mem_coe.1 hv)
    · exact .inl hv
    obtain ⟨l, hl⟩ := mem_innerCubes.1 (hS hv)
    obtain hu | ⟨k, hk, hk'⟩ := hu
    · exact .inr ⟨l, hl, v, mem_inter.2 ⟨hl, mem_enlarge.2
        ⟨u, mem_union_right _ hu, touch_of_adj huv⟩⟩⟩
    · obtain rfl : k = l := by
        by_contra hkl
        exact disjoint_left.1 (hsep hkl) (mem_enlarge.2 ⟨u, hk, touch_of_adj huv⟩) hl
      exact .inr ⟨k, hl, hk'⟩
  have hTY : T ⊆ ↑(indexDomain X D σ (r + 1)) := fun u hu ↦ by
    obtain hu | ⟨k, hk, hk'⟩ := hu
    · exact subset_indexDomain_of_lt (Nat.lt_succ_self r) hu
    · exact enlargeIter_three_subset_indexDomain (nonempty_inter_pieceDomain_succ hk') hk
  have hceT : (wallGraph (ZMod m)).ReachableIn T c e := hce.of_closed (.inl hc) hclosed
  obtain ⟨d, hd, hde⟩ := mem_enlarge.1 he
  exact (isJoinedToReading_of_near ih (hTY (hceT.mem (.inl hc))) hd hde.symm).of_reachableIn
    (hceT.mono (wallGraph_le_nearGraph (le_max_right _ _)) hTY)

omit hD in
/-- **Every cube of the index domain is joined to the reading set** by a chain of cubes of the index
domain with steps of at most `max r 1` (Core, the proof of `lem:term-pieces`(iv)), by induction on
the number of the expansions. -/
theorem exists_reachableIn_nearGraph_indexDomain
    (hσ : ∀ i < r, ∃ S ⊆ innerCubes X, ∀ c ∈ σ i, ∃ d ∈ enlarge (pieceDomain X D σ i),
      (wallGraph (ZMod m)).ReachableIn ↑(σ i ∪ S) c d) :
    ∀ c ∈ indexDomain X D σ r, ∃ d ∈ D,
      (nearGraph m (max r 1)).ReachableIn ↑(indexDomain X D σ r) c d := by
  induction r with
  | zero =>
    intro c hc
    obtain hc | ⟨i, hi, -⟩ | ⟨k, hk, hc⟩ := mem_indexDomain.1 hc
    · exact ⟨c, hc, .refl _⟩
    · omega
    · have hsub := enlargeIter_three_subset_indexDomain hk
      obtain ⟨e, he⟩ := nonempty_inter_enlarge_of_pieceBase hsep hk
      obtain ⟨heX, heD⟩ := mem_inter.1 he
      obtain ⟨d, hd, hde⟩ := mem_enlarge.1 heD
      refine ⟨d, hd, (((hX k).enlargeIter 3).reachableIn_nearGraph (le_max_right _ _)
        (coe_subset.2 hsub) hc (subset_enlargeIter 3 _ heX)).trans ?_⟩
      exact Near.reachableIn (hde.symm.mono (le_max_right _ _))
        (hsub (subset_enlargeIter 3 _ heX)) (subset_indexDomain 0 hd)
  | succ r ih =>
    replace ih : ∀ q ∈ indexDomain X D σ r, IsJoinedToReading X D σ r q :=
      ih fun i hi ↦ hσ i (hi.trans (Nat.lt_succ_self r))
    have hpar : ∀ c ∈ σ r, IsJoinedToReading X D σ (r + 1) c := fun c hc ↦
      isJoinedToReading_of_mem hsep ih (hσ r (Nat.lt_succ_self r)) hc
    intro c hc
    obtain hc' | ⟨i, hi, hc'⟩ | ⟨k, hk, hc'⟩ := mem_indexDomain.1 hc
    · exact ⟨c, hc', .refl _⟩
    · obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact (ih c (subset_indexDomain_of_lt hi hc')).succ
      · exact hpar c hc'
    · have hsub := enlargeIter_three_subset_indexDomain hk
      obtain ⟨e, he⟩ := nonempty_enlargeIter_inter_of_pieceDomain_succ hsep hk
      obtain ⟨heI, heB⟩ := mem_inter.1 he
      obtain ⟨f, hf, hfe⟩ := mem_enlarge.1 heB
      refine IsJoinedToReading.of_reachableIn ?_ (((hX k).enlargeIter 3).reachableIn_nearGraph
        (le_max_right (r + 1) 1) (coe_subset.2 hsub) hc' heI)
      obtain hf | hf := mem_union.1 hf
      · exact isJoinedToReading_of_near ih (hsub heI) hf hfe.symm
      · exact (hpar f hf).of_reachableIn (Near.reachableIn (hfe.symm.mono (le_max_right _ _))
          (hsub heI) (subset_indexDomain_of_lt (Nat.lt_succ_self r) hf))

/-- **The index domain is connected after bridging small gaps** (Core, `lem:term-pieces`(iv)): for a
connected reading set, connected and separated components, and sets `σ i` of parameters whose
groups, with some inner cubes, reach the domain before them, any two cubes of the index domain are
joined by a chain of its cubes with steps of at most `max r 1`. -/
theorem reachableIn_nearGraph_indexDomain
    (hσ : ∀ i < r, ∃ S ⊆ innerCubes X, ∀ c ∈ σ i, ∃ d ∈ enlarge (pieceDomain X D σ i),
      (wallGraph (ZMod m)).ReachableIn ↑(σ i ∪ S) c d)
    (hc : c ∈ indexDomain X D σ r) (hd : d ∈ indexDomain X D σ r) :
    (nearGraph m (max r 1)).ReachableIn ↑(indexDomain X D σ r) c d := by
  obtain ⟨c', hc', hcc'⟩ := exists_reachableIn_nearGraph_indexDomain hsep hX hσ c hc
  obtain ⟨d', hd', hdd'⟩ := exists_reachableIn_nearGraph_indexDomain hsep hX hσ d hd
  exact hcc'.trans ((hD.reachableIn_nearGraph (le_max_right _ _)
    (coe_subset.2 (subset_indexDomain r)) hc' hd').trans hdd'.symm)

/-- **The index domain of a piece is connected after bridging small gaps** (Core,
`lem:term-pieces`(iv)), as a statement on the graph `nearGraph`; for the three expansions of the
Core the steps are of at most three cubes, over gaps of at most two layers. -/
theorem connected_nearGraph_indexDomain
    (hσ : ∀ i < r, ∃ S ⊆ innerCubes X, ∀ c ∈ σ i, ∃ d ∈ enlarge (pieceDomain X D σ i),
      (wallGraph (ZMod m)).ReachableIn ↑(σ i ∪ S) c d) :
    ((nearGraph m (max r 1)).induce (indexDomain X D σ r : Set (Fin 4 → ZMod m))).Connected :=
  SimpleGraph.connected_induce_iff_reachableIn.2
    ⟨hD.nonempty.mono (subset_indexDomain r), fun _ hc _ hd ↦
      reachableIn_nearGraph_indexDomain hsep hD hX hσ hc hd⟩

end Connected

end CoreLean.WilsonLoop.Cubes
