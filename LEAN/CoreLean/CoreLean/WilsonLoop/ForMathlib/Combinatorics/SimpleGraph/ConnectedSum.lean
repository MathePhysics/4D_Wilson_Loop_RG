module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetBiUnion
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetCover
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# Sums over the connected sets of vertices which contain a given one

For weights `w ≥ 0` on the vertices of a graph, the sum over the connected finite sets `C ∋ p` of
the products of the weights of `C \ {p}`, the same sum with a marked vertex, and the criterion of
Kotecký and Preiss for their bounds: the tree bound of [WL] (`lem:tree-bound`), which `sec:count`
uses to sum over the groups of a step.

## Main definitions

* `SimpleGraph.connectedSum Γ w U p`: the sum over the sets `D ⊆ U` with `D ∪ {p}` connected of the
  products of the weights of `D`.
* `SimpleGraph.markedConnectedSum Γ w m U p`: the same sum with a marked vertex `v ∈ D`, of `m(v)`
  times the products of the weights of `D \ {v}`.
* `SimpleGraph.connectedFinsetsContaining Γ p`: the finite connected sets which contain `p`.
* `SimpleGraph.IsKP Γ w a`: the condition of Kotecký and Preiss, `Σ_{q ~ p} w(q) e^{a(q)} ≤ a(p)`.
* `SimpleGraph.connectedFinsetsAdj Γ U p`: the connected sets in `U` which contain a neighbour of
  `p`.

## Main statements

* `SimpleGraph.connectedSum_erase_eq`, `SimpleGraph.markedConnectedSum_erase_eq`: they are sums over
  the connected sets `C ∋ p`.
* `SimpleGraph.connectedSum_le_exp_sum`, `SimpleGraph.markedConnectedSum_le_mul_exp_sum`: the bounds
  by the connected sets which contain a neighbour of `p`, the components of `D`.
* `SimpleGraph.connectedSum_le_exp_of_isKP`, `SimpleGraph.connectedSum_le_exp`: under the condition
  of Kotecký and Preiss the sum is at most `exp (a p)`.
* `SimpleGraph.sum_pow_card_connected_mem_le`: in a finite graph of degree at most `Δ` the sum of
  `ρ^{#X}` over the connected sets `X ∋ x` is at most `ρ e^a`, if `Δ ρ e^a ≤ a`.
* `SimpleGraph.markedConnectedSum_le_mul_exp`: if moreover
  `Σ_{q ~ p} (m(q) + w(q) η(q)) e^{a(q)} ≤ η(p)`, the marked sum is at most `η(p) e^{a(p)}`.
* `SimpleGraph.tsum_prod_erase_le_exp_of_tree_condition`,
  `SimpleGraph.tsum_marked_le_mul_exp_of_tree_condition`: [WL] `lem:tree-bound` (i) and (ii), the
  sums over all the finite connected sets `C ∋ p` of a graph on any set of vertices, with their
  summability; the `_fromRel` forms are those for [WL]'s symmetric relation.

## Implementation notes

The proof of the criterion is an induction on the finite set `U` in which the sets lie: a component
of `C \ {p}` contains a neighbour `q` of `p`, and its other vertices lie in `U \ {q}`.  With a
marked vertex, the marked vertex lies in one component, where it is `q` or a marked vertex of the
rest (`mul_connectedSum_add_mul_markedConnectedSum_erase`).  [WL] proves `lem:tree-bound` by
recursions in the depth of a tree on `C`; the induction on `U` replaces them.  The sums over all the
connected sets are the suprema of their sums inside the finite sets
(`sum_connected_le_of_forall_finset`).  The conditions on the neighbours are stated over the finite
sets of neighbours, which for nonnegative summands is the condition on the sum over all of them;
the empty set gives `a ≥ 0` (`IsKP.nonneg`).  [WL]'s symmetric relation is the adjacency of a simple
graph once the pairs `v ∼ v` are removed: they do not change the connected sets, and removing them
weakens the conditions (`forall_adj_fromRel_of_forall`).

## References

* [WL] `WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:tree-bound`, `eq:tree-condition`, `sec:count`.
* R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*, Comm. Math. Phys. 103
  (1986), 491–498.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {ι : Type*} [DecidableEq ι] (Γ : SimpleGraph ι)

open Classical in
/-- **The sum over the sets `D ⊆ U` which are connected together with a vertex `p`** of the products
of the weights of `D`.  It is a sum over the connected sets `C = D ∪ {p}`, of the products of the
weights of `C \ {p}` (`connectedSum_erase_eq`). -/
noncomputable def connectedSum (w : ι → ℝ) (U : Finset ι) (p : ι) : ℝ :=
  ∑ D ∈ U.powerset with (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected, ∏ i ∈ D, w i

variable {Γ} {w a : ι → ℝ} {U : Finset ι} {p : ι}

variable (Γ) in
/-- **The finite connected sets which contain the vertex `p`**, over which the tree bound sums. -/
def connectedFinsetsContaining (p : ι) : Set (Finset ι) :=
  {C | p ∈ C ∧ (Γ.induce (C : Set ι)).Connected}

omit [DecidableEq ι] in
@[simp] theorem mem_connectedFinsetsContaining {C : Finset ι} :
    C ∈ Γ.connectedFinsetsContaining p ↔ p ∈ C ∧ (Γ.induce (C : Set ι)).Connected :=
  Iff.rfl

open Classical in
/-- **A sum over the sets `D ⊆ U \ {p}` connected together with `p`** is a sum over the connected
sets `C ∋ p` in `U`, of the value at `C \ {p}`. -/
theorem sum_connected_insert_erase_eq {β : Type*} [AddCommMonoid β] (F : Finset ι → β)
    (hp : p ∈ U) :
    ∑ D ∈ (U.erase p).powerset with (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected, F D =
      ∑ C ∈ U.powerset with p ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected,
        F (C.erase p) := by
  symm
  refine sum_nbij' (fun C ↦ C.erase p) (insert p) (fun C hC ↦ ?_) (fun D hD ↦ ?_) (fun C hC ↦ ?_)
    (fun D hD ↦ ?_) fun C _ ↦ rfl
  · obtain ⟨hCU, hpC, hC⟩ := mem_filter.1 hC
    exact mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase p (mem_powerset.1 hCU)), by
      rwa [insert_erase hpC]⟩
  · obtain ⟨hDU, hD⟩ := mem_filter.1 hD
    exact mem_filter.2 ⟨mem_powerset.2 (insert_subset hp
      ((mem_powerset.1 hDU).trans (erase_subset p U))), mem_insert_self p D, hD⟩
  · exact insert_erase (mem_filter.1 hC).2.1
  · exact erase_insert fun h ↦ notMem_erase p U (mem_powerset.1 (mem_filter.1 hD).1 h)

open Classical in
/-- **The sum over the connected sets `C ∋ p`** of the products of the weights of `C \ {p}`, for the
sets `C ⊆ U`. -/
theorem connectedSum_erase_eq (hp : p ∈ U) : Γ.connectedSum w (U.erase p) p =
    ∑ C ∈ U.powerset with p ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected,
      ∏ i ∈ C.erase p, w i :=
  sum_connected_insert_erase_eq (fun D ↦ ∏ i ∈ D, w i) hp

open Classical in
/-- The sum over the connected sets `C ∋ p` of the products of the weights of `C`. -/
theorem mul_connectedSum_erase_eq (hp : p ∈ U) : w p * Γ.connectedSum w (U.erase p) p =
    ∑ C ∈ U.powerset with p ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected,
      ∏ i ∈ C, w i := by
  rw [connectedSum_erase_eq hp, mul_sum]
  exact sum_congr rfl fun C hC ↦ mul_prod_erase C w (mem_filter.1 hC).2.1

/-- **Every component of `D` contains a neighbour of `p`**, if `D ∪ {p}` is connected and
`p ∉ D`. -/
theorem exists_adj_of_connected_insert {D : Finset ι} (hp : p ∉ D)
    (h : (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected) {C : Finset ι}
    (hC : C ∈ (Γ.componentsIn D).parts) : ∃ q ∈ C, Γ.Adj q p := by
  by_contra! hno
  have hCD : C ⊆ D := (Γ.componentsIn D).le hC
  have hsep : Γ.Separated (C : Set ι) ((insert p (D \ C) : Finset ι) : Set ι) := by
    intro x hx y hy
    rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy
    · exact ⟨fun hxp ↦ hp (hxp ▸ hCD hx), hno x hx⟩
    · exact separated_sdiff_of_mem_parts hC le_rfl x hx y hy
  obtain ⟨c, hc⟩ := (Γ.componentsIn D).nonempty_of_mem_parts hC
  have hsub : ((insert p D : Finset ι) : Set ι) ⊆ C ∪ ((insert p (D \ C) : Finset ι) : Set ι) := by
    intro x hx
    simp only [coe_insert, Set.mem_insert_iff, mem_coe, coe_sdiff, Set.mem_union,
      Set.mem_sdiff] at hx ⊢
    tauto
  rcases hsep.subset_or_subset h hsub with h | h
  · exact hp (hCD (h (mem_insert_self _ _)))
  · exact (hsep c hc c (h (mem_insert_of_mem (hCD hc)))).1 rfl

/-- **The connected sets are controlled by the connected sets which contain a neighbour**: with `𝒞`
the connected sets `C ⊆ U` which contain a neighbour of `p`, the sum `connectedSum` is at most
`exp (Σ_{C ∈ 𝒞} Π_C w)`, a set being determined by its components. -/
theorem connectedSum_le_exp_sum (hw : ∀ i, 0 ≤ w i) (hp : p ∉ U)
    (𝒞 : Finset (Finset ι)) (h𝒞 : ∀ C ⊆ U, (Γ.induce (C : Set ι)).Connected →
      (∃ q ∈ C, Γ.Adj q p) → C ∈ 𝒞) :
    Γ.connectedSum w U p ≤ Real.exp (∑ C ∈ 𝒞, ∏ i ∈ C, w i) := by
  classical
  have hprod : ∀ C : Finset ι, 0 ≤ ∏ i ∈ C, w i := fun C ↦ prod_nonneg fun i _ ↦ hw i
  have hinj := parts_componentsIn_injective Γ
  calc Γ.connectedSum w U p
      = ∑ S ∈ ({D ∈ U.powerset | (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected}).image
          fun D ↦ (Γ.componentsIn D).parts, ∏ C ∈ S, ∏ i ∈ C, w i := by
        rw [sum_image hinj.injOn, connectedSum]
        refine sum_congr (by congr) fun D _ ↦ ?_
        exact (prod_congr (Γ.componentsIn D).biUnion_parts.symm fun _ _ ↦ rfl).trans
          (prod_biUnion (Γ.componentsIn D).disjoint)
    _ ≤ ∑ S ∈ 𝒞.powerset, ∏ C ∈ S, ∏ i ∈ C, w i := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun S _ _ ↦
          prod_nonneg fun C _ ↦ hprod C
        obtain ⟨D, hD, rfl⟩ := mem_image.1 hS
        obtain ⟨hDU, hD⟩ := mem_filter.1 hD
        rw [mem_powerset] at hDU ⊢
        exact fun C hC ↦ h𝒞 C (((Γ.componentsIn D).le hC).trans hDU)
          (connected_induce_of_mem_parts hC)
          (exists_adj_of_connected_insert (fun h ↦ hp (hDU h)) hD hC)
    _ = ∏ C ∈ 𝒞, (1 + ∏ i ∈ C, w i) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ C ∈ 𝒞, ∏ i ∈ C, w i) := by
        rw [Real.exp_sum]
        refine prod_le_prod₀ (fun C _ ↦ by linarith [hprod C]) fun C _ ↦ ?_
        linarith [Real.add_one_le_exp (∏ i ∈ C, w i)]

/-! ### The condition of Kotecký and Preiss -/

variable (Γ) in
/-- **The condition of Kotecký and Preiss on a graph** (Kotecký–Preiss, Core `eq:kotecky-preiss`):
for weights `w` and `a` on the vertices, `Σ_{q ~ p} w(q) e^{a(q)} ≤ a(p)` for every vertex `p`,
over every finite set of neighbours of `p`; for `w ≥ 0` this is the condition on the sum over all
the neighbours.  The adjacency of a graph is irreflexive; the condition of a gas, whose
incompatibility is reflexive, gives it on the graph of its incompatibility
(`CoreLean.WilsonLoop.HardCoreGas.KP.isKP_fromRel`). -/
def IsKP (w a : ι → ℝ) : Prop :=
  ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) → ∑ q ∈ s, w q * Real.exp (a q) ≤ a p

namespace IsKP

omit [DecidableEq ι] in
/-- The condition of Kotecký and Preiss on a finite set of neighbours of `p`. -/
theorem sum_le (h : Γ.IsKP w a) {s : Finset ι} (hs : ∀ q ∈ s, Γ.Adj q p) :
    ∑ q ∈ s, w q * Real.exp (a q) ≤ a p :=
  h p s hs

omit [DecidableEq ι] in
/-- The condition of Kotecký and Preiss on the neighbours of `p` in a finite set. -/
theorem sum_filter_le [DecidableRel Γ.Adj] (h : Γ.IsKP w a) (p : ι) (s : Finset ι) :
    ∑ q ∈ s with Γ.Adj q p, w q * Real.exp (a q) ≤ a p :=
  h p _ fun _ hq ↦ (mem_filter.1 hq).2

omit [DecidableEq ι] in
/-- Under the condition of Kotecký and Preiss, `a ≥ 0` (the empty set of neighbours). -/
theorem nonneg (h : Γ.IsKP w a) (p : ι) : 0 ≤ a p := by
  simpa using h p ∅ (by simp)

omit [DecidableEq ι] in
/-- The condition of Kotecký and Preiss persists for smaller weights `w`. -/
theorem mono {w' : ι → ℝ} (h : Γ.IsKP w a) (hw : ∀ i, w' i ≤ w i) : Γ.IsKP w' a :=
  fun p s hs ↦ (sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hw q)
    (Real.exp_pos _).le).trans (h p s hs)

omit [DecidableEq ι] in
/-- **The condition of Kotecký and Preiss on a subgraph**: it passes to the graph pulled back along
an embedding of the vertices. -/
theorem comap {ι' : Type*} (h : Γ.IsKP w a) (f : ι' ↪ ι) :
    (Γ.comap f).IsKP (w ∘ f) (a ∘ f) := fun p s hs ↦ by
  classical
  simpa using h (f p) (s.map f) (by simpa using hs)

end IsKP

omit [DecidableEq ι] in
/-- **A condition over the related vertices holds over the neighbours in `fromRel r`**, for a
symmetric relation `r`. -/
theorem forall_adj_fromRel_of_forall {r : ι → ι → Prop} [Std.Symm r]
    {P : ι → Finset ι → Prop} (h : ∀ p (s : Finset ι), (∀ q ∈ s, r q p) → P p s) (p : ι)
    (s : Finset ι) (hs : ∀ q ∈ s, (fromRel r).Adj q p) : P p s :=
  h p s fun q hq ↦ ((fromRel_adj r q p).1 (hs q hq)).2.elim id fun h ↦ Std.Symm.symm _ _ h

omit [DecidableEq ι] in
/-- **The condition of Kotecký and Preiss for a symmetric relation** gives it on the graph of the
relation. -/
theorem isKP_fromRel {r : ι → ι → Prop} [Std.Symm r]
    (h : ∀ p (s : Finset ι), (∀ q ∈ s, r q p) → ∑ q ∈ s, w q * Real.exp (a q) ≤ a p) :
    (fromRel r).IsKP w a :=
  forall_adj_fromRel_of_forall h

/-! ### The criterion of Kotecký and Preiss -/

variable (Γ) in
open Classical in
/-- **The connected sets in `U` which contain a neighbour of `p`**: the sets `C ⊆ U` connected in
`Γ` with a vertex adjacent to `p`.  A set `D ⊆ U` with `D ∪ {p}` connected, `p ∉ D`, is the
disjoint union of such sets, its components (`exists_adj_of_connected_insert`). -/
noncomputable def connectedFinsetsAdj (U : Finset ι) (p : ι) : Finset (Finset ι) :=
  {C ∈ U.powerset | (Γ.induce (C : Set ι)).Connected ∧ ∃ q ∈ C, Γ.Adj q p}

omit [DecidableEq ι] in
@[simp] theorem mem_connectedFinsetsAdj {C : Finset ι} : C ∈ Γ.connectedFinsetsAdj U p ↔
    C ⊆ U ∧ (Γ.induce (C : Set ι)).Connected ∧ ∃ q ∈ C, Γ.Adj q p := by
  classical
  simp [connectedFinsetsAdj]

open Classical in
/-- **A sum over the connected sets which contain a neighbour of `p`** is at most the sum over the
neighbours `q` of `p` of the sums over the connected sets `C ∋ q`, for nonnegative summands. -/
theorem sum_connectedFinsetsAdj_le_sum_sum {F : Finset ι → ℝ} (hF : ∀ C, 0 ≤ F C) :
    ∑ C ∈ Γ.connectedFinsetsAdj U p, F C ≤ ∑ q ∈ U with Γ.Adj q p,
      ∑ C ∈ U.powerset with q ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected, F C := by
  refine (sum_le_sum_sum_of_forall_exists_mem (t := {q ∈ U | Γ.Adj q p})
    (u := fun q ↦ {C ∈ Γ.connectedFinsetsAdj U p | q ∈ C}) (fun C hC ↦ ?_)
    fun _ _ C _ ↦ hF C).trans (sum_le_sum fun q _ ↦ ?_)
  · obtain ⟨hCU, -, q, hqC, hq⟩ := mem_connectedFinsetsAdj.1 hC
    exact ⟨q, mem_filter.2 ⟨hCU hqC, hq⟩, mem_filter.2 ⟨hC, hqC⟩⟩
  refine sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_) fun C _ _ ↦ hF C
  obtain ⟨hC, hqC⟩ := mem_filter.1 hC
  obtain ⟨hCU, hconn, -⟩ := mem_connectedFinsetsAdj.1 hC
  exact mem_filter.2 ⟨mem_powerset.2 hCU, hqC, hconn⟩

/-- **The connected sets which contain a neighbour of `p`, by the sums over connected sets**: under
the condition of Kotecký and Preiss, if the sum over the connected sets `C ∋ q` in `U` of the
products of the weights of `C \ {q}` is at most `e^{a(q)}` for every `q ∈ U`, the sum over the
connected sets in `U` which contain a neighbour of `p` of the products of the weights is at most
`a(p)`. -/
theorem sum_connectedFinsetsAdj_le (hw : ∀ i, 0 ≤ w i) (hKP : Γ.IsKP w a)
    (h : ∀ q ∈ U, Γ.connectedSum w (U.erase q) q ≤ Real.exp (a q)) :
    ∑ C ∈ Γ.connectedFinsetsAdj U p, ∏ i ∈ C, w i ≤ a p := by
  classical
  refine ((sum_connectedFinsetsAdj_le_sum_sum fun C ↦ prod_nonneg fun i _ ↦ hw i).trans
    (sum_le_sum fun q hq ↦ ?_)).trans (hKP p _ fun _ hq ↦ (mem_filter.1 hq).2)
  have hqU := (mem_filter.1 hq).1
  rw [← mul_connectedSum_erase_eq hqU]
  exact mul_le_mul_of_nonneg_left (h q hqU) (hw q)

/-- **The criterion of Kotecký and Preiss for the sums over connected sets**, on a graph with any
set of vertices: under the condition of Kotecký and Preiss (`IsKP`) the sum over the connected sets
`C ∋ p` in a finite set of the products of the weights of `C \ {p}` is at most `e^{a(p)}`. -/
theorem connectedSum_le_exp_of_isKP (hw : ∀ i, 0 ≤ w i) (hKP : Γ.IsKP w a) (hp : p ∉ U) :
    Γ.connectedSum w U p ≤ Real.exp (a p) := by
  induction U using Finset.strongInduction generalizing p with
  | H U ih =>
  exact (connectedSum_le_exp_sum hw hp (Γ.connectedFinsetsAdj U p) fun C hC h hq ↦
    mem_connectedFinsetsAdj.2 ⟨hC, h, hq⟩).trans (Real.exp_le_exp.2
      (sum_connectedFinsetsAdj_le hw hKP fun q hq ↦
        ih (U.erase q) (erase_ssubset hq) (notMem_erase q U)))

/-- **The criterion of Kotecký and Preiss for the sums over connected sets**: if
`Σ_{q ~ p} w(q) e^{a(q)} ≤ a(p)` for every vertex `p`, the sum over the connected sets `C ∋ p` of
the products of the weights of `C \ {p}` is at most `e^{a(p)}`. -/
theorem connectedSum_le_exp [Fintype ι] [DecidableRel Γ.Adj] (hw : ∀ i, 0 ≤ w i)
    (hKP : ∀ p, ∑ q with Γ.Adj q p, w q * Real.exp (a q) ≤ a p) (hp : p ∉ U) :
    Γ.connectedSum w U p ≤ Real.exp (a p) :=
  connectedSum_le_exp_of_isKP hw (fun p _ hs ↦ le_trans (sum_le_sum_of_subset_of_nonneg
    (fun q hq ↦ mem_filter.2 ⟨mem_univ q, hs q hq⟩) fun q _ _ ↦
      mul_nonneg (hw q) (Real.exp_pos _).le) (hKP p)) hp

open Classical in
/-- **The connected sets which contain a vertex, weighted by the number of their vertices**: in a
finite graph of degree at most `Δ` the sum of `ρ^{#X}` over the connected sets `X ∋ x` is at most
`ρ e^a`, if `Δ ρ e^a ≤ a` (the criterion of Kotecký and Preiss with constant weights).

`CoreLean.sum_animals_le` and `CoreLean.domain_sum_finset` (`CoreLean/CubeCount.lean`) bound such
sums for the degree `8` and the weights `e^{-κ d(X)}`, by counting the connected sets of `n`
vertices. -/
theorem sum_pow_card_connected_mem_le [Fintype ι] (Γ : SimpleGraph ι) {Δ : ℕ}
    (hΔ : ∀ v, Γ.degree v ≤ Δ) {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : Δ * (ρ * Real.exp a) ≤ a) (x : ι) :
    ∑ X with x ∈ X ∧ (Γ.induce ((X : Finset ι) : Set ι)).Connected, ρ ^ #X ≤
      ρ * Real.exp a := by
  have hKP : ∀ p, ∑ q with Γ.Adj q p, ρ * Real.exp a ≤ a := fun p ↦ by
    rw [sum_const, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)) ha
    exact (card_le_card fun q hq ↦ (mem_neighborFinset _ _ _).2 (mem_filter.1 hq).2.symm).trans
      ((Γ.card_neighborFinset_eq_degree p).trans_le (hΔ p))
  calc ∑ X with x ∈ X ∧ (Γ.induce ((X : Finset ι) : Set ι)).Connected, ρ ^ #X
      = ρ * Γ.connectedSum (fun _ ↦ ρ) (univ.erase x) x := by
        rw [mul_connectedSum_erase_eq (w := fun _ ↦ ρ) (mem_univ x), powerset_univ]
        exact sum_congr rfl fun X _ ↦ (prod_const ρ).symm
    _ ≤ ρ * Real.exp a := mul_le_mul_of_nonneg_left
        (connectedSum_le_exp (a := fun _ ↦ a) (fun _ ↦ hρ) hKP (notMem_erase x univ)) hρ

/-! ### Sums with a marked vertex -/

open Classical in
/-- **The sum over the sets `D ⊆ U` which are connected together with `p`, with a marked vertex**:
the sum over `D` and over a vertex `v ∈ D` of `m(v)` times the products of the weights of
`D \ {v}`. -/
noncomputable def markedConnectedSum (w m : ι → ℝ) (U : Finset ι) (p : ι) : ℝ :=
  ∑ D ∈ U.powerset with (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected,
    ∑ v ∈ D, m v * ∏ i ∈ D.erase v, w i

open Classical in
/-- **The sum over the connected sets `C ∋ p` with a marked vertex `v ≠ p`** of `m(v)` times the
products of the weights of `C \ {p, v}`, for the sets `C ⊆ U`. -/
theorem markedConnectedSum_erase_eq (m : ι → ℝ) (hp : p ∈ U) :
    Γ.markedConnectedSum w m (U.erase p) p =
      ∑ C ∈ U.powerset with p ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected,
        ∑ v ∈ C.erase p, m v * ∏ i ∈ (C.erase p).erase v, w i :=
  sum_connected_insert_erase_eq (fun D ↦ ∑ v ∈ D, m v * ∏ i ∈ D.erase v, w i) hp

open Classical in
/-- **The marked sums over the connected sets `C ∋ q`**: the sum over the connected sets `C ∋ q` in
`U` and over a marked vertex `v ∈ C` of `m(v)` times the products of the weights of `C \ {v}` is
`m(q) connectedSum + w(q) markedConnectedSum`, the vertex `q` being marked or not. -/
theorem mul_connectedSum_add_mul_markedConnectedSum_erase {q : ι} (m : ι → ℝ) (hq : q ∈ U) :
    m q * Γ.connectedSum w (U.erase q) q + w q * Γ.markedConnectedSum w m (U.erase q) q =
      ∑ C ∈ U.powerset with q ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected,
        ∑ v ∈ C, m v * ∏ i ∈ C.erase v, w i := by
  rw [connectedSum_erase_eq hq, markedConnectedSum_erase_eq m hq, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun C hC ↦ ?_
  have hqC := (mem_filter.1 hC).2.1
  rw [← add_sum_erase C _ hqC, mul_sum]
  congr 1
  refine sum_congr rfl fun v hv ↦ ?_
  rw [erase_right_comm, ← mul_prod_erase (C.erase v) w
    (mem_erase.2 ⟨fun h ↦ (mem_erase.1 hv).1 h.symm, hqC⟩)]
  ring

/-- **The sets with a marked vertex are controlled by the connected sets which contain a
neighbour**: with `𝒞` the connected sets `C ⊆ U` which contain a neighbour of `p`, the sum
`markedConnectedSum` is at most `(Σ_{C ∈ 𝒞} Σ_{v ∈ C} m(v) Π_{C \ {v}} w) exp (Σ_{C ∈ 𝒞} Π_C w)`:
the marked vertex lies in one component of `D`. -/
theorem markedConnectedSum_le_mul_exp_sum {m : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hp : p ∉ U) (𝒞 : Finset (Finset ι)) (h𝒞 : ∀ C ⊆ U, (Γ.induce (C : Set ι)).Connected →
      (∃ q ∈ C, Γ.Adj q p) → C ∈ 𝒞) :
    Γ.markedConnectedSum w m U p ≤ (∑ C ∈ 𝒞, ∑ v ∈ C, m v * ∏ i ∈ C.erase v, w i) *
      Real.exp (∑ C ∈ 𝒞, ∏ i ∈ C, w i) := by
  classical
  set W : Finset ι → ℝ := fun C ↦ ∏ i ∈ C, w i
  set M : Finset ι → ℝ := fun C ↦ ∑ v ∈ C, m v * ∏ i ∈ C.erase v, w i
  have hW : ∀ C, 0 ≤ W C := fun C ↦ prod_nonneg fun i _ ↦ hw i
  have hM : ∀ C, 0 ≤ M C := fun C ↦ sum_nonneg fun v _ ↦ mul_nonneg (hm v) (hW _)
  have hinj := parts_componentsIn_injective Γ
  calc Γ.markedConnectedSum w m U p
      = ∑ S ∈ ({D ∈ U.powerset | (Γ.induce ((insert p D : Finset ι) : Set ι)).Connected}).image
          fun D ↦ (Γ.componentsIn D).parts, ∑ C ∈ S, M C * ∏ C' ∈ S.erase C, W C' := by
        rw [sum_image hinj.injOn, markedConnectedSum]
        refine sum_congr (by congr) fun D _ ↦ ?_
        conv_lhs => rw [← (Γ.componentsIn D).biUnion_parts]
        exact sum_mul_prod_erase_biUnion (Γ.componentsIn D).disjoint m w
    _ ≤ ∑ S ∈ 𝒞.powerset, ∑ C ∈ S, M C * ∏ C' ∈ S.erase C, W C' := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun S _ _ ↦
          sum_nonneg fun C _ ↦ mul_nonneg (hM C) (prod_nonneg fun C' _ ↦ hW C')
        obtain ⟨D, hD, rfl⟩ := mem_image.1 hS
        obtain ⟨hDU, hD⟩ := mem_filter.1 hD
        rw [mem_powerset] at hDU ⊢
        exact fun C hC ↦ h𝒞 C (((Γ.componentsIn D).le hC).trans hDU)
          (connected_induce_of_mem_parts hC)
          (exists_adj_of_connected_insert (fun h ↦ hp (hDU h)) hD hC)
    _ = ∑ C ∈ 𝒞, M C * ∏ C' ∈ 𝒞.erase C, (1 + W C') := by
        rw [sum_powerset_sum_mul_prod_erase]
    _ ≤ ∑ C ∈ 𝒞, M C * Real.exp (∑ C' ∈ 𝒞, W C') := by
        refine sum_le_sum fun C hC ↦ mul_le_mul_of_nonneg_left ?_ (hM C)
        rw [Real.exp_sum, ← mul_prod_erase 𝒞 _ hC]
        refine (prod_le_prod₀ (fun C' _ ↦ by linarith [hW C']) fun C' _ ↦ ?_).trans
          (le_mul_of_one_le_left (prod_nonneg fun C' _ ↦ (Real.exp_pos _).le)
            (Real.one_le_exp (hW C)))
        linarith [Real.add_one_le_exp (W C')]
    _ = _ := (sum_mul ..).symm

/-- **The criterion of Kotecký and Preiss with a marked vertex**: if the weights `w` satisfy the
condition of Kotecký and Preiss with `a`, and the marks `m` satisfy
`Σ_{q ~ p} (m(q) + w(q) η(q)) e^{a(q)} ≤ η(p)` over every finite set of neighbours, then the sum
over the connected sets `C ∋ p` in a finite set and over a marked vertex `v ∈ C \ {p}` of `m(v)`
times the products of the weights of `C \ {p, v}` is at most `η(p) e^{a(p)}`. -/
theorem markedConnectedSum_le_mul_exp {m η : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hKP : Γ.IsKP w a)
    (hKPm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, (m q + w q * η q) * Real.exp (a q) ≤ η p)
    (hp : p ∉ U) : Γ.markedConnectedSum w m U p ≤ η p * Real.exp (a p) := by
  classical
  have hη : ∀ i, 0 ≤ η i := fun i ↦ by simpa using hKPm i ∅ (by simp)
  induction U using Finset.strongInduction generalizing p with
  | H U ih =>
  refine (markedConnectedSum_le_mul_exp_sum hw hm hp (Γ.connectedFinsetsAdj U p) fun C hC h hq ↦
    mem_connectedFinsetsAdj.2 ⟨hC, h, hq⟩).trans (mul_le_mul ?_ (Real.exp_le_exp.2
      (sum_connectedFinsetsAdj_le hw hKP fun q _ ↦ connectedSum_le_exp_of_isKP hw hKP
        (notMem_erase q U))) (Real.exp_pos _).le (hη p))
  refine ((sum_connectedFinsetsAdj_le_sum_sum fun C ↦ sum_nonneg fun v _ ↦
    mul_nonneg (hm v) (prod_nonneg fun i _ ↦ hw i)).trans (sum_le_sum fun q hq ↦ ?_)).trans
      (hKPm p _ fun _ hq ↦ (mem_filter.1 hq).2)
  have hqU := (mem_filter.1 hq).1
  rw [← Γ.mul_connectedSum_add_mul_markedConnectedSum_erase m hqU, add_mul, mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (connectedSum_le_exp_of_isKP hw hKP (notMem_erase q U)) (hm q))
    (mul_le_mul_of_nonneg_left (ih (U.erase q) (erase_ssubset hqU) (notMem_erase q U)) (hw q))

/-! ### The tree bound -/

open Classical in
/-- **Sums over all the finite connected sets which contain `p`**: if the sums of a nonnegative
function over the connected sets `C ∋ p` inside the finite sets `U ∋ p` are at most `B`, so are
its sums over the finite families of finite connected sets `C ∋ p`. -/
theorem sum_connected_le_of_forall_finset (f : Finset ι → ℝ) {B : ℝ} (hf : ∀ C, 0 ≤ f C)
    (h : ∀ U : Finset ι, p ∈ U → ∑ C ∈ U.powerset with
      p ∈ C ∧ (Γ.induce ((C : Finset ι) : Set ι)).Connected, f C ≤ B)
    (𝒮 : Finset (Γ.connectedFinsetsContaining p)) :
    ∑ C ∈ 𝒮, f C.1 ≤ B := by
  refine ((sum_map 𝒮 (Function.Embedding.subtype _) f).symm.le.trans ?_).trans
    (h (insert p (𝒮.biUnion Subtype.val)) (mem_insert_self _ _))
  refine sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_) fun C _ _ ↦ hf C
  obtain ⟨C, hC𝒮, rfl⟩ := mem_map.1 hC
  refine mem_filter.2 ⟨mem_powerset.2 ((subset_biUnion_of_mem Subtype.val hC𝒮).trans
    (subset_insert _ _)), ?_⟩
  exact C.2

omit [DecidableEq ι] in
/-- **The condition of the tree bound** ([WL] `eq:tree-condition`),
`Σ_{q ~ p} w(q) e^{2b(q)} ≤ b(p)/2`, gives the condition of Kotecký and Preiss with `a = b/2`. -/
theorem isKP_half_of_tree_condition {b : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2) :
    Γ.IsKP w fun i ↦ b i / 2 := fun p s hs ↦ by
  have hb : ∀ i, 0 ≤ b i := fun i ↦ by
    linarith [show (0 : ℝ) ≤ b i / 2 by simpa using hKP i ∅ (by simp)]
  exact (sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith [hb q])) (hw q)).trans (hKP p s hs)

/-- **The tree bound** ([WL] `lem:tree-bound` (i)), over the finite families of connected sets: if
`Σ_{q ~ p} w(q) e^{2b(q)} ≤ b(p)/2` for every vertex `p`, the sum over a finite family of finite
connected sets `C ∋ p` of the products of the weights of `C \ {p}` is at most `e^{b(p)/2}`. -/
theorem sum_prod_erase_le_exp_of_tree_condition {b : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2)
    (p : ι) (𝒮 : Finset (Γ.connectedFinsetsContaining p)) :
    ∑ C ∈ 𝒮, ∏ i ∈ C.1.erase p, w i ≤ Real.exp (b p / 2) := by
  refine sum_connected_le_of_forall_finset (fun C ↦ ∏ i ∈ C.erase p, w i)
    (fun _ ↦ prod_nonneg fun i _ ↦ hw i) (fun U hp ↦ ?_) 𝒮
  rw [← connectedSum_erase_eq hp]
  exact connectedSum_le_exp_of_isKP hw (isKP_half_of_tree_condition hw hKP) (notMem_erase p U)

/-- **The tree bound** ([WL] `lem:tree-bound` (i)): if `Σ_{q ~ p} w(q) e^{2b(q)} ≤ b(p)/2` for every
vertex `p` (over the finite sets of neighbours, which is the condition on the sum over all the
neighbours for nonnegative weights), the products of the weights of `C \ {p}` are summable over the
finite connected sets `C ∋ p`, with the sum at most `e^{b(p)/2}`
(`tsum_prod_erase_le_exp_of_tree_condition`). -/
theorem summable_prod_erase_of_tree_condition {b : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2) (p : ι) :
    Summable fun C : Γ.connectedFinsetsContaining p ↦ ∏ i ∈ C.1.erase p, w i :=
  summable_of_sum_le (fun _ ↦ prod_nonneg fun i _ ↦ hw i)
    (sum_prod_erase_le_exp_of_tree_condition hw hKP p)

/-- **The tree bound** ([WL] `lem:tree-bound` (i)): if `Σ_{q ~ p} w(q) e^{2b(q)} ≤ b(p)/2` for every
vertex `p`, the sum over the finite connected sets `C ∋ p` of the products of the weights of
`C \ {p}` is at most `e^{b(p)/2}`. -/
theorem tsum_prod_erase_le_exp_of_tree_condition {b : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2) (p : ι) :
    ∑' C : Γ.connectedFinsetsContaining p, ∏ i ∈ C.1.erase p, w i ≤ Real.exp (b p / 2) :=
  Real.tsum_le_of_sum_le (fun _ ↦ prod_nonneg fun i _ ↦ hw i)
    (sum_prod_erase_le_exp_of_tree_condition hw hKP p)

omit [DecidableEq ι] in
/-- **The conditions of the tree bound with a marked vertex** give the condition on the marks of
`markedConnectedSum_le_mul_exp` with `a = b/2` and `η = ε b`. -/
theorem tree_condition_marked {b m : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hε : 0 ≤ ε)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2)
    (hKPm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, m q * Real.exp (2 * b q) ≤ ε * b p / 2)
    (p : ι) (s : Finset ι) (hs : ∀ q ∈ s, Γ.Adj q p) :
    ∑ q ∈ s, (m q + w q * (ε * b q)) * Real.exp (b q / 2) ≤ ε * b p := by
  have hb : ∀ i, 0 ≤ b i := fun i ↦ by
    linarith [show (0 : ℝ) ≤ b i / 2 by simpa using hKP i ∅ (by simp)]
  calc ∑ q ∈ s, (m q + w q * (ε * b q)) * Real.exp (b q / 2)
      ≤ ∑ q ∈ s, (m q * Real.exp (2 * b q) + ε * (w q * Real.exp (2 * b q))) :=
        sum_le_sum fun q _ ↦ by
          have h₁ := Real.exp_le_exp.2 (show b q / 2 ≤ 2 * b q by linarith [hb q])
          have h₂ := Real.mul_exp_half_le_exp_two_mul (hb q)
          nlinarith [mul_nonneg (hm q) (sub_nonneg.2 h₁),
            mul_nonneg (mul_nonneg (hw q) hε) (sub_nonneg.2 h₂)]
    _ ≤ ε * b p / 2 + ε * (b p / 2) := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add (hKPm p s hs) (mul_le_mul_of_nonneg_left (hKP p s hs) hε)
    _ = ε * b p := by ring

/-- **The tree bound with a marked vertex** ([WL] `lem:tree-bound` (ii)), over the finite families
of connected sets: under the condition of the tree bound, if the marks satisfy
`Σ_{q ~ p} m(q) e^{2b(q)} ≤ ε b(p)/2` for every vertex `p`, the sum over a finite family of finite
connected sets `C ∋ p` and over a marked vertex `v ∈ C \ {p}` of `m(v)` times the products of the
weights of `C \ {p, v}` is at most `ε b(p) e^{b(p)/2}`. -/
theorem sum_marked_le_mul_exp_of_tree_condition {b m : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, 0 ≤ m i) (hε : 0 ≤ ε)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2)
    (hKPm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, m q * Real.exp (2 * b q) ≤ ε * b p / 2)
    (p : ι) (𝒮 : Finset (Γ.connectedFinsetsContaining p)) :
    ∑ C ∈ 𝒮, ∑ v ∈ C.1.erase p, m v * ∏ i ∈ (C.1.erase p).erase v, w i ≤
      ε * b p * Real.exp (b p / 2) := by
  refine sum_connected_le_of_forall_finset
    (fun C ↦ ∑ v ∈ C.erase p, m v * ∏ i ∈ (C.erase p).erase v, w i)
    (fun _ ↦ sum_nonneg fun v _ ↦ mul_nonneg (hm v) (prod_nonneg fun i _ ↦ hw i))
    (fun U hp ↦ ?_) 𝒮
  rw [← markedConnectedSum_erase_eq m hp]
  exact markedConnectedSum_le_mul_exp hw hm (isKP_half_of_tree_condition hw hKP)
    (tree_condition_marked hw hm hε hKP hKPm) (notMem_erase p U)

/-- **The tree bound with a marked vertex** ([WL] `lem:tree-bound` (ii)): under the condition of
the tree bound, if the marks satisfy `Σ_{q ~ p} m(q) e^{2b(q)} ≤ ε b(p)/2` for every vertex `p`,
the sums over a marked vertex `v ∈ C \ {p}` of `m(v)` times the products of the weights of
`C \ {p, v}` are summable over the finite connected sets `C ∋ p`
(`tsum_marked_le_mul_exp_of_tree_condition`). -/
theorem summable_marked_of_tree_condition {b m : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, 0 ≤ m i) (hε : 0 ≤ ε)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2)
    (hKPm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, m q * Real.exp (2 * b q) ≤ ε * b p / 2) (p : ι) :
    Summable fun C : Γ.connectedFinsetsContaining p ↦
      ∑ v ∈ C.1.erase p, m v * ∏ i ∈ (C.1.erase p).erase v, w i :=
  summable_of_sum_le (fun _ ↦ sum_nonneg fun v _ ↦ mul_nonneg (hm v)
    (prod_nonneg fun i _ ↦ hw i)) (sum_marked_le_mul_exp_of_tree_condition hw hm hε hKP hKPm p)

/-- **The tree bound with a marked vertex** ([WL] `lem:tree-bound` (ii)): if
`Σ_{q ~ p} w(q) e^{2b(q)} ≤ b(p)/2` and `Σ_{q ~ p} m(q) e^{2b(q)} ≤ ε b(p)/2` for every vertex `p`,
the sum over the finite connected sets `C ∋ p` and over a marked vertex `v ∈ C \ {p}` of `m(v)`
times the products of the weights of `C \ {p, v}` is at most `ε b(p) e^{b(p)/2}`. -/
theorem tsum_marked_le_mul_exp_of_tree_condition {b m : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, 0 ≤ m i) (hε : 0 ≤ ε)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2)
    (hKPm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, m q * Real.exp (2 * b q) ≤ ε * b p / 2) (p : ι) :
    ∑' C : Γ.connectedFinsetsContaining p,
      ∑ v ∈ C.1.erase p, m v * ∏ i ∈ (C.1.erase p).erase v, w i ≤
        ε * b p * Real.exp (b p / 2) :=
  Real.tsum_le_of_sum_le (fun _ ↦ sum_nonneg fun v _ ↦ mul_nonneg (hm v)
    (prod_nonneg fun i _ ↦ hw i)) (sum_marked_le_mul_exp_of_tree_condition hw hm hε hKP hKPm p)

/-! ### The tree bound for a symmetric relation -/

/-- **The tree bound for a symmetric relation** ([WL] `lem:tree-bound` (i), for [WL]'s symmetric
relation `∼`): if `Σ_{q ∼ p} w(q) e^{2b(q)} ≤ b(p)/2` for every `p`, the sum over the finite sets
`C ∋ p` connected in the graph of `∼` of the products of the weights of `C \ {p}` is at most
`e^{b(p)/2}`. -/
theorem tsum_prod_erase_le_exp_of_tree_condition_fromRel {r : ι → ι → Prop} {b : ι → ℝ}
    [Std.Symm r] (hw : ∀ i, 0 ≤ w i)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, r q p) → ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2)
    (p : ι) :
    ∑' C : (fromRel r).connectedFinsetsContaining p, ∏ i ∈ C.1.erase p, w i ≤
      Real.exp (b p / 2) :=
  tsum_prod_erase_le_exp_of_tree_condition hw (forall_adj_fromRel_of_forall hKP) p

/-- **The tree bound with a marked vertex for a symmetric relation** ([WL] `lem:tree-bound` (ii),
for [WL]'s symmetric relation `∼`). -/
theorem tsum_marked_le_mul_exp_of_tree_condition_fromRel {r : ι → ι → Prop} {b m : ι → ℝ}
    {ε : ℝ} [Std.Symm r] (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i) (hε : 0 ≤ ε)
    (hKP : ∀ p (s : Finset ι), (∀ q ∈ s, r q p) → ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2)
    (hKPm : ∀ p (s : Finset ι), (∀ q ∈ s, r q p) →
      ∑ q ∈ s, m q * Real.exp (2 * b q) ≤ ε * b p / 2) (p : ι) :
    ∑' C : (fromRel r).connectedFinsetsContaining p,
      ∑ v ∈ C.1.erase p, m v * ∏ i ∈ (C.1.erase p).erase v, w i ≤
        ε * b p * Real.exp (b p / 2) :=
  tsum_marked_le_mul_exp_of_tree_condition hw hm hε (forall_adj_fromRel_of_forall hKP)
    (forall_adj_fromRel_of_forall hKPm) p

end SimpleGraph
