module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Partition.Finpartition
public import CoreLean.WilsonLoop.ForMathlib.Logic.Relation
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.MergeClasses

/-!
# The connected components of a finite set of vertices

For a graph `Γ` on `α` and a finite set `s` of vertices, the connected components of the induced
graph `Γ.induce s` form a partition of `s`.  This file gives that partition as a `Finpartition s`
of the vertices themselves, `SimpleGraph.componentsIn Γ s`, which is the form in which sums over
unions of polymers use it, and connects it with Mathlib's connected components of `Γ.induce s`.
The families of pairwise separated connected sets, which are the families of components of their
unions, are in `ForMathlib/Combinatorics/SimpleGraph/ComponentFamilies.lean`.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main definitions

* `SimpleGraph.ReachableIn Γ s a b`: `b` is reached from `a` by a walk of `Γ` inside `s`.
* `SimpleGraph.componentsIn Γ s`: the partition of a finite set `s` into its components;
  `(Γ.componentsIn s).part a` is the component of `a`.
* `SimpleGraph.adjBetween Γ A B`: a vertex of `A` is adjacent to a vertex of `B`.

## Main statements

* `SimpleGraph.reachableIn_iff_reachable_induce`, `SimpleGraph.connected_induce_iff_reachableIn`:
  reachability inside `s` is reachability in `Γ.induce s`, and `Γ.induce s` is connected iff `s`
  is nonempty and any two of its vertices are joined inside `s`.
* `SimpleGraph.mem_part_componentsIn_iff_connectedComponentMk_eq`,
  `SimpleGraph.coe_part_componentsIn`, `SimpleGraph.mem_parts_componentsIn_iff`: the components
  of `s` are the vertex sets of the connected components of `Γ.induce s`.
* `SimpleGraph.componentsIn_eq_mergeClasses`: the components are the merge classes
  (`Finset.mergeClasses`) of adjacency across, `SimpleGraph.adjBetween`; so they are connected
  (`SimpleGraph.connected_induce_of_mem_parts`), and they grow with the graph and with the set
  (`SimpleGraph.part_componentsIn_mono`, `SimpleGraph.part_componentsIn_subset_of_subset`).

## Implementation notes

`ReachableIn Γ s` is the reflexive transitive closure of the edges of `Γ` inside `s`, a relation
on all of `α` (reflexive also outside `s`), so that it is an equivalence relation and
`Finpartition.ofSetSetoid` applies.  It is reachability in the graph
`Γ ⊓ fromSets fun _ : Unit ↦ s` on `α`, the restriction of `Γ` to the edges inside `s`
(`SimpleGraph.reachableIn_iff_reachable_inf_fromSets`, in `ComponentFamilies.lean`), and for
vertices of `s` reachability in `Γ.induce s` (`reachableIn_iff_reachable_induce`).  It is kept as
its own `Relation.ReflTransGen` because the walks inside `s` are what the proofs build and take
apart (induction on the steps, `ReachableIn.mem_of_closed`); defining it through either graph
would add a translation to every one of them.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:localisation`(iii) (the connected
  components of a union of cubes), `def:polymers`, `lem:fluctuation-identity`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α : Type*} {Γ Γ' : SimpleGraph α} {s t : Set α} {a b c : α}

/-! ### Reachability inside a set -/

variable (Γ) in
/-- **Reachability inside a set**: `b` is reached from `a` by a walk of `Γ` all of whose vertices
lie in `s`, or `b = a`.  For `a, b ∈ s` it is reachability in the induced graph `Γ.induce s`
(`reachableIn_iff_reachable_induce`). -/
def ReachableIn (s : Set α) (a b : α) : Prop :=
  Relation.ReflTransGen (fun u v ↦ Γ.Adj u v ∧ u ∈ s ∧ v ∈ s) a b

namespace ReachableIn

@[refl, simp]
protected theorem refl (a : α) : Γ.ReachableIn s a a :=
  Relation.ReflTransGen.refl

protected theorem rfl : Γ.ReachableIn s a a :=
  ReachableIn.refl a

@[symm]
protected theorem symm (h : Γ.ReachableIn s a b) : Γ.ReachableIn s b a := by
  induction h with
  | refl => exact ReachableIn.refl _
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨hst.1.symm, hst.2.2, hst.2.1⟩ ih

@[trans]
protected theorem trans (h : Γ.ReachableIn s a b) (h' : Γ.ReachableIn s b c) :
    Γ.ReachableIn s a c :=
  Relation.ReflTransGen.trans h h'

/-- Reachability inside a set is monotone in the graph and in the set. -/
theorem mono (h : Γ.ReachableIn s a b) (hΓ : Γ ≤ Γ') (hst : s ⊆ t) : Γ'.ReachableIn t a b :=
  Relation.ReflTransGen.mono (fun _ _ huv ↦ ⟨hΓ huv.1, hst huv.2.1, hst huv.2.2⟩) _ _ h

/-- A walk inside `s` from a vertex of `s` ends in `s`. -/
theorem mem (h : Γ.ReachableIn s a b) (ha : a ∈ s) : b ∈ s := by
  induction h with
  | refl => exact ha
  | tail _ hst _ => exact hst.2.2

/-- **A walk inside `s` which starts in a set `t` closed in `s` is a walk inside `t`**: no edge of
`Γ` leaves `t` to a vertex of `s` outside `t`.  The set `t` need not lie in `s`. -/
theorem of_closed (h : Γ.ReachableIn s a b) (ha : a ∈ t)
    (ht : ∀ u ∈ t, ∀ v ∈ s, Γ.Adj u v → v ∈ t) : Γ.ReachableIn t a b := by
  induction h with
  | refl => exact .refl _
  | @tail u v _ huv ih =>
    have hu : u ∈ t := ih.mem ha
    exact Relation.ReflTransGen.tail ih ⟨huv.1, hu, ht u hu v huv.2.2 huv.1⟩

/-- **A walk inside `s` does not leave a closed part of `s`**: if no edge of `Γ` leaves `t` to a
vertex of `s` outside `t`, a walk inside `s` from a vertex of `t` stays in `t`. -/
theorem mem_of_closed (h : Γ.ReachableIn s a b) (ha : a ∈ t)
    (ht : ∀ u ∈ t, ∀ v ∈ s, Γ.Adj u v → v ∈ t) : b ∈ t :=
  (h.of_closed ha ht).mem ha

end ReachableIn

/-- Two adjacent vertices of `s` are joined inside `s`. -/
theorem Adj.reachableIn (h : Γ.Adj a b) (ha : a ∈ s) (hb : b ∈ s) : Γ.ReachableIn s a b :=
  Relation.ReflTransGen.single ⟨h, ha, hb⟩

/-- For vertices of `s`, reachability inside `s` is reachability in the induced graph. -/
theorem reachableIn_iff_reachable_induce (ha : a ∈ s) (hb : b ∈ s) :
    Γ.ReachableIn s a b ↔ (Γ.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      exact (ih huv.2.1).tail (show (Γ.induce s).Adj ⟨u, huv.2.1⟩ ⟨v, _⟩ from huv.1)
  · intro h
    exact Relation.ReflTransGen.lift (p := fun u v ↦ Γ.Adj u v ∧ u ∈ s ∧ v ∈ s)
      (fun v : s ↦ v.1) (fun v w hvw ↦ ⟨hvw, v.2, w.2⟩) _ _ h

/-- **The induced graph on `s` is connected** iff `s` is nonempty and any two of its vertices are
joined by a walk inside `s`. -/
theorem connected_induce_iff_reachableIn :
    (Γ.induce s).Connected ↔ s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, Γ.ReachableIn s a b := by
  rw [connected_iff, Set.nonempty_coe_sort, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun h a ha b hb ↦ ?_, fun h u v ↦ ?_⟩
  · exact (reachableIn_iff_reachable_induce ha hb).2 (h _ _)
  · exact (reachableIn_iff_reachable_induce u.2 v.2).1 (h _ u.2 _ v.2)

variable (Γ) in
/-- Reachability inside `s` as an equivalence relation on `α`. -/
def reachableInSetoid (s : Set α) : Setoid α where
  r := Γ.ReachableIn s
  iseqv := ⟨ReachableIn.refl, ReachableIn.symm, ReachableIn.trans⟩

/-! ### The components of a finite set -/

section Components

variable [DecidableEq α]

open scoped Classical in
variable (Γ) in
/-- **The connected components of a finite set** `s` of vertices: the partition of `s` into the
classes of reachability inside `s`, which are the vertex sets of the connected components of
`Γ.induce s` (`coe_part_componentsIn`).  The component of `a ∈ s` is
`(Γ.componentsIn s).part a`. -/
noncomputable def componentsIn (s : Finset α) : Finpartition s :=
  Finpartition.ofSetSetoid (Γ.reachableInSetoid s) s

variable {s : Finset α} {C : Finset α}

@[simp]
theorem mem_part_componentsIn :
    b ∈ (Γ.componentsIn s).part a ↔ a ∈ s ∧ b ∈ s ∧ Γ.ReachableIn s a b := by
  classical
  exact Finpartition.mem_part_ofSetSetoid_iff_rel (s := Γ.reachableInSetoid s) s

/-- **The component of a vertex in Mathlib's terms**: for `a, b ∈ s`, `b` lies in the component of
`a` iff `a` and `b` are in one connected component of `Γ.induce s`. -/
theorem mem_part_componentsIn_iff_connectedComponentMk_eq (ha : a ∈ s) (hb : b ∈ s) :
    b ∈ (Γ.componentsIn s).part a ↔
      (Γ.induce (s : Set α)).connectedComponentMk ⟨a, ha⟩ =
        (Γ.induce (s : Set α)).connectedComponentMk ⟨b, hb⟩ := by
  rw [ConnectedComponent.eq, mem_part_componentsIn, ← reachableIn_iff_reachable_induce ha hb]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hb, h⟩⟩

/-- **The component of a vertex is the support of its connected component** in `Γ.induce s`. -/
theorem coe_part_componentsIn (ha : a ∈ s) :
    ((Γ.componentsIn s).part a : Set α) =
      Subtype.val '' ((Γ.induce (s : Set α)).connectedComponentMk ⟨a, ha⟩).supp := by
  ext b
  simp only [mem_coe, Set.mem_image, ConnectedComponent.mem_supp_iff, Subtype.exists,
    exists_and_right, exists_eq_right]
  constructor
  · intro hb
    have hbs := (mem_part_componentsIn.1 hb).2.1
    exact ⟨hbs, ((mem_part_componentsIn_iff_connectedComponentMk_eq ha hbs).1 hb).symm⟩
  · rintro ⟨hbs, h⟩
    exact (mem_part_componentsIn_iff_connectedComponentMk_eq ha hbs).2 h.symm

/-- **The components of `s` are the vertex sets of the connected components of `Γ.induce s`.** -/
theorem mem_parts_componentsIn_iff :
    C ∈ (Γ.componentsIn s).parts ↔
      ∃ K : (Γ.induce (s : Set α)).ConnectedComponent, (C : Set α) = Subtype.val '' K.supp := by
  constructor
  · intro hC
    obtain ⟨a, ha, rfl⟩ := (Γ.componentsIn s).part_surjOn hC
    exact ⟨_, coe_part_componentsIn ha⟩
  · rintro ⟨K, hK⟩
    induction K using ConnectedComponent.ind with | h v => ?_
    obtain ⟨a, ha⟩ := v
    rw [← coe_part_componentsIn ha, coe_inj] at hK
    exact hK ▸ (Γ.componentsIn s).part_mem.2 ha

/-- A walk inside `s` from `a` stays in the component of `a`. -/
theorem ReachableIn.part_componentsIn (h : Γ.ReachableIn s a b) :
    Γ.ReachableIn ((Γ.componentsIn s).part a : Set α) a b := by
  induction h with
  | refl => exact ReachableIn.rfl
  | @tail u v hau huv ih =>
    refine ih.trans (huv.1.reachableIn ?_ ?_) <;> simp only [mem_coe, mem_part_componentsIn]
    exacts [⟨ReachableIn.mem (ReachableIn.symm hau) huv.2.1, huv.2.1, hau⟩,
      ⟨ReachableIn.mem (ReachableIn.symm hau) huv.2.1, huv.2.2, hau.tail huv⟩]

/-- A clique of `Γ` in `s` lies in one component of `s`. -/
theorem subset_part_componentsIn_of_isClique {t : Finset α} (ht : Γ.IsClique (t : Set α))
    (hts : t ⊆ s) (ha : a ∈ t) : t ⊆ (Γ.componentsIn s).part a := fun b hb ↦ by
  rw [mem_part_componentsIn]
  refine ⟨hts ha, hts hb, ?_⟩
  obtain rfl | hab := eq_or_ne a b
  · rfl
  · exact (ht ha hb hab).reachableIn (hts ha) (hts hb)

end Components

/-! ### The components as merge classes -/

section Merge

variable {s : Finset α}

variable (Γ) in
/-- **Adjacency across two sets**: a vertex of `A` is adjacent to a vertex of `B`, that is, the
graph `SimpleGraph.between A B Γ` of Mathlib has an edge.  It is monotone in both sets, and its
merge classes in a finite set are the components (`SimpleGraph.componentsIn_eq_mergeClasses`). -/
def adjBetween : Set α →o Set α →o Prop where
  toFun A :=
    { toFun B := ∃ a ∈ A, ∃ b ∈ B, Γ.Adj a b
      monotone' _ _ hB := fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hB hb, h⟩ }
  monotone' _ _ hA _ := fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, hA ha, b, hb, h⟩

@[simp]
theorem adjBetween_apply {A B : Set α} : Γ.adjBetween A B ↔ ∃ a ∈ A, ∃ b ∈ B, Γ.Adj a b :=
  Iff.rfl

/-- Adjacency across grows with the graph. -/
theorem adjBetween_mono (h : Γ ≤ Γ') : Γ.adjBetween ≤ Γ'.adjBetween :=
  fun _ _ ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b, hb, h hab⟩

/-- **The least relation closed under adjacency across is reachability inside the set.** -/
theorem mergeSetoid_adjBetween_iff : s.mergeSetoid Γ.adjBetween a b ↔ Γ.ReachableIn s a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr : s.IsMergeClosed Γ.adjBetween (Γ.reachableInSetoid s) := by
      rintro c - d - ⟨x, ⟨hx, hcx⟩, y, ⟨hy, hdy⟩, hxy⟩
      exact ReachableIn.trans hcx ((hxy.reachableIn hx hy).trans (ReachableIn.symm hdy))
    exact Setoid.le_def.1 (Finset.mergeSetoid_le hr) h
  · induction h with
    | refl => exact (s.mergeSetoid _).refl' _
    | tail _ huv ih =>
      refine (s.mergeSetoid _).trans' ih (Finset.mergeSetoid_of_apply huv.2.1 huv.2.2 ?_)
      exact ⟨_, ⟨huv.2.1, (s.mergeSetoid _).refl' _⟩, _, ⟨huv.2.2, (s.mergeSetoid _).refl' _⟩,
        huv.1⟩

/-- A finite set induces a connected graph iff it is merge connected for adjacency across. -/
theorem connected_induce_iff_isMergeConnected :
    (Γ.induce (s : Set α)).Connected ↔ s.IsMergeConnected Γ.adjBetween := by
  rw [connected_induce_iff_reachableIn, Finset.IsMergeConnected, coe_nonempty]
  exact and_congr_right fun _ ↦ forall₂_congr fun a ha ↦ forall₂_congr fun b _ ↦
    mergeSetoid_adjBetween_iff.symm

variable (Γ) in
/-- **The least relation closed under adjacency across is reachability inside the set**, as
equivalence relations. -/
theorem mergeSetoid_adjBetween (s : Finset α) :
    s.mergeSetoid Γ.adjBetween = Γ.reachableInSetoid s :=
  Setoid.ext fun _ _ ↦ mergeSetoid_adjBetween_iff

end Merge

section MergeClasses

variable [DecidableEq α] {s : Finset α} {C : Finset α}

variable (Γ) in
/-- **The components are the merge classes of adjacency across.** -/
theorem componentsIn_eq_mergeClasses (s : Finset α) :
    Γ.componentsIn s = s.mergeClasses Γ.adjBetween := by
  rw [componentsIn, Finset.mergeClasses, mergeSetoid_adjBetween]

/-- **The components are connected**: they are merge classes
(`Finset.isMergeConnected_of_mem_parts_mergeClasses`). -/
theorem connected_induce_of_mem_parts (hC : C ∈ (Γ.componentsIn s).parts) :
    (Γ.induce (C : Set α)).Connected :=
  connected_induce_iff_isMergeConnected.2 <|
    Finset.isMergeConnected_of_mem_parts_mergeClasses (componentsIn_eq_mergeClasses Γ s ▸ hC)

/-- **The components grow with the graph**: the component of `a` in `Γ` lies in its component in
a larger graph `Γ'` (`Finset.part_mergeClasses_mono`). -/
theorem part_componentsIn_mono (h : Γ ≤ Γ') (a : α) :
    (Γ.componentsIn s).part a ⊆ (Γ'.componentsIn s).part a := by
  rw [componentsIn_eq_mergeClasses, componentsIn_eq_mergeClasses]
  exact Finset.part_mergeClasses_mono (adjBetween_mono h) a

/-- **The components grow with the set**: the component of `a` in `s` lies in its component in
a larger set `t` (`Finset.part_mergeClasses_subset_of_subset`). -/
theorem part_componentsIn_subset_of_subset {t : Finset α} (hst : s ⊆ t) (a : α) :
    (Γ.componentsIn s).part a ⊆ (Γ.componentsIn t).part a := by
  rw [componentsIn_eq_mergeClasses, componentsIn_eq_mergeClasses]
  exact Finset.part_mergeClasses_subset_of_subset hst a

end MergeClasses

end SimpleGraph
