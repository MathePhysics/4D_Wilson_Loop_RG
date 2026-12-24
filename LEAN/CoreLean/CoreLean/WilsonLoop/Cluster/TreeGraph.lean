module

public import CoreLean.ClusterGrid

@[expose] public section

/-!
# The truncated function and the incompatibility graph of a sequence of polymers

Upstream's abstract cluster expansion (`CoreLean.TreeGraph`, `ClusterRecursion.lean`,
`ClusterTreeGraph.lean`) works with sequences `Z = (Z_1, …, Z_m)` of polymers, their truncated
function `ρ^T(Z) = CoreLean.TreeGraph.ursS inc Z` (Core `eq:ursell`) and their incompatibility
graph `CoreLean.TreeGraph.incG inc Z`. This file adds the API which says that both depend only on
the relation between the entries of `Z`, and that `ρ^T` vanishes off the connected
incompatibility graphs, for an arbitrary type of polymers.

## Main statements

* `CoreLean.TreeGraph.ursS_comp`, `CoreLean.TreeGraph.incG_comp`: for a composite sequence `f ∘ Z`,
  the pulled-back relation.
* `CoreLean.TreeGraph.ursS_congr`, `CoreLean.TreeGraph.incG_congr`: two relations which agree on
  the entries of `Z` give the same `ρ^T(Z)` and the same graph.
* `CoreLean.TreeGraph.ursS_of_subsingleton`: `ρ^T` of a sequence with at most one entry is `1`.
* `CoreLean.TreeGraph.conn_incG_of_ursS_ne_zero`: `ρ^T(Z) ≠ 0` only if the incompatibility graph
  of `Z` is connected.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `eq:ursell`, `thm:polymer-logarithm`.
-/

open Finset

namespace CoreLean.TreeGraph

variable {P Q ι : Type*}

/-- `ρ^T` of a composite sequence `f ∘ Z` is `ρ^T` of `Z` for the pulled-back relation. -/
theorem ursS_comp [Fintype ι] [DecidableEq ι] (inc : Q → Q → Prop) (f : P → Q) (Z : ι → P) :
    ursS inc (f ∘ Z) = ursS (fun a b => inc (f a) (f b)) Z :=
  rfl

/-- The incompatibility graph of a composite sequence `f ∘ Z` is that of `Z` for the pulled-back
relation. -/
theorem incG_comp (inc : Q → Q → Prop) (f : P → Q) {m : ℕ} (Z : Fin m → P) :
    incG inc (f ∘ Z) = incG (fun a b => inc (f a) (f b)) Z :=
  rfl

/-- `ρ^T` of a sequence depends only on the relation between its entries. -/
theorem ursS_congr [Fintype ι] [DecidableEq ι] {inc inc' : Q → Q → Prop} (Z : ι → Q)
    (h : ∀ i j, inc (Z i) (Z j) ↔ inc' (Z i) (Z j)) : ursS inc Z = ursS inc' Z := by
  unfold ursS
  refine sum_congr rfl fun g _ => prod_congr rfl fun e _ => ?_
  simp only [fp]
  congr 1
  exact propext (exists_congr fun i => exists_congr fun j => and_congr_right fun _ => h i j)

/-- The incompatibility graph of a sequence depends only on the relation between its entries. -/
theorem incG_congr {inc inc' : Q → Q → Prop} {m : ℕ} (Z : Fin m → Q)
    (h : ∀ i j, inc (Z i) (Z j) ↔ inc' (Z i) (Z j)) : incG inc Z = incG inc' Z := by
  classical
  exact filter_congr fun _ _ =>
    exists_congr fun i => exists_congr fun j => and_congr_right fun _ => h i j

/-- `ρ^T` of a sequence with at most one entry is `1`: the only graph is the empty one. -/
theorem ursS_of_subsingleton [Fintype ι] [DecidableEq ι] [Subsingleton ι] (inc : Q → Q → Prop)
    (Z : ι → Q) : ursS inc Z = 1 := by
  have hp : pairsIn (univ : Finset ι) = ∅ := by
    ext e
    induction e using Sym2.ind with
    | h a b => simp [pairsIn, Subsingleton.elim a b]
  have hc : Conn (univ : Finset ι) id ∅ := fun x _ y _ =>
    Subsingleton.elim x y ▸ Relation.ReflTransGen.refl
  simp [ursS, hp, filter_singleton, hc]

/-- **`ρ^T` vanishes off the connected incompatibility graphs**: upstream's
`CoreLean.PolymerGrid.conn_of_ursS_ne` for an arbitrary type of polymers. -/
theorem conn_incG_of_ursS_ne_zero {inc : Q → Q → Prop} {m : ℕ} (hm : 1 ≤ m) (Z : Fin m → Q)
    (h : ursS inc Z ≠ 0) : Conn (univ : Finset (Fin m)) id (incG inc Z) :=
  PolymerGrid.conn_of_ursS_ne (inc := fun i j => inc (Z i) (Z j)) hm id h

end CoreLean.TreeGraph
