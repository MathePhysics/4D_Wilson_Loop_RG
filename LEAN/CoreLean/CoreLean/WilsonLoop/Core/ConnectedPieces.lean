module

public import CoreLean.WilsonLoop.Core.LinearSizeCard
public import CoreLean.WilsonLoop.Core.PolymerExpansion
public import CoreLean.WilsonLoop.Core.WallConnectedSets
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ConnectedSum

/-!
# Unions of connected pieces, and sums over connected sets of pieces

The expansion of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:exponentiation`) sums over the sets of *pieces* whose union is a given polymer.  A piece is a
label with a connected union of cubes, its set; two pieces satisfy `P ≁ P'` if their sets share a
cube or a wall of a cube (`CoreLean.PolymerGrid.NotSim`).  This file has the two lemmas about them:
the connectedness and the linear size of a union (`lem:piece-union`), and the criterion of Kotecký
and Preiss for the sums over connected sets of pieces (`lem:piece-sum`).

## Main definitions

* `CoreLean.WilsonLoop.Cubes.pieceGraph P`: the graph of the relation `≁` on a family `P` of sets
  of cubes.

## Main statements

* `CubeGrid.linSize_union_le`: `lem:piece-union`(i), with `Cubes.IsConn.union_of_notSim`
  (`Core/WallConnectedSets.lean`).
* `Cubes.connected_pieceGraph_induce`, `CubeGrid.linSize_biUnion_le`: `lem:piece-union`(ii).  Part
  (iii) is `CubeGrid.linSize_le_card_sub_one`.
* `Cubes.sum_connected_pieces_le`: `lem:piece-sum`, with the hypothesis `eq:piece-condition`, from
  the criterion `SimpleGraph.connectedSum_le_exp` for the sums over the connected sets of vertices
  of a finite graph.

## Implementation notes

* **Pieces.**  The labels of the pieces are the indices of a family `P : ι → Finset _`, so that two
  pieces can have the same set, and a finite set `C` of pieces is connected if
  `(pieceGraph P).induce C` is.
* **The proof of `lem:piece-sum`.**  The Core sums over the sets with at most `k` pieces and inducts
  on `k`.  Here the sets lie in a finite set `U` of vertices and the induction is on `U`
  (`SimpleGraph.connectedSum_le_exp`).

## References

* Core, `lem:piece-union`, `lem:piece-sum`, `eq:piece-condition`; `lem:contracted-geometry`(i).
-/

@[expose] public section

open Finset

/-! ### Pieces -/

namespace CoreLean.WilsonLoop

namespace Cubes

open PolymerGrid (NotSim nbhd card_nbhd exists_mem_nbhd notSim_symm)

variable {m : ℕ} {ι : Type*}

/-- **The graph of the relation `≁`** on a family of pieces with the sets `P i` (Core,
`sec:exponentiation`): two different pieces are joined if their sets share a cube or a wall of a
cube (upstream's `CoreLean.PolymerGrid.NotSim`). -/
def pieceGraph [NeZero m] (P : ι → Finset (Fin 4 → ZMod m)) : SimpleGraph ι :=
  .fromRel fun i l ↦ NotSim (P i) (P l)

@[simp]
theorem pieceGraph_adj [NeZero m] {P : ι → Finset (Fin 4 → ZMod m)} {i l : ι} :
    (pieceGraph P).Adj i l ↔ i ≠ l ∧ NotSim (P i) (P l) := by
  rw [pieceGraph, SimpleGraph.fromRel_adj, or_iff_left_of_imp notSim_symm]

/-- **The pieces of a connected union are connected** (Core, `lem:piece-union`(ii), first part): if
the union of the nonempty sets `P i`, `i ∈ s`, is connected, the graph of `≁` on `s` is. -/
theorem connected_pieceGraph_induce [NeZero m] (s : Finset ι) (P : ι → Finset (Fin 4 → ZMod m))
    (hP : ∀ i ∈ s, (P i).Nonempty) (hZ : IsConn (s.biUnion P)) :
    ((pieceGraph P).induce (s : Set ι)).Connected := by
  classical
  rw [SimpleGraph.connected_induce_iff_reachableIn]
  obtain ⟨c, hc⟩ := hZ.nonempty
  obtain ⟨i₀, hi₀, -⟩ := mem_biUnion.1 hc
  refine ⟨⟨i₀, hi₀⟩, fun i hi l hl ↦ ?_⟩
  by_contra hil
  -- the pieces joined to `i`, and the others, have separated unions
  set I := {j ∈ s | (pieceGraph P).ReachableIn (s : Set ι) i j}
  set J := {j ∈ s | ¬(pieceGraph P).ReachableIn (s : Set ι) i j}
  have hsep : (wallGraph (ZMod m)).Separated (I.biUnion P : Set (Fin 4 → ZMod m))
      (J.biUnion P) := by
    rw [← not_notSim_iff_separated]
    rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨j, hj, hx⟩ := mem_biUnion.1 hx
    obtain ⟨j', hj', hy⟩ := mem_biUnion.1 hy
    obtain ⟨hjs, hj⟩ := mem_filter.1 hj
    obtain ⟨hjs', hj'⟩ := mem_filter.1 hj'
    refine hj' (hj.trans (SimpleGraph.Adj.reachableIn
      (pieceGraph_adj.2 ⟨?_, x, hx, y, hy, hxy⟩) hjs hjs'))
    rintro rfl
    exact hj' hj
  have hIJ : ((s.biUnion P : Finset _) : Set (Fin 4 → ZMod m)) ⊆ I.biUnion P ∪ J.biUnion P := by
    rw [← coe_union, ← union_biUnion, filter_union_filter_not_eq]
  obtain ⟨x, hx⟩ := hP i hi
  obtain ⟨y, hy⟩ := hP l hl
  have hxI : x ∈ I.biUnion P := mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, .refl i⟩, hx⟩
  have hyJ : y ∈ J.biUnion P := mem_biUnion.2 ⟨l, mem_filter.2 ⟨hl, hil⟩, hy⟩
  rcases hsep.subset_or_subset hZ hIJ with h | h
  · exact (hsep y (h (mem_biUnion.2 ⟨l, hl, hy⟩)) y hyJ).1 rfl
  · exact (hsep x hxI x (h (mem_biUnion.2 ⟨i, hi, hx⟩))).1 rfl

open Classical in
/-- **Sums over connected sets of pieces** (Core, `lem:piece-sum`): for a finite set of pieces with
the sets `P i` and weights `w i ≥ 0` which satisfy `eq:piece-condition`,
`Σ_{i : Q ∈ P i} w(i) e^{#(P i)} ≤ 1/9` for every cube `Q`, the sum over the connected sets `𝒞 ∋ i`
of pieces of `Π_{l ∈ 𝒞, l ≠ i} w(l)` is at most `e^{#(P i)}`.  The Core asks that the sets be
nonempty and connected, which the sum does not need. -/
theorem sum_connected_pieces_le [NeZero m] [Fintype ι] [DecidableEq ι]
    (P : ι → Finset (Fin 4 → ZMod m)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hcond : ∀ Q, ∑ i with Q ∈ P i, w i * Real.exp #(P i) ≤ 1 / 9) (i : ι) :
    ∑ 𝒞 ∈ univ.filter fun 𝒞 : Finset ι ↦
        i ∈ 𝒞 ∧ ((pieceGraph P).induce (𝒞 : Set ι)).Connected,
      ∏ l ∈ 𝒞.erase i, w l ≤ Real.exp #(P i) := by
  have hf : ∀ l, 0 ≤ w l * Real.exp #(P l) := fun l ↦ mul_nonneg (hw l) (Real.exp_pos _).le
  -- a piece `≁ P i` contains one of the at most `9 #(P i)` cubes of `P i` and next to it
  have hKP : ∀ p, ∑ q with (pieceGraph P).Adj q p, w q * Real.exp #(P q) ≤ (#(P p) : ℝ) := by
    intro p
    calc ∑ q with (pieceGraph P).Adj q p, w q * Real.exp #(P q)
        ≤ ∑ Q ∈ nbhd (P p), ∑ q with Q ∈ P q, w q * Real.exp #(P q) := by
          refine sum_le_sum_sum_of_forall_exists_mem (fun q hq ↦ ?_) fun _ _ q _ ↦ hf q
          obtain ⟨Q, hQ, hQp⟩ := exists_mem_nbhd (pieceGraph_adj.1 (mem_filter.1 hq).2).2
          exact ⟨Q, hQp, mem_filter.2 ⟨mem_univ q, hQ⟩⟩
      _ ≤ ∑ _Q ∈ nbhd (P p), (1 / 9 : ℝ) := sum_le_sum fun Q _ ↦ hcond Q
      _ ≤ #(P p) := by
          rw [sum_const, nsmul_eq_mul]
          have : (#(nbhd (P p)) : ℝ) ≤ 9 * #(P p) := by exact_mod_cast card_nbhd (P p)
          linarith
  refine Eq.trans_le ?_ ((pieceGraph P).connectedSum_le_exp hw hKP (notMem_erase i univ))
  rw [SimpleGraph.connectedSum_erase_eq (mem_univ i), powerset_univ]

open Classical in
/-- **`lem:piece-sum` with the weight of the distinguished piece**: under `eq:piece-condition` the
sum over the connected sets `𝒞 ∋ i` of pieces of `Π_{l ∈ 𝒞} w(l)` is at most `w(i) e^{#(P i)}`. -/
theorem sum_prod_connected_pieces_le [NeZero m] [Fintype ι] [DecidableEq ι]
    (P : ι → Finset (Fin 4 → ZMod m)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hcond : ∀ Q, ∑ i with Q ∈ P i, w i * Real.exp #(P i) ≤ 1 / 9) (i : ι) :
    ∑ 𝒞 ∈ univ.filter fun 𝒞 : Finset ι ↦
        i ∈ 𝒞 ∧ ((pieceGraph P).induce (𝒞 : Set ι)).Connected,
      ∏ l ∈ 𝒞, w l ≤ w i * Real.exp #(P i) := by
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (sum_connected_pieces_le P hw hcond i) (hw i))
  rw [mul_sum]
  exact sum_congr rfl fun 𝒞 h𝒞 ↦ (mul_prod_erase 𝒞 w (mem_filter.1 h𝒞).2.1).symm

end Cubes

namespace CubeGrid

open Cubes
open PolymerGrid (NotSim)

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {ι : Type*}

/-- **The linear size of a union of pieces** (Core, `lem:piece-union`(ii), second part): if the
union of connected sets `P i`, `i ∈ s`, is connected, `d(⋃_i P_i) ≤ Σ_i d(P_i) + 3(#s - 1)`. -/
theorem linSize_biUnion_le (s : Finset ι) (P : ι → Finset g.Idx) (hP : ∀ i ∈ s, IsConn (P i))
    (hZ : IsConn (s.biUnion P)) :
    g.linSize (s.biUnion P) ≤ ∑ i ∈ s, g.linSize (P i) + 3 * ((#s : ℝ) - 1) := by
  have h := linSizeRel_le_sum_linSizeRel_of_subset s hZ P hP (fun i hi ↦ subset_biUnion_of_mem P hi)
    (fun _ ↦ ∅) fun _ _ ↦ empty_subset _
  have h0 : s.biUnion (fun _ ↦ (∅ : Finset g.Idx)) = ∅ := by ext; simp
  simpa [h0] using h

/-- **The linear size of the union of two pieces** (Core, `lem:piece-union`(i)): for connected
unions `A ≁ B`, `d(A ∪ B) ≤ d(A) + d(B) + 3`. -/
theorem linSize_union_le {A B : Finset g.Idx} (hA : IsConn A) (hB : IsConn B) (h : NotSim A B) :
    g.linSize (A ∪ B) ≤ g.linSize A + g.linSize B + 3 := by
  have hAB : (univ : Finset (Fin 2)).biUnion ![A, B] = A ∪ B := by
    ext c
    simp [Fin.exists_fin_two]
  have := linSize_biUnion_le (g := g) univ ![A, B] (by simp [Fin.forall_fin_two, hA, hB])
    (hAB ▸ hA.union_of_notSim hB h)
  rw [hAB, Fin.sum_univ_two] at this
  refine this.trans_eq ?_
  norm_num

end CubeGrid

end CoreLean.WilsonLoop
