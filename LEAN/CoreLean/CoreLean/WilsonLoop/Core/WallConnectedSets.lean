module

public import CoreLean.ClusterGrid
public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs

/-!
# Sets of cubes connected through their walls

A set `X` of cubes of the torus `(ℤ / m ℤ)⁴` (a set of sites when `m` is the side of the fine
lattice) is *connected* (`Cubes.IsConn`, Balaban Core `def:localisation`(i)) if it is nonempty and
any two of its cubes are joined by a chain of cubes of `X` in which consecutive cubes share a wall
(`Cubes.Linked`).  This file gives the ways of building connected sets used by the Core: unions of
connected sets which meet, chained or through a hub; sets in which every cube but one has a
neighbour of a smaller potential; the balls and the neighbourhoods of connected sets of sites; and
the cubes of a grid which meet a connected set of sites.

## Main statements

* `CoreLean.WilsonLoop.Cubes.isConn_iff_linked`: connectedness through chains of cubes.
* `CoreLean.WilsonLoop.Cubes.IsConn.union`, `CoreLean.WilsonLoop.Cubes.IsConn.union_biUnion`,
  `CoreLean.WilsonLoop.Cubes.isConn_biUnion_of_isChain`: unions of connected sets which meet;
  `CoreLean.WilsonLoop.Cubes.IsConn.union_of_notSim`: of two which share a cube or a wall.
* `CoreLean.WilsonLoop.Cubes.isConn_of_descent`: connectedness by descent of a potential;
  `CoreLean.WilsonLoop.Cubes.isConn_box`: a nonempty box of cubes is connected.
* `CoreLean.WilsonLoop.isConn_valMinAbs_box`, `CoreLean.WilsonLoop.isConn_siteBox`,
  `CoreLean.WilsonLoop.Cubes.IsConn.siteNbhd`: boxes and balls of sites, and the neighbourhoods
  of connected sets of sites, are connected.
* `CoreLean.WilsonLoop.CubeGrid.isConn_meeting`: the cubes of a grid which meet a connected set of
  sites form a connected union.

## Implementation notes

`CoreLean.WilsonLoop.IsDinfPreconnected` (`Core/SiteGraph.lean`) is the weaker notion for sets of
sites with the `ℓ^∞`-neighbours as the adjacency; it does not give the connectedness of the cubes
of a coarser grid, which needs the nearest-neighbour adjacency of this file.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:localisation`(i).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace Cubes

variable {m : ℕ} [NeZero m] {X Y : Finset (Fin 4 → ZMod m)} {a b : Fin 4 → ZMod m}

/-- **A set of cubes is connected iff it is nonempty and any two of its cubes are linked** by a
chain of its cubes sharing walls. -/
theorem isConn_iff_linked : IsConn X ↔ X.Nonempty ∧ ∀ a ∈ X, ∀ b ∈ X, Linked X a b :=
  isConn_iff_conn.trans Contracted.Grid.conn_iff

/-- **Two cubes of a connected union are joined by a chain of its cubes sharing walls.** -/
theorem IsConn.linked (h : IsConn X) (ha : a ∈ X) (hb : b ∈ X) : Linked X a b :=
  (isConn_iff_linked.1 h).2 a ha b hb

/-- **A set of cubes in which every cube is linked to one of them is connected.** -/
theorem isConn_of_linked (ha : a ∈ X) (h : ∀ b ∈ X, Linked X a b) : IsConn X :=
  isConn_iff_linked.2 ⟨⟨a, ha⟩, fun b hb c hc ↦ (h b hb).symm.trans (h c hc)⟩

omit [NeZero m] in
/-- **The union of two connected sets of cubes which meet is connected**
(`SimpleGraph.induce_union_connected`). -/
theorem IsConn.union (hX : IsConn X) (hY : IsConn Y) (hXY : (X ∩ Y).Nonempty) :
    IsConn (X ∪ Y) := by
  unfold IsConn at *
  rw [coe_union]
  exact SimpleGraph.induce_union_connected hX.preconnected hY.preconnected
    (by rw [← coe_inter]; exact coe_nonempty.2 hXY)

omit [NeZero m] in
/-- **The union of two connected unions `X ≁ Y` is connected** (Core, `lem:piece-union`(i)): they
share a cube or a wall of a cube (upstream's `CoreLean.PolymerGrid.NotSim`). -/
theorem IsConn.union_of_notSim (hX : IsConn X) (hY : IsConn Y) (h : PolymerGrid.NotSim X Y) :
    IsConn (X ∪ Y) := by
  obtain ⟨a, ha, b, hb, rfl | hab⟩ := h
  · exact hX.union hY ⟨a, mem_inter.2 ⟨ha, hb⟩⟩
  · unfold IsConn at *
    rw [coe_union]
    exact SimpleGraph.connected_induce_union hX.preconnected hY.preconnected ha hb hab

omit [NeZero m] in
/-- **A connected hub with connected sets meeting it has a connected union.** -/
theorem IsConn.union_biUnion {ι : Type*} {s : Finset ι} {A : ι → Finset (Fin 4 → ZMod m)}
    (hX : IsConn X) (hA : ∀ i ∈ s, IsConn (A i)) (hXA : ∀ i ∈ s, (X ∩ A i).Nonempty) :
    IsConn (X ∪ s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert i s _ ih =>
    rw [biUnion_insert, ← union_assoc, union_right_comm]
    refine (ih (fun j hj ↦ hA j (mem_insert_of_mem hj))
      fun j hj ↦ hXA j (mem_insert_of_mem hj)).union (hA i (mem_insert_self i s)) ?_
    exact (hXA i (mem_insert_self i s)).mono (inter_subset_inter subset_union_left subset_rfl)

omit [NeZero m] in
/-- **A chain of connected sets of cubes, consecutive ones meeting, has a connected union.** -/
theorem isConn_biUnion_of_isChain {ι : Type*} [DecidableEq ι] {A : ι → Finset (Fin 4 → ZMod m)} :
    ∀ {l : List ι}, l ≠ [] → (∀ i ∈ l, IsConn (A i)) →
      l.IsChain (fun i j ↦ (A i ∩ A j).Nonempty) → IsConn (l.toFinset.biUnion A)
  | [], h, _, _ => absurd rfl h
  | [i], _, hA, _ => by simpa using hA i (List.mem_singleton_self i)
  | i :: j :: l, _, hA, hl => by
    rw [List.isChain_cons_cons] at hl
    rw [List.toFinset_cons, biUnion_insert]
    refine (hA i List.mem_cons_self).union (isConn_biUnion_of_isChain (List.cons_ne_nil j l)
      (fun k hk ↦ hA k (List.mem_cons_of_mem _ hk)) hl.2) ?_
    obtain ⟨x, hx⟩ := hl.1
    rw [mem_inter] at hx
    exact ⟨x, mem_inter.2 ⟨hx.1, mem_biUnion.2 ⟨j, by simp, hx.2⟩⟩⟩

/-- **Connected by descent**: if every cube of `X` other than `a` shares a wall with a cube of `X`
of a smaller potential `Φ`, then `X` is connected. -/
theorem isConn_of_descent (ha : a ∈ X) (Φ : (Fin 4 → ZMod m) → ℕ)
    (h : ∀ x ∈ X, x ≠ a → ∃ y ∈ X, Φ y < Φ x ∧ (wallGraph (ZMod m)).Adj x y) : IsConn X := by
  refine isConn_of_linked ha fun b hb ↦ ?_
  induction hΦ : Φ b using Nat.strong_induction_on generalizing b with
  | _ k ih =>
    by_cases hba : b = a
    · subst hba
      exact Relation.ReflTransGen.refl
    obtain ⟨y, hy, hyb, hadj⟩ := h b hb hba
    exact (ih _ (hΦ ▸ hyb) y hy rfl).tail ⟨hadj.symm, hy, hb⟩

/-- A box of one cube per side is the cube. -/
theorem box_one (c : Fin 4 → ZMod m) : (box c fun _ ↦ 1) = {c} := by
  ext d
  simp only [mem_singleton, mem_box, mem_arc, Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero,
    funext_iff]

/-- **A nonempty box of cubes is connected**: a cube of the box `c + t`, `0 ≤ t_μ < l_μ`, other than
its corner `c` shares a wall with the cube one step closer to the corner. -/
theorem isConn_box {c : Fin 4 → ZMod m} {l : Fin 4 → ℕ} (h : (box c l).Nonempty) :
    IsConn (box c l) := by
  obtain ⟨d₀, hd₀⟩ := h
  refine isConn_of_descent (a := c) (mem_box.2 fun μ ↦ mem_arc.2 ?_)
    (fun d ↦ ∑ μ, (d μ - c μ).val) fun d hd hdc ↦ ?_
  · simpa using (Nat.zero_le _).trans_lt (mem_arc.1 (mem_box.1 hd₀ μ))
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hdc
  have hμ' : d μ - c μ ≠ 0 := sub_ne_zero.2 hμ
  have hlt := ZMod.val_sub_one_lt hμ'
  have key : ∀ ν, ((d - Pi.single μ 1 : Fin 4 → ZMod m) ν - c ν).val ≤ (d ν - c ν).val := fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · rw [Pi.sub_apply, Pi.single_eq_same, sub_right_comm]
      exact hlt.le
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hν, sub_zero]
  have hlt' : ((d - Pi.single μ 1 : Fin 4 → ZMod m) μ - c μ).val < (d μ - c μ).val := by
    rwa [Pi.sub_apply, Pi.single_eq_same, sub_right_comm]
  refine ⟨d - Pi.single μ 1, mem_box.2 fun ν ↦ mem_arc.2
    ((key ν).trans_lt (mem_arc.1 (mem_box.1 hd ν))),
    sum_lt_sum (fun ν _ ↦ key ν) ⟨μ, mem_univ _, hlt'⟩, ⟨fun h ↦ ?_, (μ, false), rfl⟩⟩
  rw [← h] at hlt'
  exact lt_irrefl _ hlt'

end Cubes

variable {n : ℕ} [NeZero n]

/-- **Boxes of sites about a site are connected** through nearest-neighbour steps: the sites `x`
with `A ν ≤ (x ν - a ν).valMinAbs ≤ B ν` for every coordinate `ν`, for `A ν ≤ 0 ≤ B ν`.  A site of
the box other than `a` has a nearest neighbour in the box which is closer to `a` in one coordinate
(`ZMod.valMinAbs_sub_one_of_pos`, `ZMod.valMinAbs_add_one_of_neg`). -/
theorem isConn_valMinAbs_box (a : Site n) {A B : Fin 4 → ℤ} (hA : ∀ ν, A ν ≤ 0)
    (hB : ∀ ν, 0 ≤ B ν) :
    Cubes.IsConn (univ.filter fun x : Site n ↦
      ∀ ν, A ν ≤ (x ν - a ν).valMinAbs ∧ (x ν - a ν).valMinAbs ≤ B ν) := by
  refine Cubes.isConn_of_descent (a := a) (mem_filter.2 ⟨mem_univ _, fun ν ↦ by simp [hA ν, hB ν]⟩)
    (fun x ↦ ∑ μ, cd (x μ - a μ))
    fun x hx hxa ↦ ?_
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hxa
  rw [mem_filter] at hx
  have ht : (x μ - a μ).valMinAbs ≠ 0 := by
    rwa [Ne, ZMod.valMinAbs_eq_zero, sub_eq_zero]
  -- the step `x ↦ x + s e_μ` with `s = ±1` towards `a μ`
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, ((0 < (x μ - a μ).valMinAbs ∧ s = -1) ∨
      ((x μ - a μ).valMinAbs < 0 ∧ s = 1)) ∧ (s = -1 ∨ s = 1) := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨1, Or.inr ⟨h, rfl⟩, Or.inr rfl⟩
    · exact ⟨-1, Or.inl ⟨h, rfl⟩, Or.inl rfl⟩
  have hv : (x μ - a μ + s).valMinAbs = (x μ - a μ).valMinAbs + s := by
    rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · simpa [← sub_eq_add_neg, ← sub_eq_add_neg (b := (1 : ℤ))] using
        ZMod.valMinAbs_sub_one_of_pos h
    · simpa using ZMod.valMinAbs_add_one_of_neg h
  set y : Site n := x + Pi.single μ (s : ZMod n)
  have hy : ∀ ν, (y ν - a ν).valMinAbs =
      (x ν - a ν).valMinAbs + if ν = μ then s else 0 := fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simpa [y, add_sub_right_comm] using hv
    · simp [y, hν]
  have hyμ : (y μ - a μ).valMinAbs = (x μ - a μ).valMinAbs + s := by simpa using hy μ
  have hyν : ∀ ν ≠ μ, (y ν - a ν).valMinAbs = (x ν - a ν).valMinAbs := fun ν hν ↦ by
    simpa [hν] using hy ν
  have hlt : ∑ ν, cd (y ν - a ν) < ∑ ν, cd (x ν - a ν) := by
    refine sum_lt_sum (fun ν _ ↦ ?_) ⟨μ, mem_univ _, ?_⟩ <;> unfold cd
    · rcases eq_or_ne ν μ with rfl | hν
      · rw [hyμ]
        omega
      · rw [hyν ν hν]
    · rw [hyμ]
      omega
  refine ⟨y, mem_filter.2 ⟨mem_univ _, fun ν ↦ ?_⟩, hlt,
    fun h ↦ hlt.ne (by rw [← h]), (μ, s == 1), ?_⟩
  · rcases eq_or_ne ν μ with rfl | hν
    · have := hx.2 ν
      have := hA ν
      have := hB ν
      rw [hyμ]
      omega
    · rw [hyν ν hν]
      exact hx.2 ν
  · rcases hs' with rfl | rfl
    · simp [y, wallNbr, sub_eq_add_neg, Pi.single_neg]
    · simp [y, wallNbr]

/-- **Balls of sites are connected** through nearest-neighbour steps (`isConn_valMinAbs_box`). -/
theorem isConn_siteBox (c : Site n) (ρ : ℕ) : Cubes.IsConn (siteBox c ρ) := by
  convert isConn_valMinAbs_box c (A := fun _ ↦ -ρ) (B := fun _ ↦ ρ) (fun _ ↦ by omega)
    (fun _ ↦ by omega) using 1
  ext x
  simp only [mem_siteBox, dinf_le_iff, mem_filter, mem_univ, true_and, cd]
  exact forall_congr' fun ν ↦ by omega

/-- **The neighbourhood of a connected set of sites is connected**: it is the union of the set and
of the balls about its sites, connected sets which meet it at their centres. -/
theorem Cubes.IsConn.siteNbhd {S : Finset (Site n)} (hS : Cubes.IsConn S) (ρ : ℕ) :
    Cubes.IsConn (siteNbhd S ρ) := by
  have h : WilsonLoop.siteNbhd S ρ = S ∪ S.biUnion fun y ↦ siteBox y ρ :=
    (union_eq_right.2 fun y hy ↦ mem_biUnion.2 ⟨y, hy, self_mem_siteBox y ρ⟩).symm
  rw [h]
  exact hS.union_biUnion (fun y _ ↦ isConn_siteBox y ρ)
    fun y hy ↦ ⟨y, mem_inter.2 ⟨hy, self_mem_siteBox y ρ⟩⟩

namespace CubeGrid

variable (g : CubeGrid n)

/-- **The cubes containing two nearest-neighbour sites are equal or share a wall**
(`CubeGrid.wallGraph_adj_cubeOf_add_unit`). -/
theorem cubeOf_eq_or_adj {u v : Site n} (h : (wallGraph (ZMod n)).Adj u v) :
    g.cubeOf u = g.cubeOf v ∨ (wallGraph (ZMod g.num)).Adj (g.cubeOf u) (g.cubeOf v) := by
  have key : ∀ (x : Site n) (μ : Fin 4), g.cubeOf x = g.cubeOf (x + unit n μ) ∨
      (wallGraph (ZMod g.num)).Adj (g.cubeOf x) (g.cubeOf (x + unit n μ)) := fun x μ ↦
    (em _).imp_right g.wallGraph_adj_cubeOf_add_unit
  obtain ⟨-, ⟨μ, b⟩, rfl⟩ := h
  cases b
  · have e : u - Pi.single μ 1 + unit n μ = u := by simp [unit]
    simp only [wallNbr, Bool.false_eq_true, ite_false]
    rcases key (u - Pi.single μ 1) μ with h' | h' <;> rw [e] at h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm
  · simpa [wallNbr, unit] using key u μ

/-- **The cubes of a grid meeting a connected set of sites form a connected union**: a chain of
nearest-neighbour sites of `S` gives a chain of cubes meeting `S`, consecutive ones equal or
sharing a wall (`CubeGrid.cubeOf_eq_or_adj`). -/
theorem isConn_meeting {S : Finset (Site n)} (hS : Cubes.IsConn S) :
    Cubes.IsConn (g.meeting S) := by
  have hlink : ∀ {x y : Site n}, Cubes.Linked S x y →
      Cubes.Linked (g.meeting S) (g.cubeOf x) (g.cubeOf y) := fun {x y} h ↦ by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases g.cubeOf_eq_or_adj huv.1 with he | ha
      · rwa [← he]
      · exact ih.tail ⟨ha, mem_meeting_iff_exists_cubeOf_eq.2 ⟨u, huv.2.1, rfl⟩,
          mem_meeting_iff_exists_cubeOf_eq.2 ⟨v, huv.2.2, rfl⟩⟩
  obtain ⟨x, hx⟩ := hS.nonempty
  refine Cubes.isConn_of_linked (mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩) fun b hb ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hb
  exact hlink (hS.linked hx hy)

end CubeGrid

end CoreLean.WilsonLoop
