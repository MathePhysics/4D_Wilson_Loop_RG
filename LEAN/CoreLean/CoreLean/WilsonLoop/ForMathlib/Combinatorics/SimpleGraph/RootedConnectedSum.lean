module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ConnectedSum

/-!
# Sums over the connected sets of vertices which meet a point

Let the vertices `v` of a graph carry finite sets `K v` of points (in [WL] `sec:count`, the cube
sets of the vertices which describe the groups of a step), let two vertices be adjacent when their
sets have a point in common (`SimpleGraph.fromSets`), and let `b v = ν #K(v)`.  If at every point
`x` the vertices whose sets contain `x` (the vertices *at* `x`) have rooted sums
`Σ_{v at x} w(v) e^{2 b(v)} ≤ E` with `E ≤ ν / 2`, then the condition of the tree bound
([WL] `eq:tree-condition`) holds, and the sum over the finite connected sets which meet `x` of the
products of the weights is bounded by the rooted sums at `x` alone.

The vertices are of two kinds.  A *dependent* vertex never forms a connected set alone (in [WL] a
member vertex or an occurrence vertex: a group which consists of a single member is excluded, and
an old occurrence is tied to a member); the others are *free*.  Choosing as the root of a connected
set `C` a free vertex at `x` if there is one, and otherwise a dependent one, the tree bound
(`lem:tree-bound`(i)) bounds the sets with a free root, and the tree bound with a marked vertex
(`lem:tree-bound`(ii), the mark being the further vertex which a set with a dependent root has)
those with a dependent root.  This is the counting argument of the proof of [WL]
`thm:size-bound`.

## Main definitions

* `SimpleGraph.pointGraph K`: the graph in which two distinct vertices are adjacent when their
  sets `K v` have a point in common.
* `SimpleGraph.RootedSumLE K p f E`: the rooted sums of `f` over the vertices with the property
  `p` are at most `E` at every point.
* `SimpleGraph.connectedFinsetsMeeting K d x`: the finite connected sets which meet the point `x`,
  other than a dependent vertex alone.

## Main statements

* `SimpleGraph.sum_le_card_mul_of_rootedSumLE`: the sum over the neighbours of a vertex `v` is at
  most `#K(v)` times the bound of the rooted sums.
* `SimpleGraph.sum_prod_le_of_rootedSumLE`, `SimpleGraph.tsum_prod_le_of_rootedSumLE`: the sum
  over the connected sets which meet a point `x`, other than a dependent vertex alone, of the products of the
  weights is at most `E_f + (2 (E_f + E_d) / ν) E_d`, with `E_f` and `E_d` the rooted sums at the
  points of the free and of the dependent vertices.

## Implementation notes

[WL] distinguishes three kinds of roots (polymer vertices with members, member and occurrence
vertices, polymer vertices without members) and bounds the sets whose root is a polymer vertex
without members by `E_α + (2 (E_β + E_o) / ν) E_α`, separating the sets which consist of such
vertices only.  The tree bound bounds all of them by `E_α` at once, so that the two kinds of
polymer vertices are free vertices here, with `E_f = E_α + E_β`, `E_d = E_o`, and the bound
`E_α + E_β + (2 E / ν) E_o` implies [WL]'s `eq:size-bound-new` (without its factor `e^{2ν} / ν`,
which comes from `lem:group-weight`).

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:count`,
  `eq:vertex-weights`, `lem:tree-bound`, `thm:size-bound` and its proof.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {ι κ : Type*} (K : ι → Finset κ)

/-- **The graph of the vertices whose sets meet**: two distinct vertices are adjacent when their
sets `K v` have a point in common ([WL] `eq:vertex-weights`, the relation `v ∼ v'` of the cube
sets). -/
def pointGraph : SimpleGraph ι :=
  fromSets fun x : κ ↦ {v | x ∈ K v}

/-- **The rooted sums are at most `E`** ([WL] `prop:rooted-sums`): at every point `x`, the sum of
`f` over a finite set of vertices with the property `p` whose sets contain `x` (the vertices *at*
`x`) is at most `E`. -/
def RootedSumLE (p : ι → Prop) (f : ι → ℝ) (E : ℝ) : Prop :=
  ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q ∧ p q) → ∑ q ∈ s, f q ≤ E

/-- **The finite connected sets which meet a point** `x`, other than a dependent vertex alone (the
vertex sets of the groups of [WL] `thm:size-bound` which meet a cube). -/
def connectedFinsetsMeeting (d : ι → Prop) (x : κ) : Set (Finset ι) :=
  {C | ((pointGraph K).induce (C : Set ι)).Connected ∧ (∃ v ∈ C, x ∈ K v) ∧ ∀ v, d v → C ≠ {v}}

variable {K}

@[simp]
theorem pointGraph_adj {v v' : ι} : (pointGraph K).Adj v v' ↔ v ≠ v' ∧ ∃ x ∈ K v, x ∈ K v' := by
  simp [pointGraph]

@[simp]
theorem mem_connectedFinsetsMeeting {d : ι → Prop} {x : κ} {C : Finset ι} :
    C ∈ connectedFinsetsMeeting K d x ↔
      ((pointGraph K).induce (C : Set ι)).Connected ∧ (∃ v ∈ C, x ∈ K v) ∧ ∀ v, d v → C ≠ {v} :=
  Iff.rfl

variable {w m : ι → ℝ} {p d : ι → Prop} {f : ι → ℝ} {ν E E_f E_d : ℝ}

namespace RootedSumLE

/-- The bound of rooted sums at a point is nonnegative: it bounds the empty sum. -/
theorem nonneg (h : RootedSumLE K p f E) (x : κ) : 0 ≤ E := by
  simpa using h x ∅ (by simp)

/-- **The rooted sums of the vertices of two kinds add up**: the rooted sums over all the vertices
are at most `E_f + E_d` if those over the vertices without and with the property `d` are at most
`E_f` and `E_d`. -/
theorem add (hf : RootedSumLE K (¬d ·) f E_f) (hd : RootedSumLE K d f E_d) :
    RootedSumLE K (fun _ ↦ True) f (E_f + E_d) := fun x s hs ↦ by
  classical
  rw [← sum_filter_not_add_sum_filter s d]
  exact add_le_add (hf x _ fun q hq ↦ ⟨(hs q (mem_filter.1 hq).1).1, (mem_filter.1 hq).2⟩)
    (hd x _ fun q hq ↦ ⟨(hs q (mem_filter.1 hq).1).1, (mem_filter.1 hq).2⟩)

end RootedSumLE

/-- **The sum over the neighbours of a vertex `v` is at most `#K(v)` times the rooted sums**: a
neighbour of `v` is at one of the points of `K v`. -/
theorem sum_le_card_mul_of_rootedSumLE (hm : ∀ i, 0 ≤ m i)
    (hroot : RootedSumLE K (fun _ ↦ True) m E) {v : ι} {s : Finset ι}
    (hs : ∀ q ∈ s, (pointGraph K).Adj q v) : ∑ q ∈ s, m q ≤ #(K v) * E := by
  classical
  calc ∑ q ∈ s, m q ≤ ∑ q ∈ s, ∑ x ∈ K v, if x ∈ K q then m q else 0 :=
        sum_le_sum fun q hq ↦ by
          obtain ⟨-, x, hxq, hxv⟩ := pointGraph_adj.1 (hs q hq)
          refine le_trans (le_of_eq (by simp [hxq])) (single_le_sum
            (f := fun x ↦ if x ∈ K q then m q else 0) (fun y _ ↦ ?_) hxv)
          split_ifs
          exacts [hm q, le_rfl]
    _ = ∑ x ∈ K v, ∑ q ∈ s with x ∈ K q, m q := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ _x ∈ K v, E :=
        sum_le_sum fun x _ ↦ hroot x _ fun q hq ↦ ⟨(mem_filter.1 hq).2, trivial⟩
    _ = #(K v) * E := by rw [sum_const, nsmul_eq_mul]

/-- **The rooted sums give the condition of the tree bound** ([WL] the proof of `thm:size-bound`):
with `b = ν #K`, if the rooted sums of `w e^{2b}` are at most `E ≤ ν / 2`, then
`Σ_{q ∼ v} w(q) e^{2b(q)} ≤ b(v) / 2`. -/
theorem tree_condition_of_rootedSumLE (hw : ∀ i, 0 ≤ w i) (hE : E ≤ ν / 2)
    (hroot : RootedSumLE K (fun _ ↦ True) (fun q ↦ w q * Real.exp (2 * (ν * #(K q)))) E)
    (v : ι) (s : Finset ι) (hs : ∀ q ∈ s, (pointGraph K).Adj q v) :
    ∑ q ∈ s, w q * Real.exp (2 * (ν * #(K q))) ≤ ν * #(K v) / 2 := by
  refine (sum_le_card_mul_of_rootedSumLE (fun i ↦ mul_nonneg (hw i) (Real.exp_pos _).le) hroot
    hs).trans ?_
  have : (0 : ℝ) ≤ #(K v) := Nat.cast_nonneg _
  nlinarith

/-- **The sum over the connected sets which meet a point** ([WL] the proof of `thm:size-bound`),
over a finite family: with `b = ν #K`, `ν > 0`, let the rooted sums of `w e^{2b}` be at most `E_f`
over the free vertices and `E_d` over the dependent ones (`d`), with `E_f + E_d ≤ ν / 2`.  Then the
sum, over a finite family of finite connected sets which meet the point `x` and none of which is a
dependent vertex alone, of the products of the weights is at most `E_f + (2 (E_f + E_d) / ν) E_d`.
-/
theorem sum_prod_le_of_rootedSumLE (hw : ∀ i, 0 ≤ w i) (hν : 0 < ν) (hE : E_f + E_d ≤ ν / 2)
    (hf : RootedSumLE K (¬d ·) (fun q ↦ w q * Real.exp (2 * (ν * #(K q)))) E_f)
    (hd : RootedSumLE K d (fun q ↦ w q * Real.exp (2 * (ν * #(K q)))) E_d)
    (x : κ) (𝒮 : Finset (Finset ι)) (h𝒮 : ∀ C ∈ 𝒮, C ∈ connectedFinsetsMeeting K d x) :
    ∑ C ∈ 𝒮, ∏ i ∈ C, w i ≤ E_f + 2 * (E_f + E_d) / ν * E_d := by
  classical
  set Γ := pointGraph K
  set b : ι → ℝ := fun q ↦ ν * #(K q) with hb
  set ε := 2 * (E_f + E_d) / ν with hε
  have hEf : 0 ≤ E_f := hf.nonneg x
  have hEd : 0 ≤ E_d := hd.nonneg x
  have hε0 : 0 ≤ ε := by positivity
  have hb0 (q : ι) : 0 ≤ b q := by positivity
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨C₀, hC₀⟩
  · rw [sum_empty]
    positivity
  obtain ⟨v₀, -, -⟩ := (h𝒮 C₀ hC₀).2.1
  have : Nonempty ι := ⟨v₀⟩
  have hKP := tree_condition_of_rootedSumLE hw hE (hf.add hd)
  have hKPm : ∀ v (s : Finset ι), (∀ q ∈ s, Γ.Adj q v) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ ε * b v / 2 := fun v s hs ↦ by
    refine (sum_le_card_mul_of_rootedSumLE (fun i ↦ mul_nonneg (hw i) (Real.exp_pos _).le)
      (hf.add hd) hs).trans (le_of_eq ?_)
    rw [hb, hε]
    field_simp
  -- the root of a set: a free vertex at `x` if there is one, otherwise a vertex at `x`
  have hroot : ∀ C ∈ 𝒮, ∃ r ∈ C, x ∈ K r ∧ ((∃ v ∈ C, x ∈ K v ∧ ¬d v) → ¬d r) := fun C hC ↦ by
    by_cases hfree : ∃ v ∈ C, x ∈ K v ∧ ¬d v
    · obtain ⟨v, hv, hxv, hdv⟩ := hfree
      exact ⟨v, hv, hxv, fun _ ↦ hdv⟩
    · obtain ⟨v, hv, hxv⟩ := (h𝒮 C hC).2.1
      exact ⟨v, hv, hxv, fun h ↦ absurd h hfree⟩
  choose! r hrC hrx hrd using hroot
  have hconn : ∀ C ∈ 𝒮, C ∈ Γ.connectedFinsetsContaining (r C) := fun C hC ↦
    ⟨hrC C hC, (h𝒮 C hC).1⟩
  -- the sum by the roots
  rw [← sum_fiberwise_of_maps_to (g := r) (t := 𝒮.image r) fun C hC ↦ mem_image_of_mem r hC]
  rw [← sum_filter_not_add_sum_filter (𝒮.image r) d]
  have hroots : ∀ v ∈ 𝒮.image r, x ∈ K v := fun v hv ↦ by
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hv
    exact hrx C hC
  have hfib : ∀ v, ∑ C ∈ 𝒮 with r C = v, ∏ i ∈ C, w i =
      w v * ∑ C ∈ 𝒮 with r C = v, ∏ i ∈ C.erase v, w i := fun v ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun C hC ↦ ?_
    obtain ⟨hC𝒮, rfl⟩ := mem_filter.1 hC
    exact (mul_prod_erase C w (hrC C hC𝒮)).symm
  have hfib_conn : ∀ v, ∀ C ∈ 𝒮.filter (r · = v), C ∈ Γ.connectedFinsetsContaining v :=
    fun v C hC ↦ (mem_filter.1 hC).2 ▸ hconn C (mem_filter.1 hC).1
  refine add_le_add ?_ ?_
  · -- free roots: the tree bound
    calc ∑ v ∈ 𝒮.image r with ¬d v, ∑ C ∈ 𝒮 with r C = v, ∏ i ∈ C, w i
        ≤ ∑ v ∈ 𝒮.image r with ¬d v, w v * Real.exp (2 * b v) := by
          refine sum_le_sum fun v _ ↦ ?_
          rw [hfib v, ← sum_subtype_of_mem _ (hfib_conn v)]
          refine (mul_le_mul_of_nonneg_left
            (sum_prod_erase_le_exp_of_tree_condition hw hKP v _) (hw v)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw v))
          linarith [hb0 v]
      _ ≤ E_f := hf x _ fun v hv ↦ ⟨hroots v (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩
  · -- dependent roots: the tree bound with the further vertex as the mark
    calc ∑ v ∈ 𝒮.image r with d v, ∑ C ∈ 𝒮 with r C = v, ∏ i ∈ C, w i
        ≤ ∑ v ∈ 𝒮.image r with d v, ε * (w v * Real.exp (2 * b v)) := by
          refine sum_le_sum fun v hv ↦ ?_
          have hdv := (mem_filter.1 hv).2
          rw [hfib v]
          have hmark : ∑ C ∈ 𝒮 with r C = v, ∏ i ∈ C.erase v, w i ≤
              ∑ C ∈ 𝒮 with r C = v, ∑ u ∈ C.erase v, w u * ∏ i ∈ (C.erase v).erase u, w i := by
            refine sum_le_sum fun C hC ↦ ?_
            obtain ⟨hC𝒮, rfl⟩ := mem_filter.1 hC
            obtain ⟨u, hu⟩ : (C.erase (r C)).Nonempty := by
              by_contra h
              rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at h
              rcases h with h | h
              · exact notMem_empty _ (h ▸ hrC C hC𝒮)
              · exact (h𝒮 C hC𝒮).2.2 _ hdv h
            rw [← mul_prod_erase _ w hu]
            exact single_le_sum (f := fun u ↦ w u * ∏ i ∈ (C.erase (r C)).erase u, w i)
              (fun u _ ↦ mul_nonneg (hw u) (prod_nonneg fun i _ ↦ hw i)) hu
          refine (mul_le_mul_of_nonneg_left hmark (hw v)).trans ?_
          rw [← sum_subtype_of_mem _ (hfib_conn v)]
          refine (mul_le_mul_of_nonneg_left
            (sum_marked_le_mul_exp_of_tree_condition hw hw hε0 hKP hKPm v _) (hw v)).trans ?_
          have := Real.mul_exp_half_le_exp_two_mul (hb0 v)
          calc w v * (ε * b v * Real.exp (b v / 2)) = ε * w v * (b v * Real.exp (b v / 2)) := by
                ring
            _ ≤ ε * w v * Real.exp (2 * b v) :=
                mul_le_mul_of_nonneg_left this (mul_nonneg hε0 (hw v))
            _ = ε * (w v * Real.exp (2 * b v)) := by ring
      _ = ε * ∑ v ∈ 𝒮.image r with d v, w v * Real.exp (2 * b v) := (mul_sum _ _ _).symm
      _ ≤ ε * E_d := mul_le_mul_of_nonneg_left
          (hd x _ fun v hv ↦ ⟨hroots v (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩) hε0
      _ = 2 * (E_f + E_d) / ν * E_d := rfl

/-- **The sum over the connected sets which meet a point** ([WL] the proof of `thm:size-bound`):
under the hypotheses of `sum_prod_le_of_rootedSumLE`, the products of the weights are summable over
the finite connected sets which meet the point `x` and are not a dependent vertex alone, and their
sum is at most `E_f + (2 (E_f + E_d) / ν) E_d`. -/
theorem tsum_prod_le_of_rootedSumLE (hw : ∀ i, 0 ≤ w i) (hν : 0 < ν) (hE : E_f + E_d ≤ ν / 2)
    (hf : RootedSumLE K (¬d ·) (fun q ↦ w q * Real.exp (2 * (ν * #(K q)))) E_f)
    (hd : RootedSumLE K d (fun q ↦ w q * Real.exp (2 * (ν * #(K q)))) E_d) (x : κ) :
    Summable (fun C : connectedFinsetsMeeting K d x ↦ ∏ i ∈ C.1, w i) ∧
      ∑' C : connectedFinsetsMeeting K d x, ∏ i ∈ C.1, w i ≤ E_f + 2 * (E_f + E_d) / ν * E_d := by
  have hsum (𝒮 : Finset (connectedFinsetsMeeting K d x)) :
      ∑ C ∈ 𝒮, ∏ i ∈ C.1, w i ≤ E_f + 2 * (E_f + E_d) / ν * E_d := by
    have := sum_prod_le_of_rootedSumLE hw hν hE hf hd x (𝒮.map (Function.Embedding.subtype _))
      fun C hC ↦ by
        obtain ⟨C, -, rfl⟩ := mem_map.1 hC
        exact C.2
    rwa [sum_map] at this
  have hnn (C : connectedFinsetsMeeting K d x) : 0 ≤ ∏ i ∈ C.1, w i := prod_nonneg fun i _ ↦ hw i
  exact ⟨summable_of_sum_le hnn hsum, Real.tsum_le_of_sum_le hnn hsum⟩

end SimpleGraph
