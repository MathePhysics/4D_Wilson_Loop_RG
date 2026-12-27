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

## Main statements

* `SimpleGraph.sum_le_card_mul_of_rooted`: the sum over the neighbours of a vertex `p` is at most
  `#K(p)` times the bound of the rooted sums.
* `SimpleGraph.sum_prod_le_of_rooted`, `SimpleGraph.tsum_prod_le_of_rooted`: the sum over the
  connected sets which meet a point `x`, other than a dependent vertex alone, of the products of the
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

variable {K}

@[simp]
theorem pointGraph_adj {v v' : ι} : (pointGraph K).Adj v v' ↔ v ≠ v' ∧ ∃ x ∈ K v, x ∈ K v' := by
  simp [pointGraph]

variable {w m b : ι → ℝ} {d : ι → Prop} {ν E E_f E_d : ℝ}

/-- **The sum over the neighbours of a vertex `p` is at most `#K(p)` times the rooted sums**: a
neighbour of `p` is at one of the points of `K p`. -/
theorem sum_le_card_mul_of_rooted (hm : ∀ i, 0 ≤ m i)
    (hroot : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q) → ∑ q ∈ s, m q ≤ E)
    {p : ι} {s : Finset ι} (hs : ∀ q ∈ s, (pointGraph K).Adj q p) :
    ∑ q ∈ s, m q ≤ #(K p) * E := by
  classical
  calc ∑ q ∈ s, m q ≤ ∑ q ∈ s, ∑ x ∈ K p, if x ∈ K q then m q else 0 :=
        sum_le_sum fun q hq ↦ by
          obtain ⟨-, x, hxq, hxp⟩ := pointGraph_adj.1 (hs q hq)
          refine le_trans (le_of_eq (by simp [hxq])) (single_le_sum
            (f := fun x ↦ if x ∈ K q then m q else 0) (fun y _ ↦ ?_) hxp)
          split_ifs
          exacts [hm q, le_rfl]
    _ = ∑ x ∈ K p, ∑ q ∈ s with x ∈ K q, m q := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ _x ∈ K p, E := sum_le_sum fun x _ ↦ hroot x _ fun q hq ↦ (mem_filter.1 hq).2
    _ = #(K p) * E := by rw [sum_const, nsmul_eq_mul]

/-- **The rooted sums give the condition of the tree bound** ([WL] the proof of `thm:size-bound`):
if `b = ν #K` and the rooted sums of `w e^{2b}` are at most `E ≤ ν / 2`, then
`Σ_{q ∼ p} w(q) e^{2b(q)} ≤ b(p) / 2`. -/
theorem tree_condition_of_rooted (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, b i = ν * #(K i))
    (hE : E ≤ ν / 2)
    (hroot : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E)
    (p : ι) (s : Finset ι) (hs : ∀ q ∈ s, (pointGraph K).Adj q p) :
    ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ b p / 2 := by
  refine (sum_le_card_mul_of_rooted (fun i ↦ mul_nonneg (hw i) (Real.exp_pos _).le) hroot hs).trans
    ?_
  rw [hb p]
  have : (0 : ℝ) ≤ #(K p) := Nat.cast_nonneg _
  nlinarith

/-- The rooted sums of the vertices of the two kinds add up. -/
theorem rooted_add
    (hf : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q ∧ ¬d q) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E_f)
    (hd : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q ∧ d q) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E_d)
    (x : κ) (s : Finset ι) (hs : ∀ q ∈ s, x ∈ K q) :
    ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E_f + E_d := by
  classical
  rw [← sum_filter_not_add_sum_filter s d]
  exact add_le_add (hf x _ fun q hq ↦ ⟨hs q (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩)
    (hd x _ fun q hq ↦ ⟨hs q (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩)

open Classical in
/-- A sum over a finite family of connected sets which contain `p` is a sum over a finite family
of `connectedFinsetsContaining p`. -/
private theorem sum_eq_sum_subtype {Γ : SimpleGraph ι} {p : ι} (𝒯 : Finset (Finset ι))
    (h𝒯 : ∀ C ∈ 𝒯, C ∈ Γ.connectedFinsetsContaining p) (f : Finset ι → ℝ) :
    ∑ C ∈ 𝒯, f C = ∑ C ∈ 𝒯.subtype (· ∈ Γ.connectedFinsetsContaining p), f C.1 :=
  (sum_subtype_of_mem f h𝒯).symm

/-- **The sum over the connected sets which meet a point** ([WL] the proof of `thm:size-bound`),
over a finite family: let `b = ν #K` with `ν > 0`, let the rooted sums of `w e^{2b}` at every point
be at most `E_f` over the free vertices and `E_d` over the dependent ones (`d`), with
`E_f + E_d ≤ ν / 2`.  Then the sum, over a finite family of finite connected sets which meet the
point `x` and none of which is a dependent vertex alone, of the products of the weights is at most
`E_f + (2 (E_f + E_d) / ν) E_d`. -/
theorem sum_prod_le_of_rooted (hw : ∀ i, 0 ≤ w i) (hν : 0 < ν) (hb : ∀ i, b i = ν * #(K i))
    (hE : E_f + E_d ≤ ν / 2)
    (hf : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q ∧ ¬d q) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E_f)
    (hd : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q ∧ d q) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E_d)
    (x : κ) (𝒮 : Finset (Finset ι))
    (h𝒮 : ∀ C ∈ 𝒮, ((pointGraph K).induce (C : Set ι)).Connected ∧ (∃ v ∈ C, x ∈ K v) ∧
      ∀ v, d v → C ≠ {v}) :
    ∑ C ∈ 𝒮, ∏ i ∈ C, w i ≤ E_f + 2 * (E_f + E_d) / ν * E_d := by
  classical
  set Γ := pointGraph K
  set ε := 2 * (E_f + E_d) / ν with hε
  have hEf : 0 ≤ E_f := by simpa using hf x ∅ (by simp)
  have hEd : 0 ≤ E_d := by simpa using hd x ∅ (by simp)
  have hε0 : 0 ≤ ε := by positivity
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨C₀, hC₀⟩
  · rw [sum_empty]
    positivity
  obtain ⟨v₀, -, -⟩ := (h𝒮 C₀ hC₀).2.1
  have : Nonempty ι := ⟨v₀⟩
  have hKP := tree_condition_of_rooted hw hb hE (rooted_add hf hd)
  have hKPm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ ε * b p / 2 := fun p s hs ↦ by
    refine (sum_le_card_mul_of_rooted (fun i ↦ mul_nonneg (hw i) (Real.exp_pos _).le)
      (rooted_add hf hd) hs).trans (le_of_eq ?_)
    rw [hb p, hε]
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
  have hroots : ∀ p ∈ 𝒮.image r, x ∈ K p := fun p hp ↦ by
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hp
    exact hrx C hC
  have hfib : ∀ p, ∑ C ∈ 𝒮 with r C = p, ∏ i ∈ C, w i =
      w p * ∑ C ∈ 𝒮 with r C = p, ∏ i ∈ C.erase p, w i := fun p ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun C hC ↦ ?_
    obtain ⟨hC𝒮, rfl⟩ := mem_filter.1 hC
    exact (mul_prod_erase C w (hrC C hC𝒮)).symm
  have hfib_conn : ∀ p, ∀ C ∈ 𝒮.filter (r · = p), C ∈ Γ.connectedFinsetsContaining p :=
    fun p C hC ↦ (mem_filter.1 hC).2 ▸ hconn C (mem_filter.1 hC).1
  refine add_le_add ?_ ?_
  · -- free roots: the tree bound
    calc ∑ p ∈ 𝒮.image r with ¬d p, ∑ C ∈ 𝒮 with r C = p, ∏ i ∈ C, w i
        ≤ ∑ p ∈ 𝒮.image r with ¬d p, w p * Real.exp (2 * b p) := by
          refine sum_le_sum fun p _ ↦ ?_
          rw [hfib p, sum_eq_sum_subtype _ (hfib_conn p)]
          refine (mul_le_mul_of_nonneg_left
            (sum_prod_erase_le_exp_of_tree_condition hw hKP p _) (hw p)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw p))
          have : 0 ≤ b p := by rw [hb p]; positivity
          linarith
      _ ≤ E_f := hf x _ fun p hp ↦ ⟨hroots p (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  · -- dependent roots: the tree bound with the further vertex as the mark
    calc ∑ p ∈ 𝒮.image r with d p, ∑ C ∈ 𝒮 with r C = p, ∏ i ∈ C, w i
        ≤ ∑ p ∈ 𝒮.image r with d p, ε * (w p * Real.exp (2 * b p)) := by
          refine sum_le_sum fun p hp ↦ ?_
          have hdp := (mem_filter.1 hp).2
          rw [hfib p]
          have hmark : ∑ C ∈ 𝒮 with r C = p, ∏ i ∈ C.erase p, w i ≤
              ∑ C ∈ 𝒮 with r C = p, ∑ v ∈ C.erase p, w v * ∏ i ∈ (C.erase p).erase v, w i := by
            refine sum_le_sum fun C hC ↦ ?_
            obtain ⟨hC𝒮, rfl⟩ := mem_filter.1 hC
            obtain ⟨v, hv⟩ : (C.erase (r C)).Nonempty := by
              by_contra h
              rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at h
              rcases h with h | h
              · exact notMem_empty _ (h ▸ hrC C hC𝒮)
              · exact (h𝒮 C hC𝒮).2.2 _ hdp h
            rw [← mul_prod_erase _ w hv]
            exact single_le_sum (f := fun v ↦ w v * ∏ i ∈ (C.erase (r C)).erase v, w i)
              (fun u _ ↦ mul_nonneg (hw u) (prod_nonneg fun i _ ↦ hw i)) hv
          refine (mul_le_mul_of_nonneg_left hmark (hw p)).trans ?_
          rw [sum_eq_sum_subtype _ (hfib_conn p)]
          refine (mul_le_mul_of_nonneg_left
            (sum_marked_le_mul_exp_of_tree_condition hw hw hε0 hKP hKPm p _) (hw p)).trans ?_
          have hbp : 0 ≤ b p := by rw [hb p]; positivity
          have := Real.mul_exp_half_le_exp_two_mul hbp
          calc w p * (ε * b p * Real.exp (b p / 2)) = ε * w p * (b p * Real.exp (b p / 2)) := by
                ring
            _ ≤ ε * w p * Real.exp (2 * b p) :=
                mul_le_mul_of_nonneg_left this (mul_nonneg hε0 (hw p))
            _ = ε * (w p * Real.exp (2 * b p)) := by ring
      _ = ε * ∑ p ∈ 𝒮.image r with d p, w p * Real.exp (2 * b p) := (mul_sum _ _ _).symm
      _ ≤ ε * E_d := mul_le_mul_of_nonneg_left
          (hd x _ fun p hp ↦ ⟨hroots p (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩) hε0
      _ = 2 * (E_f + E_d) / ν * E_d := rfl

/-- **The sum over the connected sets which meet a point** ([WL] the proof of `thm:size-bound`):
under the hypotheses of `sum_prod_le_of_rooted`, the products of the weights are summable over the
finite connected sets which meet the point `x` and are not a dependent vertex alone, and their sum
is at most `E_f + (2 (E_f + E_d) / ν) E_d`. -/
theorem tsum_prod_le_of_rooted (hw : ∀ i, 0 ≤ w i) (hν : 0 < ν) (hb : ∀ i, b i = ν * #(K i))
    (hE : E_f + E_d ≤ ν / 2)
    (hf : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q ∧ ¬d q) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E_f)
    (hd : ∀ (x : κ) (s : Finset ι), (∀ q ∈ s, x ∈ K q ∧ d q) →
      ∑ q ∈ s, w q * Real.exp (2 * b q) ≤ E_d) (x : κ) :
    Summable (fun C : {C : Finset ι // ((pointGraph K).induce (C : Set ι)).Connected ∧
      (∃ v ∈ C, x ∈ K v) ∧ ∀ v, d v → C ≠ {v}} ↦ ∏ i ∈ C.1, w i) ∧
    ∑' C : {C : Finset ι // ((pointGraph K).induce (C : Set ι)).Connected ∧
      (∃ v ∈ C, x ∈ K v) ∧ ∀ v, d v → C ≠ {v}}, ∏ i ∈ C.1, w i ≤
        E_f + 2 * (E_f + E_d) / ν * E_d := by
  have hsum : ∀ 𝒮 : Finset {C : Finset ι // ((pointGraph K).induce (C : Set ι)).Connected ∧
      (∃ v ∈ C, x ∈ K v) ∧ ∀ v, d v → C ≠ {v}}, ∑ C ∈ 𝒮, ∏ i ∈ C.1, w i ≤
        E_f + 2 * (E_f + E_d) / ν * E_d := fun 𝒮 ↦ by
    have := sum_prod_le_of_rooted hw hν hb hE hf hd x (𝒮.map (Function.Embedding.subtype _))
      fun C hC ↦ by
        obtain ⟨C, -, rfl⟩ := mem_map.1 hC
        exact C.2
    rwa [sum_map] at this
  have hnn : ∀ C : {C : Finset ι // ((pointGraph K).induce (C : Set ι)).Connected ∧
      (∃ v ∈ C, x ∈ K v) ∧ ∀ v, d v → C ≠ {v}}, 0 ≤ ∏ i ∈ C.1, w i :=
    fun _ ↦ prod_nonneg fun i _ ↦ hw i
  exact ⟨summable_of_sum_le hnn hsum, Real.tsum_le_of_sum_le hnn hsum⟩

end SimpleGraph
