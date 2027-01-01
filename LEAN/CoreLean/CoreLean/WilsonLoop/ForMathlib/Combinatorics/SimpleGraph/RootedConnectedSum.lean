module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ConnectedSum
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.Group.Indicator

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
* `SimpleGraph.rootedWeight K ν w` includes the exponential charge at a root.
* `SimpleGraph.RootedSumLE K p f E`: the rooted sums of `f` over the vertices with the property
  `p` are at most `E` at every point.
* `SimpleGraph.connectedFinsetsMeeting K d x`: the finite connected sets which meet the point `x`,
  other than a dependent vertex alone.

## Main statements

* `SimpleGraph.RootedSumLE.summable_and_tsum_le` and `SimpleGraph.RootedSumLE.of_summable_tsum_le`
  pass between finite rooted bounds and series bounds for nonnegative weights;
  `SimpleGraph.RootedSumLE.of_tsum_indicator_ofReal_le` reads a rooted bound from series in `ℝ≥0∞`.
* `SimpleGraph.RootedSumLE.add_of_and`: the rooted bounds over the two parts of a class of vertices
  add up.
* `SimpleGraph.RootedSumLE.of_inl_inr`: the rooted bounds over the two summands of a sum type add
  up, as for the vertices of several kinds.
* `SimpleGraph.RootedSumLE.comap`: rooted bounds pull back along a map injective on the vertices
  concerned.
* `SimpleGraph.comap_sumMap_pointGraph_inf_completeBipartiteGraph`: the bipartite graph of the
  meeting sets pulls back along injective maps of the two sides.
* `SimpleGraph.sum_le_card_mul_of_rootedSumLE`: the sum over the neighbours of a vertex `v` is at
  most `#K(v)` times the bound of the rooted sums.
* `SimpleGraph.sum_prod_le_of_rootedSumLE`, `SimpleGraph.tsum_prod_le_of_rootedSumLE`: the sum
  over the connected sets which meet a point `x`, other than a dependent vertex alone, of the
  products of the weights is at most `E_f + (2 (E_f + E_d) / ν) E_d`, with `E_f` and `E_d` the
  rooted sums at the points of the free and of the dependent vertices.
* `SimpleGraph.tsum_indicator_le_of_rootedSumLE` sums fibre bounds for objects mapping
  to connected vertex sets meeting a point.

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

variable {ι κ I : Type*} (K : ι → Finset κ)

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

/-- The weight charged at a root in [WL] `prop:rooted-sums`, with `b(v) = ν #K(v)`. -/
noncomputable abbrev rootedWeight (ν : ℝ) (w : ι → ℝ) (v : ι) : ℝ :=
  w v * Real.exp (2 * (ν * #(K v)))

@[simp] theorem rootedWeight_apply (ν : ℝ) (w : ι → ℝ) (v : ι) :
    rootedWeight K ν w v = w v * Real.exp (2 * (ν * #(K v))) := rfl

theorem rootedWeight_nonneg {K : ι → Finset κ} {ν : ℝ} {w : ι → ℝ} {v : ι} (hw : 0 ≤ w v) :
    0 ≤ rootedWeight K ν w v :=
  mul_nonneg hw (Real.exp_pos _).le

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

/-- **The bipartite graph of the meeting sets pulls back along injective maps of the two sides**:
the pull-back along `Sum.map f g` of the graph in which a left and a right vertex are adjacent when
their sets meet is the same graph for the composed sets. -/
theorem comap_sumMap_pointGraph_inf_completeBipartiteGraph {α β α' β' : Type*}
    (K : α ⊕ β → Finset κ) {f : α' → α} {g : β' → β} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    (pointGraph K ⊓ completeBipartiteGraph α β).comap (Sum.map f g) =
      pointGraph (K ∘ Sum.map f g) ⊓ completeBipartiteGraph α' β' := by
  ext (u | u) (v | v) <;> simp [hf.eq_iff, hg.eq_iff]

variable {w m : ι → ℝ} {p d : ι → Prop} {f : ι → ℝ} {ν E E_f E_d : ℝ}

namespace RootedSumLE

/-- The bound of rooted sums at a point is nonnegative: it bounds the empty sum. -/
theorem nonneg (h : RootedSumLE K p f E) (x : κ) : 0 ≤ E := by
  simpa using h x ∅ (by simp)

/-- The series form of a finite rooted bound, as in [WL] `eq:root-reduction`.
Nonnegativity is needed only on the family being summed. -/
theorem summable_and_tsum_le {V X : Type*} {K : V → Finset X}
    {p : V → Prop} {f : V → ℝ} {B : ℝ} (h : RootedSumLE K p f B)
    (hf : ∀ v, p v → 0 ≤ f v) (x : X) :
    (Summable fun v : {v // x ∈ K v ∧ p v} ↦ f v) ∧
      ∑' v : {v // x ∈ K v ∧ p v}, f v ≤ B := by
  have hle (s : Finset {v // x ∈ K v ∧ p v}) : ∑ v ∈ s, f v ≤ B := by
    have hb := h x (s.map (Function.Embedding.subtype _)) fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := mem_map.mp hv
      exact u.property
    rwa [sum_map] at hb
  have hn : 0 ≤ fun v : {v // x ∈ K v ∧ p v} ↦ f v := fun v ↦ hf v v.property.2
  exact ⟨summable_of_sum_le hn hle, Real.tsum_le_of_sum_le hn hle⟩

/-- A uniform bound on the convergent series at each point bounds every finite
rooted sum of nonnegative weights ([WL] `eq:root-reduction`). -/
theorem of_summable_tsum_le (hf : ∀ v, p v → 0 ≤ f v)
    (h : ∀ x, (Summable fun v : {v // x ∈ K v ∧ p v} ↦ f v) ∧
      ∑' v : {v // x ∈ K v ∧ p v}, f v ≤ E) :
    RootedSumLE K p f E := by
  intro x s hs
  exact ((h x).1.sum_le_tsum_subtype (s := {v | x ∈ K v ∧ p v})
    s hs fun v hv ↦ hf v hv.2).trans (h x).2

/-- **The rooted sums over the two parts of a class add up**: if `d` splits the vertices with the
property `p`, bounds over those without and with `d` bound the sums over the class by their sum.
In [WL] `eq:rooted-totals`, `p` is occurrence in a group and `d` is contact with a member. -/
theorem add_of_and (hf : RootedSumLE K (fun v ↦ p v ∧ ¬d v) f E_f)
    (hd : RootedSumLE K (fun v ↦ p v ∧ d v) f E_d) : RootedSumLE K p f (E_f + E_d) := by
  classical
  intro x s hs
  rw [← sum_filter_not_add_sum_filter s d]
  refine add_le_add (hf x _ fun v hv ↦ ?_) (hd x _ fun v hv ↦ ?_)
  all_goals
    obtain ⟨hvs, hvd⟩ := mem_filter.1 hv
    exact ⟨(hs v hvs).1, (hs v hvs).2, hvd⟩

/-- **The rooted sums of the vertices of two kinds add up**: the rooted sums over all the vertices
are at most `E_f + E_d` if those over the vertices without and with the property `d` are at most
`E_f` and `E_d`. -/
theorem add (hf : RootedSumLE K (¬d ·) f E_f) (hd : RootedSumLE K d f E_d) :
    RootedSumLE K (fun _ ↦ True) f (E_f + E_d) :=
  add_of_and (by simpa only [true_and] using hf) (by simpa only [true_and] using hd)

/-- Restrict a rooted estimate to a smaller class of vertices and decrease the
weight on that class ([WL] `prop:rooted-sums`). -/
theorem mono (h : RootedSumLE K p f E) (hp : ∀ v, d v → p v)
    (hm : ∀ v, d v → m v ≤ f v) : RootedSumLE K d m E := by
  intro x s hs
  exact (sum_le_sum fun v hv ↦ hm v (hs v hv).2).trans
    (h x s fun v hv ↦ ⟨(hs v hv).1, hp v (hs v hv).2⟩)

/-- **The vertices of weight zero do not contribute to the rooted sums**: it is enough to bound
the sums over the vertices with a nonzero weight ([WL] `prop:rooted-sums`). -/
theorem of_ne_zero (h : RootedSumLE K (fun v ↦ p v ∧ f v ≠ 0) f E) : RootedSumLE K p f E := by
  classical
  intro x s hs
  rw [← sum_filter_ne_zero]
  refine h x _ fun v hv ↦ ?_
  obtain ⟨hvs, hv0⟩ := mem_filter.1 hv
  exact ⟨(hs v hvs).1, (hs v hvs).2, hv0⟩

/-- Extend the weights on a set of vertices by zero, preserving the rooted bound
([WL] `prop:rooted-sums`). -/
theorem indicator {U : Set ι}
    (h : RootedSumLE K (fun v ↦ v ∈ U ∧ p v) f E) : RootedSumLE K p (U.indicator f) E := by
  classical
  intro x s hs
  simp_rw [Set.indicator, ← sum_filter]
  refine h x _ fun v hv ↦ ?_
  obtain ⟨hvs, hvU⟩ := mem_filter.1 hv
  exact ⟨(hs v hvs).1, hvU, (hs v hvs).2⟩

/-- Extend the first factor of a product by zero in a rooted estimate
([WL] `prop:rooted-sums`). -/
theorem indicator_mul {U : Set ι} {g : ι → ℝ}
    (h : RootedSumLE K (fun v ↦ v ∈ U ∧ d v) (fun v ↦ w v * g v) E) :
    RootedSumLE K d (fun v ↦ U.indicator w v * g v) E :=
  fun x s hs ↦ by simpa only [Set.indicator_mul_left] using h.indicator x s hs

/-- With no vertex of the class, the rooted sums vanish. -/
theorem of_forall_not (hp : ∀ v, ¬p v) : RootedSumLE K p f 0 := fun x s hs ↦ by
  rw [Finset.sum_eq_zero fun v hv ↦ ((hp v) (hs v hv).2).elim]

/-- **The rooted sums over a sum type add up**: bounds of the rooted sums over the left and the
right summands bound those over all the vertices by their sum ([WL] `thm:size-bound`, the vertices
of several kinds). -/
theorem of_inl_inr {ι' : Type*} {K : ι ⊕ ι' → Finset κ} {p : ι ⊕ ι' → Prop} {f : ι ⊕ ι' → ℝ}
    {E₁ E₂ : ℝ}
    (h₁ : RootedSumLE (fun i ↦ K (.inl i)) (fun i ↦ p (.inl i)) (fun i ↦ f (.inl i)) E₁)
    (h₂ : RootedSumLE (fun i ↦ K (.inr i)) (fun i ↦ p (.inr i)) (fun i ↦ f (.inr i)) E₂) :
    RootedSumLE K p f (E₁ + E₂) := fun x s hs ↦ by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  exact add_le_add (h₁ x _ fun i hi ↦ hs _ (Finset.mem_toLeft.1 hi))
    (h₂ x _ fun i hi ↦ hs _ (Finset.mem_toRight.1 hi))

/-- **Rooted bounds pull back along a map injective on the vertices concerned**: if the rooted sums
of `f` over the vertices with `p` are at most `E`, and `φ` is injective on the vertices with `p'`,
sends them to vertices with `p`, does not shrink their sets and preserves the weights, the rooted
sums of `f'` over the vertices with `p'` are at most `E`. -/
theorem comap {ι' : Type*} {K' : ι' → Finset κ} {p' : ι' → Prop} {f' : ι' → ℝ}
    (h : RootedSumLE K p f E) (φ : ι' → ι) (hφ : Set.InjOn φ {z | p' z})
    (hK : ∀ z, p' z → K' z ⊆ K (φ z)) (hp : ∀ z, p' z → p (φ z))
    (hf : ∀ z, p' z → f' z = f (φ z)) : RootedSumLE K' p' f' E := fun x s hs ↦ by
  classical
  have hinj : Set.InjOn φ s := hφ.mono fun z hz ↦ (hs z hz).2
  rw [sum_congr rfl fun z hz ↦ hf z (hs z hz).2, ← sum_image hinj]
  refine h x _ fun q hq ↦ ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
  exact ⟨hK z (hs z hz).2 (hs z hz).1, hp z (hs z hz).2⟩

/-- **A rooted bound from the series in `ℝ≥0∞`** ([WL] `prop:rooted-sums`): if at every point the
series of the weights `ofReal (f v)` over the vertices at the point is at most `ofReal E`, with
`E ≥ 0`, then the rooted sums of the nonnegative weights `f` are at most `E`. -/
theorem of_tsum_indicator_ofReal_le (hf : ∀ v, p v → 0 ≤ f v) (hE : 0 ≤ E)
    (h : ∀ x, ∑' v, {v | x ∈ K v ∧ p v}.indicator (fun v ↦ ENNReal.ofReal (f v)) v ≤
      ENNReal.ofReal E) :
    RootedSumLE K p f E := fun x s hs ↦ by
  refine (ENNReal.ofReal_le_ofReal_iff hE).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun v hv ↦ hf v (hs v hv).2]
  calc ∑ v ∈ s, ENNReal.ofReal (f v)
      = ∑ v ∈ s, {v | x ∈ K v ∧ p v}.indicator (fun v ↦ ENNReal.ofReal (f v)) v :=
        Finset.sum_congr rfl fun v hv ↦
          (Set.indicator_of_mem (s := {v | x ∈ K v ∧ p v}) (hs v hv)
            fun v ↦ ENNReal.ofReal (f v)).symm
    _ ≤ _ := sum_le_tsum s
    _ ≤ _ := h x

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
    (hroot : RootedSumLE K (fun _ ↦ True) (rootedWeight K ν w) E)
    (v : ι) (s : Finset ι) (hs : ∀ q ∈ s, (pointGraph K).Adj q v) :
    ∑ q ∈ s, w q * Real.exp (2 * (ν * #(K q))) ≤ ν * #(K v) / 2 := by
  refine (sum_le_card_mul_of_rootedSumLE (fun i ↦ rootedWeight_nonneg (hw i)) hroot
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
    (hf : RootedSumLE K (¬d ·) (rootedWeight K ν w) E_f)
    (hd : RootedSumLE K d (rootedWeight K ν w) E_d)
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
    refine (sum_le_card_mul_of_rootedSumLE (fun i ↦ rootedWeight_nonneg (hw i))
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
    (hf : RootedSumLE K (¬d ·) (rootedWeight K ν w) E_f)
    (hd : RootedSumLE K d (rootedWeight K ν w) E_d) (x : κ) :
    Summable (fun C : connectedFinsetsMeeting K d x ↦ ∏ i ∈ C.1, w i) ∧
      ∑' C : connectedFinsetsMeeting K d x, ∏ i ∈ C.1, w i ≤ E_f + 2 * (E_f + E_d) / ν * E_d := by
  classical
  -- Regard each connected set as a vertex carrying the union of its point sets.
  let p (C : Finset ι) := ((pointGraph K).induce (C : Set ι)).Connected ∧ ∀ v, d v → C ≠ {v}
  have hmeet (y : κ) : connectedFinsetsMeeting K d y = {C | y ∈ C.biUnion K ∧ p C} := by
    ext C
    simp only [mem_connectedFinsetsMeeting, Set.mem_ofPred_eq, mem_biUnion, p, and_left_comm]
  have h : RootedSumLE (fun C : Finset ι ↦ C.biUnion K) p (fun C ↦ ∏ i ∈ C, w i)
      (E_f + 2 * (E_f + E_d) / ν * E_d) := by
    intro y 𝒮 h𝒮
    apply sum_prod_le_of_rootedSumLE hw hν hE hf hd y 𝒮
    rwa [hmeet]
  rw [hmeet]
  exact h.summable_and_tsum_le (fun C _ ↦ prod_nonneg fun i _ ↦ hw i) x

open scoped ENNReal

/-- [WL] `thm:size-bound`, the count with an arbitrary map `S` to vertex sets.
Only the fibres hit by the contributing objects `s` need a bound, which may count
all objects of the fibre. Free vertices may form singleton sets. -/
theorem tsum_indicator_le_of_rootedSumLE (s : Set I) (S : I → Finset ι) (a : I → ℝ≥0∞)
    (x : κ) (hw : ∀ v, 0 ≤ w v) (hν : 0 < ν) (hE : E_f + E_d ≤ ν / 2)
    (hf : RootedSumLE K (¬d ·) (rootedWeight K ν w) E_f)
    (hd : RootedSumLE K d (rootedWeight K ν w) E_d)
    (hmem : ∀ i ∈ s, S i ∈ connectedFinsetsMeeting K d x)
    (hfibre : ∀ i ∈ s, ∑' j : {j // S j = S i}, a j ≤
      ENNReal.ofReal (Real.exp (2 * ν) / ν) * ∏ v ∈ S i, ENNReal.ofReal (w v)) :
    ∑' i, s.indicator a i ≤
      ENNReal.ofReal (Real.exp (2 * ν) / ν * (E_f + 2 * (E_f + E_d) / ν * E_d)) := by
  classical
  obtain ⟨hsum, htree⟩ := tsum_prod_le_of_rootedSumLE hw hν hE hf hd x
  let T := connectedFinsetsMeeting K d x
  let b := fun C : Finset ι ↦ ENNReal.ofReal (Real.exp (2 * ν) / ν) *
    ENNReal.ofReal (∏ v ∈ C, w v)
  have hle (C : Finset ι) :
      ∑' j : S ⁻¹' {C}, s.indicator a j ≤ T.indicator b C := by
    by_cases hit : ∃ i ∈ s, S i = C
    · obtain ⟨i, hi, rfl⟩ := hit
      rw [Set.indicator_of_mem (hmem i hi)]
      dsimp only [b]
      rw [ENNReal.ofReal_prod_of_nonneg fun v _ ↦ hw v]
      exact (tsum_le_tsum fun j : S ⁻¹' {S i} ↦ s.indicator_le_self a j).trans (hfibre i hi)
    have hout (j : S ⁻¹' {C}) : (j : I) ∉ s := fun hj ↦ hit ⟨j, hj, j.property⟩
    simp [hout]
  rw [← tsum_fiberwise (s.indicator a) S]
  refine (tsum_le_tsum hle).trans ?_
  rw [← _root_.tsum_subtype T b]
  dsimp only [b]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ prod_nonneg fun v _ ↦ hw v) hsum, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal htree)

end SimpleGraph
