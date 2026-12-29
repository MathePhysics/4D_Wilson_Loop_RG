module

public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.SiteSets
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# The neighbour graph of the sites; sets which a gap cannot split

Two sites of the torus are *neighbours* if they are distinct and at an `ℓ^∞`-distance of at most
`1`.  A set of sites is *`dinf`-preconnected* if the neighbour graph induced on it is
preconnected: equivalently (`isDinfPreconnected_iff`), it is not the union of two nonempty parts
at an `ℓ^∞`-distance of at least `2`.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses
this property of its boxes and cubes without naming it, in the form "`X` is connected, being a
product of intervals, so that it lies in a connected component of `Z_{n'}`" (the proof of
`lem:relic-reach`(i)) and "a cube of `𝗌_j` in `S_j` lies either in `𝒵` or in a component of
`Z_n` at an `ℓ^∞`-distance of at least `M R_n a_n` from `𝒵`" (the new label of the operation,
after `lem:r-integrals`): a preconnected set inside `Z` meets a part `Y` of `Z` which is at a
positive distance from the rest of `Z` only if it lies in `Y`.

## Main definitions

* `CoreLean.WilsonLoop.siteGraph`: the `ℓ^∞`-neighbour graph of the sites.
* `CoreLean.WilsonLoop.IsDinfPreconnected`: a set on which the neighbour graph is preconnected.

## Main results

* `CoreLean.WilsonLoop.isDinfPreconnected_iff`: a set is `dinf`-preconnected iff every set which
  is closed under the neighbours in it contains it or misses it.
* `CoreLean.WilsonLoop.IsDinfPreconnected.subset_or_disjoint_of_distGE`: a preconnected set in
  `Z` lies in, or misses, a part `Y` of `Z` at a positive distance from `Z \ Y`.
* `CoreLean.WilsonLoop.IsDinfPreconnected.exists_boundary_pair`: a preconnected set meeting `Y` and
  its complement has a site of `Y` next to a site outside (a discrete intermediate value theorem);
  `CoreLean.WilsonLoop.exists_boundary_pair_dinf_le`: the same in a ball, and
  `CoreLean.WilsonLoop.CubeGrid.IsUnion.inter_of_distGE`: a union of cubes cut by a set whose
  boundary it avoids is a union of cubes.
* `CoreLean.WilsonLoop.IsDinfPreconnected.union`,
  `CoreLean.WilsonLoop.isDinfPreconnected_biUnion`,
  `CoreLean.WilsonLoop.isDinfPreconnected_biUnion_of_descent`: unions of preconnected pieces
  chained by neighbouring sites are preconnected.
* `CoreLean.WilsonLoop.isDinfPreconnected_siteBox`, `CoreLean.WilsonLoop.CubeGrid.
  isDinfPreconnected_sites`: balls and cubes are preconnected.
* `CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_of_isConn`: a connected union of
  cubes (`def:localisation`(i)) is preconnected as a set of sites;
  `CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_box`: so is a box of cubes.

## Implementation notes

Two sites at the `ℓ^∞`-distance at most `1` are the centres of closed cells `Δ₀` which have a
point in common, so a preconnected set of sites is a connected union of closed cells; we do not
use the topology of the torus.  The name avoids a clash with `Cubes.Linked`, the chains of cubes
sharing a wall.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {n : ℕ} [NeZero n]

/-! ### The neighbour graph -/

/-- **The `ℓ^∞`-neighbour graph of the sites** of `T_n`: two distinct sites are adjacent if they
are at an `ℓ^∞`-distance of at most `1`. -/
def siteGraph (n : ℕ) [NeZero n] : SimpleGraph (Site n) where
  Adj x y := x ≠ y ∧ dinf x y ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (dinf_comm _ _).trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem siteGraph_adj {x y : Site n} : (siteGraph n).Adj x y ↔ x ≠ y ∧ dinf x y ≤ 1 :=
  Iff.rfl

/-- **A `dinf`-preconnected set of sites**: the neighbour graph induced on it is preconnected.
See `isDinfPreconnected_iff` for the form in which it is used. -/
def IsDinfPreconnected (A : Finset (Site n)) : Prop :=
  ((siteGraph n).induce (A : Set (Site n))).Preconnected

/-- **A set is `dinf`-preconnected iff no gap splits it**: every set `Y` which contains, with a
site of `A`, the sites of `A` at an `ℓ^∞`-distance of at most `1` from it contains all of `A` or
misses `A`. -/
theorem isDinfPreconnected_iff {A : Finset (Site n)} :
    IsDinfPreconnected A ↔ ∀ Y : Finset (Site n),
      (∀ x ∈ A, ∀ y ∈ A, dinf x y ≤ 1 → x ∈ Y → y ∈ Y) → A ⊆ Y ∨ Disjoint A Y := by
  classical
  constructor
  · intro h Y hY
    by_cases hAY : ∃ x ∈ A, x ∈ Y
    · obtain ⟨x, hxA, hxY⟩ := hAY
      refine Or.inl fun y hyA ↦ ?_
      obtain ⟨p⟩ := h ⟨x, hxA⟩ ⟨y, hyA⟩
      suffices key : ∀ (u v : (A : Set (Site n)))
          (_ : ((siteGraph n).induce (A : Set (Site n))).Walk u v), (u : Site n) ∈ Y →
            (v : Site n) ∈ Y from key _ _ p hxY
      intro u v p
      induction p with
      | nil => exact id
      | cons hadj _ ih =>
        exact fun hu ↦ ih (hY _ (Subtype.prop _) _ (Subtype.prop _)
          (SimpleGraph.induce_adj.1 hadj).2 hu)
    · exact Or.inr (disjoint_left.2 fun x hx hxY ↦ hAY ⟨x, hx, hxY⟩)
  · rintro h ⟨x, hx⟩ ⟨y, hy⟩
    set H := (siteGraph n).induce (A : Set (Site n))
    let Y := A.filter fun z ↦ ∃ hz : z ∈ A, H.Reachable ⟨x, hx⟩ ⟨z, hz⟩
    have hYc : ∀ u ∈ A, ∀ v ∈ A, dinf u v ≤ 1 → u ∈ Y → v ∈ Y := by
      intro u hu v hv huv huY
      obtain ⟨-, hu', hr⟩ := mem_filter.1 huY
      refine mem_filter.2 ⟨hv, hv, ?_⟩
      by_cases he : u = v
      · subst he
        exact hr
      · exact hr.trans (SimpleGraph.Adj.reachable (G := H) (u := ⟨u, hu'⟩) (v := ⟨v, hv⟩)
          (SimpleGraph.induce_adj.2 ⟨he, huv⟩))
    rcases h Y hYc with hsub | hdis
    · obtain ⟨-, _, hr⟩ := mem_filter.1 (hsub hy)
      exact hr
    · exact absurd (mem_filter.2 ⟨hx, hx, SimpleGraph.Reachable.refl _⟩) (disjoint_left.1 hdis hx)

/-- The empty set is preconnected. -/
@[simp]
theorem isDinfPreconnected_empty : IsDinfPreconnected (∅ : Finset (Site n)) :=
  isDinfPreconnected_iff.2 fun _ _ ↦ Or.inl (empty_subset _)

/-- A single site is preconnected. -/
@[simp]
theorem isDinfPreconnected_singleton (x : Site n) : IsDinfPreconnected {x} :=
  isDinfPreconnected_iff.2 fun Y _ ↦ by
    by_cases hx : x ∈ Y
    · exact Or.inl (singleton_subset_iff.2 hx)
    · exact Or.inr (disjoint_singleton_left.2 hx)

/-- **A preconnected set in `Z` lies in, or misses, a part `Y` of `Z` at a positive distance from
the rest `Z \ Y`.** -/
theorem IsDinfPreconnected.subset_or_disjoint_of_distGE {A Y Z : Finset (Site n)}
    (hA : IsDinfPreconnected A) (hAZ : A ⊆ Z) (hY : DistGE 1 Y (Z \ Y)) :
    A ⊆ Y ∨ Disjoint A Y := by
  refine isDinfPreconnected_iff.1 hA Y fun x _ y hy hxy hxY ↦ by_contra fun hyY ↦ ?_
  have := hY x hxY y (mem_sdiff.2 ⟨hAZ hy, hyY⟩)
  omega

/-- **A preconnected set meeting `Y` and its complement has a site of `Y` next to a site outside
`Y`** (a discrete intermediate value theorem: "a path from a point of `Y` to a point of its
complement passes next to the boundary of `Y`"). -/
theorem IsDinfPreconnected.exists_boundary_pair {A : Finset (Site n)} (hA : IsDinfPreconnected A)
    (Y : Finset (Site n)) {x w : Site n} (hx : x ∈ A) (hw : w ∈ A) (hxY : x ∈ Y) (hwY : w ∉ Y) :
    ∃ z ∈ A, ∃ z' ∈ A, z ∈ Y ∧ z' ∉ Y ∧ dinf z z' ≤ 1 := by
  by_contra! hc
  rcases isDinfPreconnected_iff.1 hA Y fun u hu v hv huv huY ↦
      by_contra fun hvY ↦ (hc u hu v hv huY hvY).not_ge huv with h | h
  · exact hwY (h hw)
  · exact disjoint_left.1 h hx hxY

/-! ### Unions of preconnected sets -/

/-- In a set closed under the neighbours in `B`, a preconnected part of `B` is contained or
missed, and two such parts with neighbouring sites are contained together. -/
private theorem subset_iff_subset_of_dinf_le_one {A A' B Y : Finset (Site n)} (hAB : A ⊆ B)
    (hA'B : A' ⊆ B) (hA' : IsDinfPreconnected A')
    (hY : ∀ x ∈ B, ∀ y ∈ B, dinf x y ≤ 1 → x ∈ Y → y ∈ Y) (hA : IsDinfPreconnected A)
    (h : ∃ x ∈ A, ∃ y ∈ A', dinf x y ≤ 1) : A ⊆ Y ↔ A' ⊆ Y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hcl : ∀ {A₀ : Finset (Site n)}, A₀ ⊆ B → IsDinfPreconnected A₀ →
      A₀ ⊆ Y ∨ Disjoint A₀ Y := fun hsub hA₀ ↦
    isDinfPreconnected_iff.1 hA₀ Y fun u hu v hv ↦ hY u (hsub hu) v (hsub hv)
  refine ⟨fun hAY ↦ ?_, fun hA'Y ↦ ?_⟩
  · have hyY := hY x (hAB hx) y (hA'B hy) hxy (hAY hx)
    exact (hcl hA'B hA').resolve_right fun hd ↦ disjoint_left.1 hd hy hyY
  · have hxY := hY y (hA'B hy) x (hAB hx) (by rwa [dinf_comm]) (hA'Y hy)
    exact (hcl hAB hA).resolve_right fun hd ↦ disjoint_left.1 hd hx hxY

/-- **The union of two preconnected sets with neighbouring sites is preconnected.** -/
theorem IsDinfPreconnected.union {A B : Finset (Site n)} (hA : IsDinfPreconnected A)
    (hB : IsDinfPreconnected B) (h : ∃ x ∈ A, ∃ y ∈ B, dinf x y ≤ 1) :
    IsDinfPreconnected (A ∪ B) := by
  refine isDinfPreconnected_iff.2 fun Y hY ↦ ?_
  have key := subset_iff_subset_of_dinf_le_one subset_union_left subset_union_right hB hY hA h
  rcases isDinfPreconnected_iff.1 hA Y fun x hx y hy ↦
      hY x (mem_union_left _ hx) y (mem_union_left _ hy) with hAY | hAY
  · exact Or.inl (union_subset hAY (key.1 hAY))
  · refine Or.inr (disjoint_union_left.2 ⟨hAY, ?_⟩)
    refine (isDinfPreconnected_iff.1 hB Y fun x hx y hy ↦
      hY x (mem_union_right _ hx) y (mem_union_right _ hy)).resolve_left fun hBY ↦ ?_
    obtain ⟨x, hx, -⟩ := h
    exact disjoint_left.1 hAY hx (key.2 hBY hx)

/-- **A union of preconnected pieces chained by neighbouring sites is preconnected**: if every
piece `A i`, `i ∈ s`, is reached from the piece `A b` by a chain of pieces of `s` in which
consecutive pieces are related by `R`, and pieces related by `R` have neighbouring sites, then
the union of the pieces is preconnected. -/
theorem isDinfPreconnected_biUnion {ι : Type*} {s : Finset ι}
    {A : ι → Finset (Site n)} (hA : ∀ i ∈ s, IsDinfPreconnected (A i)) (R : ι → ι → Prop)
    (hR : ∀ i ∈ s, ∀ j ∈ s, R i j → ∃ x ∈ A i, ∃ y ∈ A j, dinf x y ≤ 1) (b : ι)
    (hs : ∀ i ∈ s, Relation.ReflTransGen (fun i j ↦ i ∈ s ∧ j ∈ s ∧ R i j) b i) :
    IsDinfPreconnected (s.biUnion A) := by
  refine isDinfPreconnected_iff.2 fun Y hY ↦ ?_
  have hsub : ∀ i ∈ s, A i ⊆ s.biUnion A := fun i hi ↦ subset_biUnion_of_mem A hi
  have hcl : ∀ i ∈ s, A i ⊆ Y ∨ Disjoint (A i) Y := fun i hi ↦
    isDinfPreconnected_iff.1 (hA i hi) Y fun u hu v hv ↦ hY u (hsub i hi hu) v (hsub i hi hv)
  have key : ∀ i ∈ s, (A i ⊆ Y ↔ A b ⊆ Y) := by
    intro i hi
    induction hs i hi with
    | refl => exact Iff.rfl
    | tail _ hjk ih =>
      obtain ⟨hj, hk, hR'⟩ := hjk
      exact (subset_iff_subset_of_dinf_le_one (hsub _ hj) (hsub _ hk) (hA _ hk) hY (hA _ hj)
        (hR _ hj _ hk hR')).symm.trans (ih hj)
  by_cases hb : A b ⊆ Y
  · exact Or.inl (biUnion_subset.2 fun i hi ↦ (key i hi).2 hb)
  · refine Or.inr (disjoint_left.2 fun x hx hxY ↦ ?_)
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact hb ((key i hi).1 ((hcl i hi).resolve_right fun hd ↦ disjoint_left.1 hd hxi hxY))

/-- **Preconnected by descent**: if every piece `A i`, `i ∈ s`, other than `A b` has a site
neighbouring a site of a piece of `s` of smaller potential `Φ`, then the union of the pieces is
preconnected. -/
theorem isDinfPreconnected_biUnion_of_descent {ι : Type*} {s : Finset ι}
    {A : ι → Finset (Site n)} (hA : ∀ i ∈ s, IsDinfPreconnected (A i)) (b : ι) (Φ : ι → ℕ)
    (h : ∀ i ∈ s, i ≠ b → ∃ j ∈ s, Φ j < Φ i ∧ ∃ x ∈ A i, ∃ y ∈ A j, dinf x y ≤ 1) :
    IsDinfPreconnected (s.biUnion A) := by
  refine isDinfPreconnected_biUnion hA (fun i j ↦ ∃ x ∈ A i, ∃ y ∈ A j, dinf x y ≤ 1)
    (fun _ _ _ _ hij ↦ hij) b fun i hi ↦ ?_
  induction hΦ : Φ i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    by_cases hib : i = b
    · rw [hib]
    obtain ⟨j, hj, hji, x, hx, y, hy, hxy⟩ := h i hi hib
    exact (ih _ (hΦ ▸ hji) j hj rfl).tail ⟨hj, hi, y, hy, x, hx, by rwa [dinf_comm]⟩

/-- **Preconnected by descent, for sites**: if every site of `A` other than `a` has a neighbour
in `A` of a smaller potential `Φ`, then `A` is preconnected. -/
theorem isDinfPreconnected_of_descent {A : Finset (Site n)} (a : Site n) (Φ : Site n → ℕ)
    (h : ∀ x ∈ A, x ≠ a → ∃ y ∈ A, Φ y < Φ x ∧ dinf x y ≤ 1) : IsDinfPreconnected A := by
  rw [← biUnion_singleton_eq_self (s := A)]
  refine isDinfPreconnected_biUnion_of_descent (fun x _ ↦ isDinfPreconnected_singleton x) a Φ
    fun x hx hxa ↦ ?_
  obtain ⟨y, hy, hyx, hxy⟩ := h x hx hxa
  exact ⟨y, hy, hyx, x, mem_singleton_self x, y, mem_singleton_self y, hxy⟩

/-- **Balls are preconnected**: a site of the ball other than its centre has a neighbour in the
ball which is closer to the centre in one coordinate. -/
theorem isDinfPreconnected_siteBox (c : Site n) (ρ : ℕ) : IsDinfPreconnected (siteBox c ρ) := by
  refine isDinfPreconnected_of_descent c (fun x ↦ ∑ μ, cd (x μ - c μ))
    fun x hx hxc ↦ ?_
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hxc
  have hv : 0 < cd (x μ - c μ) := by
    refine Nat.pos_of_ne_zero fun h ↦ hμ ?_
    rw [cd, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h
    exact h
  obtain ⟨w, hw, hvw⟩ := exists_cd_split (h := cd (x μ - c μ) - 1) (l := 1)
    (v := x μ - c μ) (by omega)
  have hxρ := dinf_le_iff.1 (mem_siteBox.1 hx)
  refine ⟨Function.update x μ (c μ + w), mem_siteBox.2 (dinf_le_iff.2 fun ν ↦ ?_), ?_,
    dinf_le_iff.2 fun ν ↦ ?_⟩
  · rcases eq_or_ne ν μ with rfl | hν
    · rw [Function.update_self, add_sub_cancel_left]
      exact hw.trans ((Nat.sub_le _ _).trans (hxρ ν))
    · rw [Function.update_of_ne hν]
      exact hxρ ν
  · refine Finset.sum_lt_sum (fun ν _ ↦ ?_) ⟨μ, mem_univ _, ?_⟩
    · rcases eq_or_ne ν μ with rfl | hν
      · rw [Function.update_self, add_sub_cancel_left]
        exact hw.trans (Nat.sub_le _ _)
      · rw [Function.update_of_ne hν]
    · rw [Function.update_self, add_sub_cancel_left]
      omega
  · rcases eq_or_ne ν μ with rfl | hν
    · rw [Function.update_self, show x ν - (c ν + w) = x ν - c ν - w by ring]
      exact hvw
    · rw [Function.update_of_ne hν, sub_self, cd_zero]
      exact zero_le_one

/-- **A site of `Y` and a site outside give a site of `Y` next to a site outside, no farther from
the first than the second is** (`IsDinfPreconnected.exists_boundary_pair` in the ball of the
centre `x` and the radius `|w - x|_∞`). -/
theorem exists_boundary_pair_dinf_le (Y : Finset (Site n)) {x w : Site n} (hxY : x ∈ Y)
    (hwY : w ∉ Y) :
    ∃ z z', z ∈ Y ∧ z' ∉ Y ∧ dinf z z' ≤ 1 ∧ dinf z x ≤ dinf w x ∧ dinf z' x ≤ dinf w x := by
  obtain ⟨z, hz, z', hz', h⟩ := (isDinfPreconnected_siteBox x (dinf w x)).exists_boundary_pair Y
    (self_mem_siteBox x _) (mem_siteBox.2 le_rfl) hxY hwY
  exact ⟨z, z', h.1, h.2.1, h.2.2, mem_siteBox.1 hz, mem_siteBox.1 hz'⟩

namespace CubeGrid

variable (g : CubeGrid n)

/-- **The cubes of a grid are preconnected.** -/
theorem isDinfPreconnected_sites (c : g.Idx) : IsDinfPreconnected (g.sites c) :=
  isDinfPreconnected_siteBox _ _

/-- **A union of cubes chained by touching cubes is preconnected**: if every cube of `B` is
reached from `b` by a chain of cubes of `B` in which consecutive cubes are related by `R`, and
cubes related by `R` touch, then the union of the cubes of `B` is preconnected. -/
theorem isDinfPreconnected_unionSites {B : Finset g.Idx} (R : g.Idx → g.Idx → Prop)
    (hR : ∀ d d', R d d' → Cubes.Touch d d') (b : g.Idx)
    (hB : ∀ d ∈ B, Relation.ReflTransGen (fun d d' ↦ d ∈ B ∧ d' ∈ B ∧ R d d') b d) :
    IsDinfPreconnected (g.unionSites B) := by
  rw [unionSites_eq_biUnion]
  exact isDinfPreconnected_biUnion (fun d _ ↦ g.isDinfPreconnected_sites d) R
    (fun _ _ _ _ h ↦ g.exists_dinf_le_one_of_touch (hR _ _ h)) b hB

/-- **A union of cubes preconnected by descent**: if every cube of `B` other than `b` touches a
cube of `B` of a smaller potential `Φ`, then the union of the cubes of `B` is preconnected. -/
theorem isDinfPreconnected_unionSites_of_descent {B : Finset g.Idx} (b : g.Idx)
    (Φ : g.Idx → ℕ) (h : ∀ d ∈ B, d ≠ b → ∃ d' ∈ B, Φ d' < Φ d ∧ Cubes.Touch d d') :
    IsDinfPreconnected (g.unionSites B) := by
  rw [unionSites_eq_biUnion]
  refine isDinfPreconnected_biUnion_of_descent (fun d _ ↦ g.isDinfPreconnected_sites d) b Φ
    fun d hd hdb ↦ ?_
  obtain ⟨d', hd', hlt, ht⟩ := h d hd hdb
  exact ⟨d', hd', hlt, g.exists_dinf_le_one_of_touch ht⟩

/-- **A connected union of cubes is preconnected as a set of sites** (Core, `def:localisation`(i):
cubes which share a wall touch). -/
theorem isDinfPreconnected_unionSites_of_isConn {B : Finset g.Idx} (hB : Cubes.IsConn B) :
    IsDinfPreconnected (g.unionSites B) := by
  obtain ⟨b, hb⟩ := hB.nonempty
  refine g.isDinfPreconnected_unionSites (fun d d' ↦ (wallGraph (ZMod g.num)).Adj d d')
    (fun _ _ ↦ Cubes.touch_of_adj) b fun d hd ↦ ?_
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hB.preconnected ⟨b, hb⟩ ⟨d, hd⟩)
  exact hr.lift Subtype.val fun u v huv ↦ ⟨u.2, v.2, huv⟩

/-- **The union of the cubes of a box is preconnected** (the box `c + t`, `0 ≤ t_μ < l_μ`, of
`Cubes.box`, which is connected if it is nonempty, `Cubes.isConn_box`). -/
theorem isDinfPreconnected_unionSites_box (c : g.Idx) (l : Fin 4 → ℕ) :
    IsDinfPreconnected (g.unionSites (Cubes.box c l)) := by
  rcases (Cubes.box c l).eq_empty_or_nonempty with h | h
  · rw [h, unionSites_eq_biUnion, biUnion_empty]
    exact isDinfPreconnected_empty
  · exact g.isDinfPreconnected_unionSites_of_isConn (Cubes.isConn_box h)

variable {g}

/-- **A union of cubes cut by a set whose boundary it avoids**: if `X` is a union of cubes of a
grid and the sites of `Y` in `X` are not next to `Yᶜ`, then `X ∩ Y` is a union of cubes, each cube
of `X` lying in `Y` or missing it (the Core, the proof of `lem:join-plaquettes`: "a cube of `Ω_i`
lies in `𝖸 \ 𝖪` or does not meet `𝖸`"). -/
theorem IsUnion.inter_of_distGE {X Y : Finset (Site n)} (hX : g.IsUnion X)
    (h : DistGE 1 Yᶜ (Y ∩ X)) : g.IsUnion (X ∩ Y) := fun x hx ↦ by
  have hQ := hX x (mem_inter.1 hx).1
  refine subset_inter hQ fun w hw ↦ by_contra fun hwY ↦ ?_
  obtain ⟨z, hz, z', -, hzY, hz'Y, hzz'⟩ := (g.isDinfPreconnected_sites _).exists_boundary_pair Y
    (mem_sites_cubeOf x) hw (mem_inter.1 hx).2 hwY
  have := h z' (mem_compl.2 hz'Y) z (mem_inter.2 ⟨hzY, hQ hz⟩)
  rw [dinf_comm] at this
  omega

end CubeGrid

end WilsonLoop

end CoreLean
