module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The subsets of a disjoint union, and sums over them

The subsets `P` of a union `⋃_{x ∈ S} r x` of pairwise disjoint finite sets correspond to the
families of subsets of the sets `r x`: `P` goes to its parts `P ∩ r x`, a family to its union.  So a
product over `x ∈ S` of sums over subsets of the sets `r x` is a sum over the subsets of the union
which have their parts among those of the sums.  The sums are over pairs of subsets `(P, Q)`, for
two families of sets; for sums over subsets take the second family empty.

A Mathlib candidate, for `Mathlib/Algebra/BigOperators/Ring/Finset.lean`.

## Main statements

* `Finset.biUnion_inter_of_pairwiseDisjoint`: the parts of the union of a family.
* `Finset.biUnion_inter_eq_self`: the union of the parts.
* `Finset.prod_sum_eq_sum_powerset_biUnion`: the product of the sums.
* `Finset.powersetWeight_biUnion`: the term `P` of the partition of unity of a powerset is a product
  over a division of the set.
* `Finset.sum_mul_prod_erase_biUnion`, `Finset.sum_powerset_sum_mul_prod_erase`: sums with a marked
  element over a disjoint union and over the subsets of a set, for the sums over connected sets with
  a marked vertex (`SimpleGraph.markedConnectedSum`).
-/

@[expose] public section

namespace Finset

variable {α ι ι' R : Type*} [DecidableEq ι] [DecidableEq ι'] {S : Finset α} {r Y : α → Finset ι}

/-- **The parts of the union of a family of subsets** of pairwise disjoint sets are the members of
the family. -/
theorem biUnion_inter_of_pairwiseDisjoint (hr : (S : Set α).PairwiseDisjoint r)
    (hY : ∀ x ∈ S, Y x ⊆ r x) {x : α} (hx : x ∈ S) : S.biUnion Y ∩ r x = Y x := by
  ext i
  rw [mem_inter, mem_biUnion]
  refine ⟨fun ⟨⟨x', hx', hi⟩, hix⟩ ↦ ?_, fun hi ↦ ⟨⟨x, hx, hi⟩, hY x hx hi⟩⟩
  obtain rfl : x' = x := by
    by_contra hne
    exact disjoint_left.1 (hr hx' hx hne) (hY x' hx' hi) hix
  exact hi

/-- **A subset of a union is the union of its parts.** -/
theorem biUnion_inter_eq_self {P : Finset ι} (hP : P ⊆ S.biUnion r) :
    S.biUnion (fun x ↦ P ∩ r x) = P := by
  rw [← inter_biUnion, inter_eq_left.2 hP]

/-- **A product of sums over pairs of subsets of the parts of two disjoint unions is a sum over
pairs of subsets of the unions**: for sets `T x` of pairs `(P, Q)` with `P ⊆ r x`, `Q ⊆ r' x`, the
product over `x ∈ S` of the sums over `T x` is the sum over the pairs `(P, Q)` of subsets of the
unions whose parts `(P ∩ r x, Q ∩ r' x)` lie in `T x` for every `x`. -/
theorem prod_sum_eq_sum_powerset_biUnion [CommSemiring R] {r' : α → Finset ι'}
    (hr : (S : Set α).PairwiseDisjoint r) (hr' : (S : Set α).PairwiseDisjoint r')
    {T : α → Finset (Finset ι × Finset ι')}
    (hT : ∀ x ∈ S, ∀ p ∈ T x, p.1 ⊆ r x ∧ p.2 ⊆ r' x) (f : α → Finset ι × Finset ι' → R) :
    ∏ x ∈ S, ∑ p ∈ T x, f x p =
      ∑ p ∈ (S.biUnion r).powerset ×ˢ (S.biUnion r').powerset with
        ∀ x ∈ S, (p.1 ∩ r x, p.2 ∩ r' x) ∈ T x, ∏ x ∈ S, f x (p.1 ∩ r x, p.2 ∩ r' x) := by
  classical
  rw [prod_sum]
  -- a family `p` as a function on `α`
  let e : (∀ x ∈ S, Finset ι × Finset ι') → α → Finset ι × Finset ι' :=
    fun p x ↦ if h : x ∈ S then p x h else (∅, ∅)
  have he : ∀ p {x} (hx : x ∈ S), e p x = p x hx := fun p x hx ↦ dite_eq_left hx
  have hparts : ∀ p ∈ S.pi T, ∀ x ∈ S, S.biUnion (fun x ↦ (e p x).1) ∩ r x = (e p x).1 ∧
      S.biUnion (fun x ↦ (e p x).2) ∩ r' x = (e p x).2 := fun p hp x hx ↦ by
    have h : ∀ x ∈ S, (e p x).1 ⊆ r x ∧ (e p x).2 ⊆ r' x := fun x hx ↦
      hT x hx _ (he p hx ▸ mem_pi.1 hp x hx)
    exact ⟨biUnion_inter_of_pairwiseDisjoint hr (fun x hx ↦ (h x hx).1) hx,
      biUnion_inter_of_pairwiseDisjoint hr' (fun x hx ↦ (h x hx).2) hx⟩
  refine sum_bij' (fun p _ ↦ (S.biUnion fun x ↦ (e p x).1, S.biUnion fun x ↦ (e p x).2))
    (fun q _ x _ ↦ (q.1 ∩ r x, q.2 ∩ r' x)) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    (fun q hq ↦ ?_) fun p hp ↦ ?_
  · refine mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 ?_, mem_powerset.2 ?_⟩, fun x hx ↦ ?_⟩
    · exact biUnion_mono fun x hx ↦ (hT x hx _ (he p hx ▸ mem_pi.1 hp x hx)).1
    · exact biUnion_mono fun x hx ↦ (hT x hx _ (he p hx ▸ mem_pi.1 hp x hx)).2
    · rw [(hparts p hp x hx).1, (hparts p hp x hx).2]
      exact he p hx ▸ mem_pi.1 hp x hx
  · exact mem_pi.2 fun x hx ↦ (mem_filter.1 hq).2 x hx
  · funext x hx
    exact (Prod.ext (hparts p hp x hx).1 (hparts p hp x hx).2).trans (he p hx)
  · obtain ⟨hq, -⟩ := mem_filter.1 hq
    obtain ⟨h, h'⟩ := mem_product.1 hq
    have hq' : ∀ x ∈ S, e (fun x _ ↦ (q.1 ∩ r x, q.2 ∩ r' x)) x = (q.1 ∩ r x, q.2 ∩ r' x) :=
      fun x hx ↦ he (fun x _ ↦ (q.1 ∩ r x, q.2 ∩ r' x)) hx
    exact Prod.ext
      ((biUnion_congr rfl fun x hx ↦ congrArg Prod.fst (hq' x hx)).trans
        (biUnion_inter_eq_self (mem_powerset.1 h)))
      ((biUnion_congr rfl fun x hx ↦ congrArg Prod.snd (hq' x hx)).trans
        (biUnion_inter_eq_self (mem_powerset.1 h')))
  · rw [← prod_attach S]
    refine prod_congr rfl fun x _ ↦ ?_
    rw [(hparts p hp x x.2).1, (hparts p hp x x.2).2, ← he p x.2]

/-- **The term `P` of the partition of unity of a powerset is multiplicative in the set**: for a
division of the set into disjoint parts it is the product of the terms of the parts, each of which
reads `P` in the part only (`powersetWeight_inter`). -/
theorem powersetWeight_biUnion [CommRing R] (hr : (S : Set α).PairwiseDisjoint r) (a : ι → R)
    (P : Finset ι) :
    (S.biUnion r).powersetWeight a P = ∏ x ∈ S, (r x).powersetWeight a P :=
  prod_biUnion hr

/-! ### Sums with a marked element -/

/-- **A sum with a marked element over a disjoint union**: over the union of disjoint sets `C ∈ S`,
the sum of `m(v)` times the product of `w` over the others is the sum over the set `C` of the
marked element of its marked sum times the products of `w` over the other sets. -/
theorem sum_mul_prod_erase_biUnion [CommSemiring R] {S : Finset (Finset ι)}
    (hS : (S : Set (Finset ι)).PairwiseDisjoint id) (m w : ι → R) :
    ∑ v ∈ S.biUnion id, m v * ∏ i ∈ (S.biUnion id).erase v, w i =
      ∑ C ∈ S, (∑ v ∈ C, m v * ∏ i ∈ C.erase v, w i) * ∏ C' ∈ S.erase C, ∏ i ∈ C', w i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert C₀ S hC₀ ih =>
    have hS' : (S : Set (Finset ι)).PairwiseDisjoint id :=
      hS.subset (by simp [Set.subset_insert])
    have hdisj : Disjoint C₀ (S.biUnion id) := by
      rw [disjoint_biUnion_right]
      exact fun C hC ↦ hS (by simp) (by simp [hC]) (fun h ↦ hC₀ (h ▸ hC))
    have hB : ∏ i ∈ S.biUnion id, w i = ∏ C ∈ S, ∏ i ∈ C, w i := prod_biUnion hS'
    rw [biUnion_insert, id, sum_union hdisj, sum_insert hC₀, erase_insert hC₀]
    congr 1
    · rw [← hB, sum_mul]
      refine sum_congr rfl fun v hv ↦ ?_
      rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 hdisj hv),
        prod_union (disjoint_of_subset_left (erase_subset v C₀) hdisj), mul_assoc]
    · have h : ∀ v ∈ S.biUnion id, m v * ∏ i ∈ (C₀ ∪ S.biUnion id).erase v, w i =
          (∏ i ∈ C₀, w i) * (m v * ∏ i ∈ (S.biUnion id).erase v, w i) := fun v hv ↦ by
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 hdisj hv),
          prod_union (disjoint_of_subset_right (erase_subset v _) hdisj)]
        ring
      rw [sum_congr rfl h, ← mul_sum, ih hS', mul_sum]
      refine sum_congr rfl fun C hC ↦ ?_
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hC hC₀).symm,
        prod_insert fun h ↦ hC₀ (mem_of_mem_erase h)]
      ring

/-- **The sum over the subsets with a marked member**: `Σ_{S ⊆ 𝒞} Σ_{C ∈ S} M(C) Π_{S \ {C}} W`
is `Σ_{C ∈ 𝒞} M(C) Π_{𝒞 \ {C}} (1 + W)`. -/
theorem sum_powerset_sum_mul_prod_erase [CommSemiring R] [DecidableEq α] (𝒞 : Finset α)
    (M W : α → R) :
    ∑ S ∈ 𝒞.powerset, ∑ C ∈ S, M C * ∏ C' ∈ S.erase C, W C' =
      ∑ C ∈ 𝒞, M C * ∏ C' ∈ 𝒞.erase C, (1 + W C') := by
  induction 𝒞 using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h₁ : ∀ S ∈ s.powerset, ∑ C ∈ insert a S, M C * ∏ C' ∈ (insert a S).erase C, W C' =
        M a * ∏ C' ∈ S, W C' + W a * ∑ C ∈ S, M C * ∏ C' ∈ S.erase C, W C' := fun S hS ↦ by
      have haS : a ∉ S := fun h ↦ ha (mem_powerset.1 hS h)
      rw [sum_insert haS, erase_insert haS, mul_sum]
      congr 1
      refine sum_congr rfl fun C hC ↦ ?_
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hC haS).symm,
        prod_insert fun h ↦ haS (mem_of_mem_erase h)]
      ring
    have h₂ : ∀ C ∈ s, M C * ∏ C' ∈ (insert a s).erase C, (1 + W C') =
        M C * ∏ C' ∈ s.erase C, (1 + W C') + W a * (M C * ∏ C' ∈ s.erase C, (1 + W C')) :=
      fun C hC ↦ by
        rw [erase_insert_of_ne (ne_of_mem_of_not_mem hC ha).symm,
          prod_insert fun h ↦ ha (mem_of_mem_erase h)]
        ring
    rw [sum_powerset_insert ha, sum_insert ha, erase_insert ha, sum_congr rfl h₁, sum_add_distrib,
      ← mul_sum, ← mul_sum, ih, ← prod_one_add, sum_congr rfl h₂, sum_add_distrib, ← mul_sum]
    ring

end Finset
