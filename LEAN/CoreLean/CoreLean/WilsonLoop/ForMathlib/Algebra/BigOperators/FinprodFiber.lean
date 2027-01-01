module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Products over the fibres of a map and of a coarser map

If `k' : ι → κ'` is constant on the fibres of `k : ι → κ`, every fibre of `k'` is a disjoint union
of fibres of `k`. Two functions on a finite type with the same products over the fibres of `k`
therefore have the same products over the fibres of `k'`.

## Main statements

* `finprod_subtype_eq_prod_filter`, `finsum_subtype_eq_sum_filter`: the product over a subtype as a
  product over a finset.
* `finprod_subtype_comp_eq_prod`, `finsum_subtype_comp_eq_sum`: the product over the preimage of a
  set of values, by the values.
* `finprod_fiber_congr_of_factorsThrough`, `finsum_fiber_congr_of_factorsThrough`.
* `finprod_subtype_comp_congr`, `finsum_subtype_comp_congr`: the same for two functions on two
  finite types, over the preimages of a set of values.
-/

public section

/-- The product over the subtype of a decidable predicate on a finite type, as a product over a
finset. -/
@[to_additive /-- The sum over the subtype of a decidable predicate on a finite type, as a sum over
a finset. -/]
theorem finprod_subtype_eq_prod_filter {ι M : Type*} [Fintype ι] [CommMonoid M] (p : ι → Prop)
    [DecidablePred p] (f : ι → M) : ∏ᶠ i : {i // p i}, f i = ∏ i with p i, f i := by
  rw [finprod_subtype_eq_finprod_cond]
  exact finprod_cond_eq_prod_of_cond_iff f (by simp)

/-- **The product over the preimage of a set of values is the product over these values of the
products over the fibres**, for a finset `t` which contains all the values of the map. -/
@[to_additive /-- **The sum over the preimage of a set of values is the sum over these values of the
sums over the fibres**, for a finset `t` which contains all the values of the map. -/]
theorem finprod_subtype_comp_eq_prod {ι κ M : Type*} [Finite ι] [CommMonoid M] (k : ι → κ)
    (f : ι → M) (p : κ → Prop) [DecidablePred p] {t : Finset κ} (ht : ∀ i, k i ∈ t) :
    ∏ᶠ i : {i // p (k i)}, f i = ∏ j ∈ t with p j, ∏ᶠ i : {i // k i = j}, f i := by
  classical
  have := Fintype.ofFinite ι
  rw [finprod_subtype_eq_prod_filter, ← Finset.prod_fiberwise_of_maps_to (g := k)
    (t := t.filter p) fun i hi ↦ Finset.mem_filter.2 ⟨ht i, (Finset.mem_filter.1 hi).2⟩]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [finprod_subtype_eq_prod_filter, Finset.filter_filter]
  exact Finset.prod_congr (Finset.filter_congr fun i _ ↦
    ⟨And.right, fun hi ↦ ⟨hi ▸ (Finset.mem_filter.1 hj).2, hi⟩⟩) fun _ _ ↦ rfl

/-- **Equal products over the fibres of two maps give equal products over the preimages of a set of
values.** The two functions may live on different finite types. -/
@[to_additive /-- **Equal sums over the fibres of two maps give equal sums over the preimages of a
set of values.** The two functions may live on different finite types. -/]
theorem finprod_subtype_comp_congr {ι ι' κ M : Type*} [Finite ι] [Finite ι'] [CommMonoid M]
    {k : ι → κ} {k' : ι' → κ} {f : ι → M} {g : ι' → M}
    (h : ∀ j, ∏ᶠ i : {i // k i = j}, f i = ∏ᶠ i : {i // k' i = j}, g i) (p : κ → Prop) :
    ∏ᶠ i : {i // p (k i)}, f i = ∏ᶠ i : {i // p (k' i)}, g i := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  rw [finprod_subtype_comp_eq_prod k f p (t := Finset.univ.image k ∪ Finset.univ.image k')
      (by simp),
    finprod_subtype_comp_eq_prod k' g p (t := Finset.univ.image k ∪ Finset.univ.image k')
      (by simp)]
  exact Finset.prod_congr rfl fun j _ ↦ h j

/-- **Equal products over the fibres of a map give equal products over the fibres of a coarser
map.** That `k'` is coarser than `k` is the relation `Function.FactorsThrough`, so `k'` need not be
given as a composite with `k`. -/
@[to_additive /-- **Equal sums over the fibres of a map give equal sums over the fibres of a coarser
map.** That `k'` is coarser than `k` is the relation `Function.FactorsThrough`, so `k'` need not be
given as a composite with `k`. -/]
theorem finprod_fiber_congr_of_factorsThrough {ι κ κ' M : Type*} [Finite ι] [CommMonoid M]
    {k : ι → κ} {k' : ι → κ'} (hk : k'.FactorsThrough k) {f g : ι → M}
    (h : ∀ j, ∏ᶠ i : {i // k i = j}, f i = ∏ᶠ i : {i // k i = j}, g i) (j' : κ') :
    ∏ᶠ i : {i // k' i = j'}, f i = ∏ᶠ i : {i // k' i = j'}, g i := by
  have hk' : (fun i ↦ ∃ i', k i' = k i ∧ k' i' = j') = fun i ↦ k' i = j' := funext fun i ↦
    propext ⟨fun ⟨_, e, h'⟩ ↦ (hk e).symm.trans h', fun h' ↦ ⟨i, rfl, h'⟩⟩
  have key := finprod_subtype_comp_congr h fun j ↦ ∃ i, k i = j ∧ k' i = j'
  rwa [hk'] at key
