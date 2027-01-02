module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Products over the pairs of a sigma type with a given first entry

## Main statements

* `finprod_sigma_fst_eq`, `finsum_sigma_fst_eq`: the product over the pairs `⟨i, q⟩` with a given
  `i` and a condition on the pair is a product over the second entry `q`.

## Implementation notes

No finiteness is assumed, since both sides are products over equivalent types. The product over all
pairs as an iterated product needs it (`finprod_curry`).
-/

public section

/-- **The product over the pairs with a given first entry `i` is the product over the second
entry**, with a further condition `P` on the pairs. -/
@[to_additive /-- **The sum over the pairs with a given first entry `i` is the sum over the second
entry**, with a further condition `P` on the pairs. -/]
theorem finprod_sigma_fst_eq {ι M : Type*} [CommMonoid M] {κ : ι → Type*} (i : ι)
    (P : (Σ i, κ i) → Prop) (f : (Σ i, κ i) → M) :
    ∏ᶠ q : {q : Σ i, κ i // q.1 = i ∧ P q}, f q = ∏ᶠ q : {q : κ i // P ⟨i, q⟩}, f ⟨i, q⟩ :=
  (finprod_comp_equiv (((Equiv.sigmaSubtype i).symm.subtypeEquiv fun _ ↦ Iff.rfl).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun q : Σ i, κ i ↦ q.1 = i) P))
    (f := fun q ↦ f q.1)).symm
