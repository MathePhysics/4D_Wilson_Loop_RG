module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.MergeClasses

/-!
# Infinite sums over merge families

The bijections of `ForMathlib/Order/Partition/MergeClasses.lean` between the finite sets and the
merge families (`Finset.mergeClassesEquiv`), and between the pairwise `R` finite sets and the
families of compatible groups (`Finset.compatibleMergeClassesEquiv`), rearrange unconditional
sums: no summability is needed for the identities, and summability transfers.

This is the set-level core of the rearrangement of [WL] `prop:regrouping`.  To apply it to the
terms of `eq:pre-grouping`, the instantiation still has to supply:

* the passage from the ordered sequences of old occurrences of a term to labelled sets, with the
  factor `m! / ∏ m_𝒢!` of `eq:old-occurrences`, since the map from the terms to the families of
  groups is that many to one (done for the old occurrences through their vertices `(Γ, n)` in
  `Proof/OccurrenceRegrouping.lean`);
* the conditions of validity of a term which are not pairwise (`T ⊆ 𝔐` for a link, the count
  `s(𝒞)`), as a summand `f = 0` off the valid terms, local to the groups
  (`Finset.tsum_pairwise_ite_mul_eq_tsum_isCompatibleMergeFamily`; done for the old occurrences,
  "incompatible with a member", in `Proof/OccurrenceRegrouping.lean`, and for all the constituents
  of a term, `TermConstituent.isLocalValidity_isValidTerm` in `Proof/TermRegrouping.lean`);
* the choices made in a term (the gaps filled, with their weights; the carriers of the links), as
  data of its constituents, so that the merging condition does not depend on the term.

## Main statements

* `Finset.tsum_eq_tsum_isMergeFamily`, `Finset.summable_iff_isMergeFamily`: a sum over the finite
  sets is the sum over the merge families of the value at their unions.
* `Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily`,
  `Finset.summable_pairwise_iff_isCompatibleMergeFamily`: a sum over the pairwise `R` finite sets
  is the sum over the families of compatible groups.
* `Finset.tsum_pairwise_mul_eq_tsum_isCompatibleMergeFamily`: with a weight multiplicative over
  the groups, the sum over the families of compatible groups of the products of the weights of
  the groups; `Finset.tsum_pairwise_ite_mul_eq_tsum_isCompatibleMergeFamily`: the same with a
  validity of the sets which is local to the groups.  The old occurrences are regrouped by the
  first (`DressedLoopForm.tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily`).

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:groups-of-step`,
  `prop:regrouping`, `eq:old-occurrences`.
-/

@[expose] public section

namespace Finset

variable {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M] [TopologicalSpace M]

section MergeFamily

variable (P : Set α →o Set α →o Prop)

/-- **A sum over the finite sets is the sum over the merge families of the value at their
unions.** -/
theorem tsum_eq_tsum_isMergeFamily (f : Finset α → M) :
    ∑' s, f s = ∑' S : {S : Finset (Finset α) // IsMergeFamily P S}, f (S.1.sup id) :=
  ((mergeClassesEquiv P).symm.tsum_eq f).symm

/-- The sum over the finite sets converges iff the sum over the merge families does. -/
theorem summable_iff_isMergeFamily (f : Finset α → M) :
    Summable f ↔ Summable fun S : {S : Finset (Finset α) // IsMergeFamily P S} ↦ f (S.1.sup id) :=
  ((mergeClassesEquiv P).symm.summable_iff (f := f)).symm

end MergeFamily

section Compatible

variable (P : Set α →o Set α →o Prop) (R : α → α → Prop)

/-- **The rearrangement of [WL] `prop:regrouping`, at the level of sets**: a sum over the pairwise
`R` finite sets of constituents is the sum over the families of compatible groups of the value at
their unions.  For [WL], `R` is the admissibility of two constituents in one term
(`Finset.IsCompatibleMergeFamily`); what the terms of `eq:pre-grouping` need beyond this identity
is listed in the module docstring. -/
theorem tsum_pairwise_eq_tsum_isCompatibleMergeFamily
    (f : {s : Finset α // (s : Set α).Pairwise R} → M) :
    ∑' s, f s = ∑' S : {S : Finset (Finset α) // IsCompatibleMergeFamily P R S},
      f ((compatibleMergeClassesEquiv P R).symm S) :=
  ((compatibleMergeClassesEquiv P R).symm.tsum_eq f).symm

/-- The sum over the pairwise `R` finite sets converges iff the sum over the families of compatible
groups does. -/
theorem summable_pairwise_iff_isCompatibleMergeFamily
    (f : {s : Finset α // (s : Set α).Pairwise R} → M) :
    Summable f ↔ Summable fun S : {S : Finset (Finset α) // IsCompatibleMergeFamily P R S} ↦
      f ((compatibleMergeClassesEquiv P R).symm S) :=
  ((compatibleMergeClassesEquiv P R).symm.summable_iff (f := f)).symm

end Compatible

section Multiplicative

variable (P : Set α →o Set α →o Prop) (R : α → α → Prop) {K : Type*} [CommSemiring K]
  [TopologicalSpace K]

/-- **The regrouping of [WL] `prop:regrouping` with a weight multiplicative over the groups**:
if the weight `φ` of the union of a family of compatible groups is the product of the weights of
the groups (`φ (S.sup id) = ∏_{A ∈ S} φ A`), a sum over the pairwise `R` finite sets of
`φ s · h s` is the sum over the families `S` of compatible groups of `∏_{A ∈ S} φ A · h (⋃ S)`.
The factor `h` is arbitrary: the part of a term which is not yet factorised over its groups. -/
theorem tsum_pairwise_mul_eq_tsum_isCompatibleMergeFamily (φ h : Finset α → K)
    (hφ : ∀ S, IsCompatibleMergeFamily P R S → φ (S.sup id) = ∏ A ∈ S, φ A) :
    ∑' s : {s : Finset α // (s : Set α).Pairwise R}, φ s * h s =
      ∑' S : {S : Finset (Finset α) // IsCompatibleMergeFamily P R S},
        (∏ A ∈ S.1, φ A) * h (S.1.sup id) :=
  (tsum_pairwise_eq_tsum_isCompatibleMergeFamily P R fun s ↦ φ s * h s).trans <|
    tsum_congr fun S ↦ by rw [coe_compatibleMergeClassesEquiv_symm_apply, hφ S.1 S.2]

/-- **The regrouping with a validity local to the groups** ([WL] `prop:regrouping`): if a set is
valid (`V`) iff each group of it is, and the factor `f` of the union of a family of compatible
groups is the product of the factors of the groups, a sum over the pairwise `R` finite sets of
the valid sets of `f s · h s` is the sum over the families of compatible groups of
`∏_{A ∈ S} 𝟙[V A] f A · h (⋃ S)`: the union of valid compatible groups is a valid set, and the
groups of a valid set are valid. -/
theorem tsum_pairwise_ite_mul_eq_tsum_isCompatibleMergeFamily (V : Finset α → Prop)
    [DecidablePred V] (f h : Finset α → K)
    (hV : ∀ S, IsCompatibleMergeFamily P R S → (V (S.sup id) ↔ ∀ A ∈ S, V A))
    (hf : ∀ S, IsCompatibleMergeFamily P R S → f (S.sup id) = ∏ A ∈ S, f A) :
    ∑' s : {s : Finset α // (s : Set α).Pairwise R}, (if V s then f s else 0) * h s =
      ∑' S : {S : Finset (Finset α) // IsCompatibleMergeFamily P R S},
        (∏ A ∈ S.1, if V A then f A else 0) * h (S.1.sup id) :=
  tsum_pairwise_mul_eq_tsum_isCompatibleMergeFamily P R (fun s ↦ if V s then f s else 0) h
    fun S hS ↦ by
      rw [prod_ite_zero, hf S hS]
      exact if_congr (hV S hS) rfl rfl

end Multiplicative

end Finset
