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
  `s(𝒞)`), as a summand `f = 0` off the valid terms or in the type of the constituents (done for
  the old occurrences, "incompatible with a member", in `Proof/OccurrenceRegrouping.lean`);
* the choices made in a term (the gaps filled, with their weights; the carriers of the links), as
  data of its constituents, so that the merging condition does not depend on the term.

## Main statements

* `Finset.tsum_eq_tsum_isMergeFamily`, `Finset.summable_iff_isMergeFamily`: a sum over the finite
  sets is the sum over the merge families of the value at their unions.
* `Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily`,
  `Finset.summable_pairwise_iff_isCompatibleMergeFamily`: a sum over the pairwise `R` finite sets
  is the sum over the families of compatible groups.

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

end Finset
