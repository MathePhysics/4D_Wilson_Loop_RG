module

public import CoreLean.WilsonLoop.Cluster.Ursell
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.MergeTies

/-!
# The polymers of a cluster lie in one merge class

A cluster of a hard-core gas (`HardCoreGas.IsCluster`) cannot be split into two nonempty parts
with every polymer of one compatible with every polymer of the other.  Hence an equivalence
relation which relates any two incompatible polymers of the cluster relates all its polymers
(`HardCoreGas.IsCluster.rel`).  For the least relation closed under a merging condition `P`
(`Finset.mergeSetoid`), in which any two elements whose singletons satisfy `P` are related, this
says that the polymers of a cluster lie in one merge class as soon as `P` ties its incompatible
polymers.

This is the statement of [WL] after `def:groups-of-step` that an old occurrence belongs to one
group of the step `k + 1`: "any two groups of an old occurrence are joined by a chain of groups of
the occurrence in which consecutive ones are incompatible, the incompatibility graph of a cluster
being connected, so that (v) ties them".  The copies of one cluster in a sequence of old
occurrences (`eq:old-occurrences`) then lie in one group as well, since the copies of one group of
the step `k` are tied (`HardCoreGas.IsCluster.mergeSetoid_of_copies`): the sequences of old
occurrences are recorded group by group, and a cluster with its multiplicity, an occurrence vertex
of [WL] `sec:count`, goes whole to one group.

## Main statements

* `HardCoreGas.IsCluster.rel`: an equivalence relation relating the incompatible polymers of a
  cluster relates all its polymers.
* `HardCoreGas.IsCluster.mergeSetoid`: the polymers of a cluster, placed in a finite set `s` by a
  map `ι`, lie in one merge class of `s` when `P` ties their incompatible pairs.
* `HardCoreGas.IsCluster.mergeSetoid_of_copies`: the same for several copies `ι i` of the cluster,
  when `P` also ties the copies of each polymer.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:groups-of-step` (v)
  and the remark after it, `eq:old-occurrences`, `prop:regrouping`, `sec:count`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

namespace HardCoreGas

variable {Q : Type*} {G : HardCoreGas Q} {Γ : Multiset Q}

/-- **The polymers of a cluster are related by every equivalence relation which relates its
incompatible polymers**: the polymers related to a given one and the others split the cluster, and
an incompatible pair across the split would be related. -/
theorem IsCluster.rel (h : G.IsCluster Γ) (r : Setoid Q)
    (hr : ∀ q ∈ Γ, ∀ q' ∈ Γ, G.Incompatible q q' → r q q') {q q' : Q} (hq : q ∈ Γ)
    (hq' : q' ∈ Γ) : r q q' := by
  classical
  by_contra hqq'
  obtain ⟨a, ha, b, hb, hab⟩ := h.2 _ _ (Multiset.filter_add_not (r q) Γ)
    (fun h0 ↦ Multiset.notMem_zero q (h0 ▸ Multiset.mem_filter.2 ⟨hq, r.refl' q⟩))
    (fun h0 ↦ Multiset.notMem_zero q' (h0 ▸ Multiset.mem_filter.2 ⟨hq', hqq'⟩))
  obtain ⟨ha, hqa⟩ := Multiset.mem_filter.1 ha
  obtain ⟨hb, hqb⟩ := Multiset.mem_filter.1 hb
  exact hqb (r.trans' hqa (hr a ha b hb hab))

variable {α : Type*} {P : Set α →o Set α →o Prop} {s : Finset α}

/-- **The polymers of a cluster lie in one merge class** ([WL] the remark after
`def:groups-of-step`: an old occurrence belongs to one group): if a map `ι` puts the polymers of
the cluster in `s`, and the merging condition `P` ties the images of any two incompatible polymers
of the cluster (`def:groups-of-step`(v)), the images of all its polymers are related by the least
relation closed under `P` on `s`. -/
theorem IsCluster.mergeSetoid (h : G.IsCluster Γ) (ι : Q → α) (hs : ∀ q ∈ Γ, ι q ∈ s)
    (hP : ∀ q ∈ Γ, ∀ q' ∈ Γ, G.Incompatible q q' → P {ι q} {ι q'}) {q q' : Q} (hq : q ∈ Γ)
    (hq' : q' ∈ Γ) : s.mergeSetoid P (ι q) (ι q') :=
  h.rel ((s.mergeSetoid P).comap ι)
    (fun a ha b hb hab ↦ Finset.mergeSetoid_of_apply_singleton (hs a ha) (hs b hb)
      (hP a ha b hb hab)) hq hq'

/-- **The copies of a cluster lie in one merge class** ([WL] `eq:old-occurrences`,
`def:groups-of-step`, `prop:regrouping`: "the sequences of old occurrences being recorded group by
group"): for copies `ι i` of the cluster, `i ∈ J`, in `s`, if `P` ties the images of any two
incompatible polymers of one copy (`def:groups-of-step`(v)) and the images of one polymer in any
two copies (in [WL] by the arc-set rule: the copies of a group of the step `k` have the same
nonempty intervals), the images of all polymers of all copies are related by the least relation
closed under `P` on `s`. -/
theorem IsCluster.mergeSetoid_of_copies {ι' : Type*} (h : G.IsCluster Γ) (ι : ι' → Q → α)
    {J : Set ι'} (hs : ∀ i ∈ J, ∀ q ∈ Γ, ι i q ∈ s)
    (hP : ∀ i ∈ J, ∀ q ∈ Γ, ∀ q' ∈ Γ, G.Incompatible q q' → P {ι i q} {ι i q'})
    (hcopy : ∀ i ∈ J, ∀ i' ∈ J, ∀ q ∈ Γ, P {ι i q} {ι i' q}) {i i' : ι'} (hi : i ∈ J)
    (hi' : i' ∈ J) {q q' : Q} (hq : q ∈ Γ) (hq' : q' ∈ Γ) : s.mergeSetoid P (ι i q) (ι i' q') :=
  (s.mergeSetoid P).trans'
    (Finset.mergeSetoid_of_apply_singleton (hs i hi q hq) (hs i' hi' q hq)
      (hcopy i hi i' hi' q hq))
    (h.mergeSetoid (ι i') (hs i' hi') (hP i' hi') hq hq')

end HardCoreGas

end CoreLean.WilsonLoop
