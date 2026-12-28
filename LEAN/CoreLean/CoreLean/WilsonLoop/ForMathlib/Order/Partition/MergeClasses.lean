module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Merge classes — the finest partition closed under a merging condition

Let `P A B` be a condition on two sets of a type `α` which is monotone in both
(`P : Set α →o Set α →o Prop`).  On a finite set `s` the *merge classes* are the classes of the
least equivalence relation on `s` in which any two classes `A`, `B` with `P A B` coincide.  The
relation exists and is unique because the equivalence relations with this property are closed
under intersections: the classes of an intersection lie in those of each member, and `P` is
monotone ([WL] `def:groups-of-step`, the remark after it).

For `P A B` "some vertex of `A` is adjacent to some vertex of `B`" in a graph
(`SimpleGraph.adjBetween`), the merge classes are the connected components
(`SimpleGraph.componentsIn_eq_mergeClasses`, in `ForMathlib/Combinatorics/SimpleGraph/`), and the
merge families are the families of components (`SimpleGraph.isComponentFamily_iff_isMergeFamily`),
whose theory is derived from this one.  The groups of a step
of [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:groups-of-step`) are
the merge classes of the constituents of a term for a condition which is not of this pairwise
kind: two classes are merged when their arc sets, which contain arcs added between tied
constituents of each class, share a bond.

The main statement is the bijection between the finite sets and the *merge families*: the merge
classes of `s` are a merge family with union `s`, and a merge family is the set of merge classes of
its union.  A sum over the finite sets is then a sum over the merge families, which is the
combinatorial core of the rearrangement of [WL] `prop:regrouping`; the infinite sums are in
`ForMathlib/Topology/Algebra/InfiniteSum/MergeClasses.lean`.

## Main definitions

* `Finset.IsMergeClosed P s r`: two classes in `s` of the equivalence relation `r` which satisfy
  `P` coincide.
* `Finset.mergeSetoid P s`: the least such relation; `Finset.mergeClasses P s`: its classes in `s`,
  as a `Finpartition s`.
* `Finset.IsMergeConnected P s`: `s` is nonempty and one merge class of itself.
* `Finset.IsMergeFamily P S`: the members of `S` are merge connected, pairwise disjoint, and no two
  of them satisfy `P`.
* `Finset.IsCompatibleMergeFamily P R S`: a merge family whose members are, in addition, pairwise
  `R` inside and across.  For [WL] `prop:regrouping`, `R` is the admissibility of two
  constituents in one term (not the compatibility of their domains), and the compatibility of two
  groups is `R` across together with `¬P` in both orders and disjointness.

## Main statements

* `Finset.isMergeClosed_mergeSetoid`: the least relation is closed.
* `Finset.mergeSetoid_mono`: the least relation grows with the condition and with the set;
  `Finset.mergeSetoid_iff_eq_of_notMem`: off the set it is equality.
* `Finset.mergeSetoid_iff_of_forall_mem`: on a union `t ⊆ s` of merge classes of `s` the merge
  classes of `t` are those of `s`.
* `Finset.parts_mergeClasses_eq_iff`: the merge classes of `s` are `S` iff `S` is a merge family
  with union `s`; `Finset.mergeClassesEquiv`: the bijection between the finite sets and the merge
  families.
* `Finset.parts_mergeClasses_sdiff_sup`: removing merge classes keeps the others.
* `Finset.sum_parts_mergeClasses_univ`, `Finset.sum_parts_mergeClasses`: a finite sum over the
  finite sets by their merge classes is a sum over the merge families.
* `Finset.isCompatibleMergeFamily_iff`, `Finset.compatibleMergeClassesEquiv`: the pairwise `R`
  finite sets correspond to the families of compatible groups;
  `Finset.compatibleMergeClassesEquivOfLocal`: the valid ones to the families of valid groups, for
  a validity local to the groups.

## Implementation notes

* **The condition is bundled** as `P : Set α →o Set α →o Prop`, monotone in both sets, so that
  the monotonicity is not a hypothesis of every statement; it is not required to be symmetric
  ([WL]'s absorption of a member by a class whose arc set contains one of its intervals is not).
* **The relation lives on `α`**: `Finset.mergeSetoid P s` is an equivalence relation on all of
  `α`, of which only the classes in `s` matter (`Finset.mem_of_mergeSetoid`), so that
  `Finpartition.ofSetSetoid` gives the classes.

## References

* [WL] `def:groups-of-step`, `prop:regrouping`.
-/

@[expose] public section

open Finset

namespace Finset

variable {α : Type*} (P : Set α →o Set α →o Prop) (s : Finset α)

/-! ### The least relation closed under a merging condition -/

/-- **An equivalence relation closed under the merging condition `P` on `s`**: two of its classes
in `s` which satisfy `P` coincide. -/
def IsMergeClosed (r : Setoid α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, P {x | x ∈ s ∧ r a x} {x | x ∈ s ∧ r b x} → r a b

/-- **The least equivalence relation closed under `P` on `s`** ([WL] `def:groups-of-step`): the
intersection of all such relations. -/
def mergeSetoid : Setoid α :=
  sInf {r | s.IsMergeClosed P r}

variable {P s} {P' : Set α →o Set α →o Prop} {t : Finset α} {r : Setoid α} {a b : α}

/-- The least relation lies below every closed relation. -/
theorem mergeSetoid_le (h : s.IsMergeClosed P r) : s.mergeSetoid P ≤ r :=
  sInf_le h

/-- Two elements are related by the least relation iff every closed relation relates them. -/
theorem mergeSetoid_iff : s.mergeSetoid P a b ↔ ∀ r, s.IsMergeClosed P r → r a b :=
  Setoid.sInf_iff

/-- **The least relation is closed under `P`**: the classes of the intersection lie in those of
each member, and `P` is monotone. -/
theorem isMergeClosed_mergeSetoid : s.IsMergeClosed P (s.mergeSetoid P) := by
  intro a ha b hb h
  refine mergeSetoid_iff.2 fun r hr ↦ hr a ha b hb ?_
  have hle {c : α} : {x | x ∈ s ∧ s.mergeSetoid P c x} ⊆ {x | x ∈ s ∧ r c x} :=
    fun x hx ↦ ⟨hx.1, Setoid.le_def.1 (mergeSetoid_le hr) hx.2⟩
  exact OrderHom.apply_mono (P.monotone hle) hle h

/-- Two classes in `s` of the least relation which satisfy `P` coincide. -/
theorem mergeSetoid_of_apply (ha : a ∈ s) (hb : b ∈ s)
    (h : P {x | x ∈ s ∧ s.mergeSetoid P a x} {x | x ∈ s ∧ s.mergeSetoid P b x}) :
    s.mergeSetoid P a b :=
  isMergeClosed_mergeSetoid a ha b hb h

/-- **The least relation is equality off `s`, and relates elements of `s` only to elements of
`s`.** -/
theorem eq_or_mem_of_mergeSetoid (h : s.mergeSetoid P a b) : a = b ∨ a ∈ s ∧ b ∈ s := by
  let r : Setoid α :=
    { r x y := x = y ∨ x ∈ s ∧ y ∈ s ∧ s.mergeSetoid P x y
      iseqv := ⟨fun _ ↦ .inl rfl, fun {_ _} ↦ by
          rintro (rfl | ⟨hx, hy, h⟩)
          exacts [.inl rfl, .inr ⟨hy, hx, (s.mergeSetoid P).symm' h⟩],
        fun {_ _ _} ↦ by
          rintro (rfl | ⟨hx, hy, h⟩) (rfl | ⟨hy', hz, h'⟩)
          exacts [.inl rfl, .inr ⟨hy', hz, h'⟩, .inr ⟨hx, hy, h⟩,
            .inr ⟨hx, hz, (s.mergeSetoid P).trans' h h'⟩]⟩ }
  have hr : s.IsMergeClosed P r := by
    intro c hc d hd hP
    refine .inr ⟨hc, hd, mergeSetoid_of_apply hc hd ?_⟩
    have hsub {e : α} (he : e ∈ s) :
        {x | x ∈ s ∧ r e x} ⊆ {x | x ∈ s ∧ s.mergeSetoid P e x} := by
      rintro x ⟨hx, rfl | ⟨-, -, h⟩⟩
      exacts [⟨hx, (s.mergeSetoid P).refl' _⟩, ⟨hx, h⟩]
    exact OrderHom.apply_mono (P.monotone (hsub hc)) (hsub hd) hP
  rcases Setoid.le_def.1 (mergeSetoid_le hr) h with rfl | ⟨ha, hb, -⟩
  exacts [.inl rfl, .inr ⟨ha, hb⟩]

/-- **An element of `s` is related only to elements of `s`.** -/
theorem mem_of_mergeSetoid (ha : a ∈ s) (h : s.mergeSetoid P a b) : b ∈ s :=
  (eq_or_mem_of_mergeSetoid h).elim (· ▸ ha) (·.2)

/-- **Off `s` the least relation is equality.** -/
theorem mergeSetoid_iff_eq_of_notMem (ha : a ∉ s) : s.mergeSetoid P a b ↔ a = b :=
  ⟨fun h ↦ (eq_or_mem_of_mergeSetoid h).resolve_right fun h' ↦ ha h'.1,
    fun h ↦ h ▸ (s.mergeSetoid P).refl' a⟩

/-- **The least relation grows with the set.** -/
theorem mergeSetoid_mono_right (hts : t ⊆ s) : t.mergeSetoid P ≤ s.mergeSetoid P :=
  mergeSetoid_le fun c hc d hd h ↦ by
    have hsub {e : α} :
        {x | x ∈ t ∧ s.mergeSetoid P e x} ⊆ {x | x ∈ s ∧ s.mergeSetoid P e x} :=
      fun x hx ↦ ⟨hts hx.1, hx.2⟩
    exact isMergeClosed_mergeSetoid c (hts hc) d (hts hd)
      (OrderHom.apply_mono (P.monotone hsub) hsub h)

/-- **The least relation grows with the condition.** -/
theorem mergeSetoid_mono_left (h : P ≤ P') : s.mergeSetoid P ≤ s.mergeSetoid P' :=
  mergeSetoid_le fun a ha b hb hP ↦ isMergeClosed_mergeSetoid a ha b hb (h _ _ hP)

/-- The least relation grows with the condition and with the set. -/
theorem mergeSetoid_mono (h : P ≤ P') (hts : t ⊆ s) : t.mergeSetoid P ≤ s.mergeSetoid P' :=
  (mergeSetoid_mono_right hts).trans (mergeSetoid_mono_left h)

/-- **On a union `t ⊆ s` of merge classes of `s`, the merge classes of `t` are those of `s`.** -/
theorem mergeSetoid_iff_of_forall_mem (hts : t ⊆ s)
    (ht : ∀ a ∈ t, ∀ b, s.mergeSetoid P a b → b ∈ t) (ha : a ∈ t) :
    t.mergeSetoid P a b ↔ s.mergeSetoid P a b := by
  have hle : t.mergeSetoid P ≤ s.mergeSetoid P := mergeSetoid_mono_right hts
  refine ⟨fun h ↦ Setoid.le_def.1 hle h, fun h ↦ ?_⟩
  -- the relation of `t` on `t`, and that of `s` off `t`, is closed on `s`
  let r : Setoid α :=
    { r x y := (x ∈ t ↔ y ∈ t) ∧ (x ∈ t → t.mergeSetoid P x y) ∧ (x ∉ t → s.mergeSetoid P x y)
      iseqv := ⟨fun _ ↦ ⟨Iff.rfl, fun _ ↦ (t.mergeSetoid P).refl' _,
          fun _ ↦ (s.mergeSetoid P).refl' _⟩,
        fun {_ _} h ↦ ⟨h.1.symm, fun hy ↦ (t.mergeSetoid P).symm' (h.2.1 (h.1.2 hy)),
          fun hy ↦ (s.mergeSetoid P).symm' (h.2.2 (mt h.1.1 hy))⟩,
        fun {_ _ _} h h' ↦ ⟨h.1.trans h'.1,
          fun hx ↦ (t.mergeSetoid P).trans' (h.2.1 hx) (h'.2.1 (h.1.1 hx)),
          fun hx ↦ (s.mergeSetoid P).trans' (h.2.2 hx) (h'.2.2 (mt h.1.2 hx))⟩⟩ }
  have hr : s.IsMergeClosed P r := by
    intro c hc d hd hP
    -- the classes of `r` lie in those of the relation of `s`
    have hsub {e : α} : {x | x ∈ s ∧ r e x} ⊆ {x | x ∈ s ∧ s.mergeSetoid P e x} := by
      rintro x ⟨hx, hex⟩
      by_cases he : e ∈ t
      exacts [⟨hx, Setoid.le_def.1 hle (hex.2.1 he)⟩, ⟨hx, hex.2.2 he⟩]
    have hcd := mergeSetoid_of_apply hc hd (OrderHom.apply_mono (P.monotone hsub) hsub hP)
    by_cases hct : c ∈ t
    · have hdt := ht c hct d hcd
      -- in `t` the classes of `r` lie in those of the relation of `t`
      have hsub' {e : α} (he : e ∈ t) :
          {x | x ∈ s ∧ r e x} ⊆ {x | x ∈ t ∧ t.mergeSetoid P e x} :=
        fun x hx ↦ ⟨hx.2.1.1 he, hx.2.2.1 he⟩
      exact ⟨iff_of_true hct hdt, fun _ ↦ isMergeClosed_mergeSetoid c hct d hdt
        (OrderHom.apply_mono (P.monotone (hsub' hct)) (hsub' hdt) hP), fun h ↦ absurd hct h⟩
    · have hdt : d ∉ t := fun hdt ↦ hct (ht d hdt c ((s.mergeSetoid P).symm' hcd))
      exact ⟨iff_of_false hct hdt, fun h ↦ absurd h hct, fun _ ↦ hcd⟩
  exact (Setoid.le_def.1 (mergeSetoid_le hr) h).2.1 ha

/-! ### Merge-connected sets and merge families -/

variable (P) in
/-- **A merge-connected set**: a nonempty set which is one merge class of itself. -/
def IsMergeConnected (s : Finset α) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, s.mergeSetoid P a b

variable (P) in
/-- **A merge family**: a family of merge-connected sets which are pairwise disjoint and no two of
which satisfy `P`; equivalently, the merge classes of its union (`parts_mergeClasses_eq_iff`). -/
structure IsMergeFamily (S : Finset (Finset α)) : Prop where
  /-- The members are merge connected. -/
  isMergeConnected : ∀ A ∈ S, A.IsMergeConnected P
  /-- Two members are disjoint and do not satisfy `P`. -/
  pairwise : (S : Set (Finset α)).Pairwise fun A B ↦ Disjoint A B ∧ ¬P A B

/-- A single element is merge connected. -/
theorem isMergeConnected_singleton (a : α) : ({a} : Finset α).IsMergeConnected P :=
  ⟨singleton_nonempty a, fun x hx y hy ↦ by
    rw [mem_singleton.1 hx, mem_singleton.1 hy]⟩

@[simp]
theorem isMergeFamily_empty : IsMergeFamily P ∅ :=
  ⟨by simp, by simp⟩

/-- A subfamily of a merge family is one. -/
theorem IsMergeFamily.subset {S S' : Finset (Finset α)} (h : IsMergeFamily P S) (hS : S' ⊆ S) :
    IsMergeFamily P S' :=
  ⟨fun A hA ↦ h.isMergeConnected A (hS hA), h.pairwise.mono (coe_subset.2 hS)⟩

/-- **Adding a set to a merge family**: a merge-connected set disjoint from the members, with `P`
in neither order. -/
theorem isMergeFamily_insert [DecidableEq α] {A : Finset α} {S : Finset (Finset α)} (hA : A ∉ S) :
    IsMergeFamily P (insert A S) ↔
      A.IsMergeConnected P ∧ (∀ B ∈ S, Disjoint A B ∧ ¬P A B ∧ ¬P B A) ∧ IsMergeFamily P S := by
  constructor
  · intro h
    refine ⟨h.isMergeConnected A (mem_insert_self A S), fun B hB ↦ ?_, h.subset (subset_insert A S)⟩
    have hAB : A ≠ B := fun e ↦ hA (e ▸ hB)
    have h1 := h.pairwise (mem_insert_self A S) (mem_insert_of_mem hB) hAB
    have h2 := h.pairwise (mem_insert_of_mem hB) (mem_insert_self A S) hAB.symm
    exact ⟨h1.1, h1.2, h2.2⟩
  · rintro ⟨hA', hAS, hS⟩
    refine ⟨fun B hB ↦ ?_, ?_⟩
    · rcases mem_insert.1 hB with rfl | hB
      exacts [hA', hS.isMergeConnected B hB]
    · rw [coe_insert, Set.pairwise_insert]
      exact ⟨hS.pairwise, fun B hB _ ↦
        ⟨⟨(hAS B hB).1, (hAS B hB).2.1⟩, (hAS B hB).1.symm, (hAS B hB).2.2⟩⟩

section Compatible

variable {R : α → α → Prop} {S : Finset (Finset α)}

variable (P R) in
/-- **A family of compatible groups** for the merging condition `P` and a relation `R` between the
constituents ([WL] `def:groups-of-step`, `prop:regrouping`): its members are merge connected and
pairwise `R` inside, and two members are disjoint, do not satisfy `P`, and are related by `R`
across.  These are the merge families whose unions are pairwise `R`
(`isCompatibleMergeFamily_iff`).

For [WL], `R` must be the *admissibility of two constituents in one term* (marked polymers
pairwise compatible, members of `𝔅` pairwise compatible as groups of the step `k`), not the
compatibility of their domains: inside a term a marked polymer may meet a member which it does not
touch.  [WL]'s compatibility of two groups is then `R` across, `¬P` in both orders, and
disjointness. -/
structure IsCompatibleMergeFamily (S : Finset (Finset α)) : Prop where
  /-- The members are merge connected. -/
  isMergeConnected : ∀ A ∈ S, A.IsMergeConnected P
  /-- The constituents of a member are pairwise `R`. -/
  pairwise_mem : ∀ A ∈ S, (A : Set α).Pairwise R
  /-- Two members are disjoint, do not satisfy `P`, and are related by `R` across. -/
  pairwise : (S : Set (Finset α)).Pairwise fun A B ↦
    Disjoint A B ∧ ¬P A B ∧ ∀ a ∈ A, ∀ b ∈ B, R a b

/-- A family of compatible groups is a merge family. -/
theorem IsCompatibleMergeFamily.isMergeFamily (h : IsCompatibleMergeFamily P R S) :
    IsMergeFamily P S :=
  ⟨h.isMergeConnected, h.pairwise.imp fun _ _ h ↦ ⟨h.1, h.2.1⟩⟩

end Compatible

/-! ### The merge classes of a finite set -/

variable [DecidableEq α]

open scoped Classical in
variable (P s) in
/-- **The merge classes of a finite set** `s` ([WL] `def:groups-of-step`): the partition of `s`
into the classes of the least equivalence relation closed under `P` on `s`.  The class of
`a ∈ s` is `(s.mergeClasses P).part a`. -/
noncomputable def mergeClasses : Finpartition s :=
  Finpartition.ofSetSetoid (s.mergeSetoid P) s

@[simp]
theorem mem_part_mergeClasses :
    b ∈ (s.mergeClasses P).part a ↔ a ∈ s ∧ b ∈ s ∧ s.mergeSetoid P a b := by
  classical
  exact Finpartition.mem_part_ofSetSetoid_iff_rel s

/-- The class of `a ∈ s` as a set. -/
theorem coe_part_mergeClasses (ha : a ∈ s) :
    ((s.mergeClasses P).part a : Set α) = {x | x ∈ s ∧ s.mergeSetoid P a x} :=
  Set.ext fun _ ↦ by simp [ha]

/-- **The merge classes grow with the set**: the class of `a` in `s` lies in its class in a larger
set `t`. -/
theorem part_mergeClasses_subset_of_subset (hst : s ⊆ t) (a : α) :
    (s.mergeClasses P).part a ⊆ (t.mergeClasses P).part a := fun _ hb ↦ by
  rw [mem_part_mergeClasses] at hb ⊢
  exact ⟨hst hb.1, hst hb.2.1, Setoid.le_def.1 (mergeSetoid_mono_right hst) hb.2.2⟩

/-- **The merge classes grow with the condition.** -/
theorem part_mergeClasses_mono (h : P ≤ P') (a : α) :
    (s.mergeClasses P).part a ⊆ (s.mergeClasses P').part a := fun _ hb ↦ by
  rw [mem_part_mergeClasses] at hb ⊢
  exact ⟨hb.1, hb.2.1, Setoid.le_def.1 (mergeSetoid_mono_left h) hb.2.2⟩

@[simp]
theorem parts_mergeClasses_empty : ((∅ : Finset α).mergeClasses P).parts = ∅ :=
  Finpartition.parts_eq_empty_iff.2 rfl

/-- **Distinct merge classes do not satisfy `P`.** -/
theorem not_apply_of_mem_parts_mergeClasses {A B : Finset α} (hA : A ∈ (s.mergeClasses P).parts)
    (hB : B ∈ (s.mergeClasses P).parts) (h : A ≠ B) : ¬P A B := by
  intro hP
  obtain ⟨a, ha⟩ := (s.mergeClasses P).nonempty_of_mem_parts hA
  obtain ⟨b, hb⟩ := (s.mergeClasses P).nonempty_of_mem_parts hB
  have has := (s.mergeClasses P).le hA ha
  have hbs := (s.mergeClasses P).le hB hb
  rw [← (s.mergeClasses P).part_eq_of_mem hA ha, ← (s.mergeClasses P).part_eq_of_mem hB hb,
    coe_part_mergeClasses has, coe_part_mergeClasses hbs] at hP
  refine h ((s.mergeClasses P).eq_of_mem_parts hA hB ?_ hb)
  rw [← (s.mergeClasses P).part_eq_of_mem hA ha]
  exact mem_part_mergeClasses.2 ⟨has, hbs, mergeSetoid_of_apply has hbs hP⟩

/-- **A merge class is merge connected**: on the class, the relation of the class is that of
`s`. -/
theorem isMergeConnected_of_mem_parts_mergeClasses {A : Finset α}
    (hA : A ∈ (s.mergeClasses P).parts) : A.IsMergeConnected P := by
  refine ⟨(s.mergeClasses P).nonempty_of_mem_parts hA, fun a ha b hb ↦ ?_⟩
  have hAs := (s.mergeClasses P).le hA
  have hpart := (s.mergeClasses P).part_eq_of_mem hA ha
  refine (mergeSetoid_iff_of_forall_mem hAs (fun c hc d hcd ↦ ?_) ha).2 ?_
  · rw [← (s.mergeClasses P).part_eq_of_mem hA hc]
    exact mem_part_mergeClasses.2 ⟨hAs hc, mem_of_mergeSetoid (hAs hc) hcd, hcd⟩
  · exact (mem_part_mergeClasses.1 (hpart ▸ hb : b ∈ (s.mergeClasses P).part a)).2.2

/-! ### The merge classes form a merge family, and conversely -/

/-- **The merge classes of `s` form a merge family.** -/
theorem isMergeFamily_parts_mergeClasses (s : Finset α) :
    IsMergeFamily P (s.mergeClasses P).parts :=
  ⟨fun _ ↦ isMergeConnected_of_mem_parts_mergeClasses, fun _ hA _ hB h ↦
    ⟨(s.mergeClasses P).disjoint hA hB h, not_apply_of_mem_parts_mergeClasses hA hB h⟩⟩

/-- **The merge classes of the union of a merge family are its members.** -/
theorem IsMergeFamily.parts_mergeClasses_sup {S : Finset (Finset α)} (hS : IsMergeFamily P S) :
    ((S.sup id).mergeClasses P).parts = S := by
  set s := S.sup id
  have hmem {A : Finset α} (hA : A ∈ S) : A ⊆ s := le_sup (f := id) hA
  have heq {A B : Finset α} (hA : A ∈ S) (hB : B ∈ S) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) :
      A = B := by
    by_contra h
    exact disjoint_left.1 (hS.pairwise hA hB h).1 hxA hxB
  -- the relation "in one member of `S`" is closed on `s`
  let r : Setoid α :=
    { r x y := x = y ∨ ∃ A ∈ S, x ∈ A ∧ y ∈ A
      iseqv := ⟨fun _ ↦ .inl rfl, fun {_ _} ↦ by
          rintro (rfl | ⟨A, hA, hx, hy⟩)
          exacts [.inl rfl, .inr ⟨A, hA, hy, hx⟩],
        fun {_ _ _} ↦ by
          rintro (rfl | ⟨A, hA, hx, hy⟩) (rfl | ⟨B, hB, hy', hz⟩)
          exacts [.inl rfl, .inr ⟨B, hB, hy', hz⟩, .inr ⟨A, hA, hx, hy⟩,
            .inr ⟨A, hA, hx, heq hA hB hy hy' ▸ hz⟩]⟩ }
  have hcls {A : Finset α} (hA : A ∈ S) {a : α} (ha : a ∈ A) :
      {x | x ∈ s ∧ r a x} ⊆ (A : Set α) := by
    rintro x ⟨-, rfl | ⟨B, hB, haB, hxB⟩⟩
    exacts [ha, heq hB hA haB ha ▸ hxB]
  have hr : s.IsMergeClosed P r := by
    intro a ha b hb hP
    obtain ⟨A, hA, haA⟩ := mem_sup.1 ha
    obtain ⟨B, hB, hbB⟩ := mem_sup.1 hb
    obtain rfl : A = B := by
      by_contra h
      exact (hS.pairwise hA hB h).2 (OrderHom.apply_mono (P.monotone (hcls hA haA))
        (hcls hB hbB) hP)
    exact .inr ⟨A, hA, haA, hbB⟩
  -- each member of `S` is a union of merge classes of `s`, and is one of them
  have hclosed {A : Finset α} (hA : A ∈ S) : ∀ a ∈ A, ∀ b, s.mergeSetoid P a b → b ∈ A := by
    intro a ha b hab
    rcases Setoid.le_def.1 (mergeSetoid_le hr) hab with rfl | ⟨B, hB, haB, hbB⟩
    exacts [ha, heq hB hA haB ha ▸ hbB]
  have hpart {A : Finset α} (hA : A ∈ S) {a : α} (ha : a ∈ A) :
      (s.mergeClasses P).part a = A := by
    ext x
    rw [mem_part_mergeClasses]
    refine ⟨fun h ↦ hclosed hA a ha x h.2.2, fun hx ↦ ⟨hmem hA ha, hmem hA hx, ?_⟩⟩
    exact (mergeSetoid_iff_of_forall_mem (hmem hA) (hclosed hA) ha).1
      ((hS.isMergeConnected A hA).2 a ha x hx)
  ext A
  constructor
  · intro hA
    obtain ⟨a, ha, rfl⟩ := (s.mergeClasses P).part_surjOn hA
    obtain ⟨B, hB, haB⟩ := mem_sup.1 ha
    exact hpart hB haB ▸ hB
  · intro hA
    obtain ⟨a, ha⟩ := (hS.isMergeConnected A hA).1
    exact hpart hA ha ▸ (s.mergeClasses P).part_mem.2 (hmem hA ha)

/-- **The merge classes of `s` are `S` iff `S` is a merge family with union `s`.** -/
theorem parts_mergeClasses_eq_iff {S : Finset (Finset α)} :
    (s.mergeClasses P).parts = S ↔ IsMergeFamily P S ∧ S.sup id = s := by
  constructor
  · rintro rfl
    exact ⟨isMergeFamily_parts_mergeClasses s, (s.mergeClasses P).sup_parts⟩
  · rintro ⟨hS, rfl⟩
    exact hS.parts_mergeClasses_sup

/-- A merge-connected set is its only merge class. -/
theorem IsMergeConnected.parts_mergeClasses (h : s.IsMergeConnected P) :
    (s.mergeClasses P).parts = {s} :=
  parts_mergeClasses_eq_iff.2 ⟨⟨by simpa using h, by simp⟩, sup_singleton⟩

/-- A set is merge connected iff it is its only merge class. -/
theorem isMergeConnected_iff_parts_mergeClasses :
    s.IsMergeConnected P ↔ (s.mergeClasses P).parts = {s} :=
  ⟨IsMergeConnected.parts_mergeClasses, fun h ↦
    isMergeConnected_of_mem_parts_mergeClasses (h ▸ mem_singleton_self s)⟩

variable (P) in
/-- **The bijection between the finite sets and the merge families**: a finite set goes to its
merge classes, a family to its union. -/
@[simps]
noncomputable def mergeClassesEquiv : Finset α ≃ {S : Finset (Finset α) // IsMergeFamily P S} where
  toFun s := ⟨(s.mergeClasses P).parts, isMergeFamily_parts_mergeClasses s⟩
  invFun S := S.1.sup id
  left_inv s := (s.mergeClasses P).sup_parts
  right_inv S := Subtype.ext S.2.parts_mergeClasses_sup

/-- **The merge classes of `s` without some of its merge classes `F` are the merge classes of `s`
which are not in `F`.** -/
theorem parts_mergeClasses_sdiff_sup {F : Finset (Finset α)}
    (hF : F ⊆ (s.mergeClasses P).parts) :
    ((s \ F.sup id).mergeClasses P).parts = (s.mergeClasses P).parts \ F := by
  refine parts_mergeClasses_eq_iff.2
    ⟨(isMergeFamily_parts_mergeClasses s).subset sdiff_subset, ?_⟩
  ext a
  simp only [mem_sup, mem_sdiff, id]
  constructor
  · rintro ⟨C, ⟨hC, hCF⟩, ha⟩
    refine ⟨(s.mergeClasses P).le hC ha, fun ⟨C', hC', ha'⟩ ↦ hCF ?_⟩
    rwa [(s.mergeClasses P).eq_of_mem_parts hC (hF hC') ha ha']
  · rintro ⟨ha, h⟩
    exact ⟨_, ⟨(s.mergeClasses P).part_mem.2 ha,
      fun h' ↦ h ⟨_, h', (s.mergeClasses P).mem_part ha⟩⟩, (s.mergeClasses P).mem_part ha⟩

/-! ### Finite sums over the merge families -/

section Sum

variable [Fintype α] [DecidablePred (IsMergeFamily P)] {M : Type*} [AddCommMonoid M]

variable (P) in
/-- **A sum over the finite sets by their merge classes is a sum over the merge families.** -/
theorem sum_parts_mergeClasses_univ (f : Finset (Finset α) → M) :
    ∑ s : Finset α, f (s.mergeClasses P).parts = ∑ S with IsMergeFamily P S, f S := by
  calc ∑ s : Finset α, f (s.mergeClasses P).parts = ∑ S : {S // IsMergeFamily P S}, f S.1 :=
        (mergeClassesEquiv P).sum_comp fun S ↦ f S.1
    _ = ∑ S with IsMergeFamily P S, f S := (sum_subtype _ (fun S ↦ by simp) f).symm

variable (P) in
/-- **A sum over the finite sets by their merge classes is a sum over the merge families**: for a
family `T` of finite sets, the sum of `f` at the merge classes of the finite sets whose merge
classes belong to `T` is the sum of `f` over the subfamilies of `T` which are merge families. -/
theorem sum_parts_mergeClasses (T : Finset (Finset α)) (f : Finset (Finset α) → M) :
    ∑ s : Finset α with (s.mergeClasses P).parts ⊆ T, f (s.mergeClasses P).parts =
      ∑ S ∈ T.powerset with IsMergeFamily P S, f S := by
  refine sum_nbij' (fun s : Finset α ↦ (s.mergeClasses P).parts)
    (fun S : Finset (Finset α) ↦ S.sup id) (fun s hs ↦ ?_) (fun S hS ↦ ?_)
    (fun s _ ↦ (s.mergeClasses P).sup_parts) (fun S hS ↦ ?_) fun _ _ ↦ rfl
  · simp only [mem_filter, mem_univ, true_and] at hs
    exact mem_filter.2 ⟨mem_powerset.2 hs, isMergeFamily_parts_mergeClasses s⟩
  · simp only [mem_filter, mem_powerset] at hS
    simpa only [mem_filter, mem_univ, true_and, hS.2.parts_mergeClasses_sup] using hS.1
  · exact (mem_filter.1 hS).2.parts_mergeClasses_sup

end Sum

/-! ### Families of pairwise compatible groups -/

section Compatible

variable {R : α → α → Prop} {S : Finset (Finset α)}

/-- **The families of compatible groups are the merge families whose unions are pairwise
`R`.** -/
theorem isCompatibleMergeFamily_iff :
    IsCompatibleMergeFamily P R S ↔
      IsMergeFamily P S ∧ ((S.sup id : Finset α) : Set α).Pairwise R := by
  constructor
  · intro h
    refine ⟨h.isMergeFamily, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨A, hA, haA⟩ := mem_sup.1 ha
    obtain ⟨B, hB, hbB⟩ := mem_sup.1 hb
    obtain rfl | hAB := eq_or_ne A B
    exacts [h.pairwise_mem A hA haA hbB hab, (h.pairwise hA hB hAB).2.2 a haA b hbB]
  · rintro ⟨hS, h⟩
    have hmem {A : Finset α} (hA : A ∈ S) : (A : Set α) ⊆ ((S.sup id : Finset α) : Set α) :=
      coe_subset.2 (le_sup (f := id) hA)
    refine ⟨hS.isMergeConnected, fun A hA ↦ h.mono (hmem hA), fun A hA B hB hAB ↦
      ⟨(hS.pairwise hA hB hAB).1, (hS.pairwise hA hB hAB).2, fun a ha b hb ↦
        h (hmem hA ha) (hmem hB hb) fun hab ↦ ?_⟩⟩
    exact disjoint_left.1 (hS.pairwise hA hB hAB).1 ha (hab ▸ hb)

variable (P R) in
/-- **The bijection between the pairwise `R` finite sets and the families of compatible groups**
([WL] `prop:regrouping`: a term goes to the set of its groups, and a set of pairwise compatible
groups to the union of their data). -/
noncomputable def compatibleMergeClassesEquiv :
    {s : Finset α // (s : Set α).Pairwise R} ≃
      {S : Finset (Finset α) // IsCompatibleMergeFamily P R S} :=
  ((mergeClassesEquiv P).subtypeEquiv fun s ↦ by
      simp [(s.mergeClasses P).sup_parts]).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun S ↦ IsMergeFamily P S)
      fun S ↦ ((S.sup id : Finset α) : Set α).Pairwise R).trans <|
    Equiv.subtypeEquivRight fun _ ↦ isCompatibleMergeFamily_iff.symm

@[simp]
theorem coe_compatibleMergeClassesEquiv_apply (s : {s : Finset α // (s : Set α).Pairwise R}) :
    (compatibleMergeClassesEquiv P R s : Finset (Finset α)) = (s.1.mergeClasses P).parts :=
  rfl

@[simp]
theorem coe_compatibleMergeClassesEquiv_symm_apply
    (S : {S : Finset (Finset α) // IsCompatibleMergeFamily P R S}) :
    ((compatibleMergeClassesEquiv P R).symm S : Finset α) = S.1.sup id :=
  rfl

variable (P R) in
/-- **The bijection on the valid sets, for a validity local to the groups** ([WL]
`prop:regrouping`: the terms are the valid pairwise admissible sets of constituents): if the union
of a family of compatible groups is valid (`V`) iff each group is, the valid pairwise `R` finite
sets correspond to the families of compatible valid groups. -/
noncomputable def compatibleMergeClassesEquivOfLocal (V : Finset α → Prop)
    (hV : ∀ S, IsCompatibleMergeFamily P R S → (V (S.sup id) ↔ ∀ A ∈ S, V A)) :
    {s : Finset α // (s : Set α).Pairwise R ∧ V s} ≃
      {S : Finset (Finset α) // IsCompatibleMergeFamily P R S ∧ ∀ A ∈ S, V A} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun s : Finset α ↦ (s : Set α).Pairwise R)
      V).symm.trans <|
    ((compatibleMergeClassesEquiv P R).subtypeEquiv fun s ↦ by
        rw [← hV _ (compatibleMergeClassesEquiv P R s).2,
          ← coe_compatibleMergeClassesEquiv_symm_apply, Equiv.symm_apply_apply]).trans <|
      Equiv.subtypeSubtypeEquivSubtypeInter (fun S ↦ IsCompatibleMergeFamily P R S)
        fun S ↦ ∀ A ∈ S, V A

variable {V : Finset α → Prop}
  {hV : ∀ S, IsCompatibleMergeFamily P R S → (V (S.sup id) ↔ ∀ A ∈ S, V A)}

@[simp]
theorem coe_compatibleMergeClassesEquivOfLocal_apply
    (s : {s : Finset α // (s : Set α).Pairwise R ∧ V s}) :
    (compatibleMergeClassesEquivOfLocal P R V hV s : Finset (Finset α)) =
      (s.1.mergeClasses P).parts :=
  rfl

@[simp]
theorem coe_compatibleMergeClassesEquivOfLocal_symm_apply
    (S : {S : Finset (Finset α) // IsCompatibleMergeFamily P R S ∧ ∀ A ∈ S, V A}) :
    ((compatibleMergeClassesEquivOfLocal P R V hV).symm S : Finset α) = S.1.sup id :=
  rfl

end Compatible

end Finset
