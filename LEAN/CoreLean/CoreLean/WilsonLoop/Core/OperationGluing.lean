module

public import CoreLean.WilsonLoop.Core.OperationIndex
public import CoreLean.WilsonLoop.Core.RIntegratedMean

/-!
# The density after an operation is indexed by histories and local

`lem:operation-gluing` and `prop:operation-locality` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).

A fresh density `ϱ` of the order `n` whose terms are indexed by histories (`def:local-density`)
gives an indexing of the terms of `𝐑ϱ`: the index of the old term, joined with the marks of the
operation in the components which it may treat (`Label.operationIndex`, `Core/OperationIndex`).

## Main definitions

* `CoreLean.WilsonLoop.Density.HistoryIndexing.IsFresh`: at the order `n` the indices have no marks
  of an operation, and a trivial mark is that of a cube of `Λ_n`.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.ComponentsLocal`: whether the operation may treat a
  small and old component is decided by the marks in it.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.operation`: the indexing of `𝐑ϱ`.

## Main statements

* `HistoryIndexing.operationIndex_eq_of_collar`: the new index on one side of a free collar.
* `HistoryIndexing.glues_operation`: `lem:operation-gluing`, (G₀) for `𝐑ϱ`.
* `HistoryIndexing.labelsLocal_operation`: the clause of (L) on the sets of the labels for `𝐑ϱ`.
* `HistoryIndexing.operation_locality`: the two, with the width `max {3c + 3, 101}` of
  `prop:operation-locality`.
* `HistoryIndexing.isFresh_step`: the density after a step satisfies the hypothesis `IsFresh`.

## Implementation notes

* **The components which the operation may treat.**  They are a set `S t` of small and old
  components for every term `t`, the parameter of `Density.rCoreMeanOn`; in the Core those with the
  condition (iv) of `def:treated-components`.  The gluing asks that the marks in a component decide
  whether it belongs to `S t` (`ComponentsLocal`).  The set of all the small and old components has
  this property (`componentsLocal_smallOldComponents`), and so has the Core's set
  (`componentsLocal_markedOldComponents`, `Core/MarkedOldComponents.lean`).
* **`IsFresh`.**  The Core reads from the marks of the last step that "a trivial mark belongs to a
  cube of `Λ_n`".  An indexing (`HistoryIndexing`) does not say what its marks mean, so this is a
  hypothesis; the indexing of a density after a step has it (`isFresh_step`).
* **The parts of (L) which are missing.**  `prop:operation-locality` is stated for (G₀) and for the
  clause of (L) on the sets of the labels.  The clause on the measures of the components is open
  work: the component form of a term of `𝐑ϱ` exists (`Density.rCoreMeanFormOn`,
  `Core/ConstructionROperation.lean`), but the forms of two terms are not compared here.  The other
  clauses concern the action of the new term and the functions of its relic terms, which
  `thm:r-operation`(ii)–(iv) forms and the terms of `Density.rCoreMeanOn` do not have yet; and the
  condition (L) itself is not complete (`Density.HistoryIndexing.SatisfiesL`).
* **The widths.**  The Core has one number `c` for the width of `ϱ` and that of
  `def:treated-components`(v); `glues_operation` has two.

## References

* Core, `lem:operation-gluing`, `prop:operation-locality`, `def:local-density`, `def:r-operation`,
  `def:treated-components`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The indexing of a fresh density -/

namespace Density

namespace HistoryIndexing

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} {A : Type}
  (I : ϱ.HistoryIndexing hn A) {P : OperationParams}

/-- (G₀) with a width gives (G₀) with every larger width, "a collar of a larger width containing one
of a smaller width" (Core, the proof of `prop:operation-locality`). -/
theorem Glues.mono {I : ϱ.HistoryIndexing hn A} {w w' : ℕ} (h : I.Glues w) (hw : w ≤ w') :
    I.Glues w' := fun t₁ t₂ K ht ↦
  h t₁ t₂ K fun q hq ↦ ht q (hq.trans (unionSites_mono (by convert collar_mono hw K)))

/-- The clause of (L) on the sets of the labels with a width gives it with every larger width. -/
theorem LabelsLocal.mono {I : ϱ.HistoryIndexing hn A} {w w' : ℕ} (h : I.LabelsLocal w)
    (hw : w ≤ w') : I.LabelsLocal w' := fun K t t' ht ↦ by
  have hK : enlargeIter w (enlargeIter (w' - w) K) = enlargeIter w' K := by
    rw [enlargeIter_enlargeIter, Nat.sub_add_cancel hw]
  refine (h (enlargeIter (w' - w) K) t t' (by rwa [hK])).mono (unionSites_mono ?_)
  rw [enlargeIter_enlargeIter]
  exact enlargeIter_mono_left (by omega) K

variable (P) in
/-- **The sets `S t` of components are local**: whether a component which is small and old for two
terms belongs to their sets is decided by the marks of the terms in it.  In the Core the set `S t`
is that of the small and old components with the condition (iv) of `def:treated-components`, which
is read from the marks of the earlier operations (Core, the proof of
`lem:local-density-seeds`(i)).  It has the property (`componentsLocal_markedOldComponents`,
`Core/MarkedOldComponents.lean`), and so has the set of all the small and old components, without
(iv) (`componentsLocal_smallOldComponents`). -/
def ComponentsLocal (S : ϱ.ComponentSets) : Prop :=
  ∀ (t t' : ϱ.Index) (X : Finset (C.pi n hn).Idx), (ϱ.term t).label.IsSmallOld P X →
    (ϱ.term t').label.IsSmallOld P X →
      C.AgreeOn ((C.pi n hn).unionSites X) (I.index t) (I.index t') → (X ∈ S t ↔ X ∈ S t')

/-- The sets of all the small and old components, without the condition (iv) of
`def:treated-components`, are local. -/
theorem componentsLocal_smallOldComponents :
    I.ComponentsLocal P fun t ↦ (ϱ.term t).label.smallOldComponents P := fun _ _ _ h h' _ ↦
  iff_of_true (Label.mem_smallOldComponents.2 h) (Label.mem_smallOldComponents.2 h')

/-- **The indexing of a fresh density** (Core, `def:local-density`, `lem:operation-gluing`), a
density of the order `n` to which no operation of the order `n` has been applied: its marks at the
order `n` are without marks of an operation, and a trivial mark at the order `n` "belongs to a cube
of `Λ_n`". -/
structure IsFresh (m : OperationMarks A I.trivialMark) : Prop where
  plain : ∀ t, m.PlainAt (I.index t)
  subset_Λ : ∀ t (q : C.HistorySlot n hn), (q.1 : ℕ) + 1 = n → I.index t q = I.trivialMark →
    q.sites ⊆ (ϱ.term t).label.Λ n

variable {I} {m : OperationMarks A I.trivialMark} {t t' : ϱ.Index}

section Fresh

variable (hF : I.IsFresh m)

include hF

section Sets

variable {S : ϱ.ComponentSets}
  {p : (ϱ.term t).label.Orientations (S t) × (ϱ.term t).label.SmallOldChoice P (S t)}
  {p' : (ϱ.term t').label.Orientations (S t') × (ϱ.term t').label.SmallOldChoice P (S t')}
  (hS : ∀ t, S t ⊆ (ϱ.term t).label.smallOldComponents P)

include hS

/-- **The sets of two new labels agree in `K^{∼(w-1)}` if the new indices agree on `K^{∼w}`** (Core,
the proof of `prop:operation-locality`). -/
theorem agreeIn_rLabel {w : ℕ} (hL : I.LabelsLocal w) {K : Finset (C.r n hn).Idx}
    (h : ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.r n hn).unionSites (enlargeIter w K) →
      (ϱ.term t).label.operationIndex m (I.index t) p q =
        (ϱ.term t').label.operationIndex m (I.index t') p' q) (hLR : 27 < C.L * C.R n) :
    ((ϱ.term t).label.rLabel p.2.choice hLR).AgreeIn ((ϱ.term t').label.rLabel p'.2.choice hLR)
      ((C.r n hn).unionSites (enlargeIter (w - 1) K)) := by
  have hreg := fun x (hx : x ∈ (C.r n hn).unionSites (enlargeIter (w - 1) K)) ↦
    Label.mem_region_iff_of_operationIndex_eq (hS t) (hS t') (hF.plain t) (hF.plain t')
      fun q hxq ↦ h q ((q.sites_subset_iff_of_mem hxq (isUnion_unionSites _)).2
        (unionSites_mono (enlargeIter_mono_left (Nat.sub_le w 1) K) hx))
  exact (hL K t t' fun q hq ↦ (Label.index_eq_of_operationIndex_eq (hS t) (hS t') (hF.plain t)
    (hF.plain t') (h q hq)).1).rLabel
    (fun x hx ↦ (hreg x hx).1) (fun x hx ↦ (hreg x hx).2) hLR

/-- **Different terms of `𝐑ϱ` have different indices** (Core, `lem:operation-gluing`). -/
theorem eq_of_operationIndex_eq (h : (ϱ.term t).label.operationIndex m (I.index t) p =
      (ϱ.term t').label.operationIndex m (I.index t') p') :
    (⟨t, p⟩ : Σ t, (ϱ.term t).label.Orientations (S t) × (ϱ.term t).label.SmallOldChoice P (S t)) =
      ⟨t', p'⟩ := by
  obtain rfl : t = t' := I.injective_index (funext fun q ↦ (Label.index_eq_of_operationIndex_eq
    (hS t) (hS t') (hF.plain t) (hF.plain t') (congrFun h q)).1)
  exact congrArg _ (Label.eq_of_operationIndex_eq (hS t) (hF.plain t) h)

end Sets

/-- The region `Z_n` has no cube in a collar at whose pairs the index is trivial. -/
theorem freeCollar {K : Finset (C.r n hn).Idx} {w : ℕ}
    (h : ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.r n hn).unionSites (enlargeIter w K \ shrink w K) →
      I.index t q = I.trivialMark) : (ϱ.term t).label.FreeCollar K w := fun c hc hcK ↦ by
  have hx := (Label.mem_largeCubes _).1 hc (centre_mem_sites c)
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp at hx
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn h1 ((C.pi n hn).centre c)
  refine mem_compl.1 hx (hF.subset_Λ t q hq (h q ?_) hxq)
  rw [q.sites_subset_iff_of_mem hxq (isUnion_unionSites _), mem_unionSites,
    cubeOf_centre_eq_parent (C.pi_side_dvd_r hn)]
  exact hcK

end Fresh

/-! ### The indexing of the density after an operation -/

section Operation

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams}
  {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
  (𝔱 : TransportRule G C.toScales) {S : ϱ.ComponentSets}
  (hS : ∀ t, S t ⊆ (ϱ.term t).label.smallOldComponents P.toOperationParams) (hF : I.IsFresh m)

/-- **The indexing of the density after an operation** (Core, `lem:operation-gluing`): the index of
a term of `𝐑ϱ` is the index of the term of `ϱ` with the marks of the operation, which may treat the
small and old components in the sets `S t`. -/
def operation : (rCoreMeanOn D S hL 𝔫 s c 𝔱).HistoryIndexing hn A where
  trivialMark := I.trivialMark
  index p := (ϱ.term p.1).label.operationIndex m (I.index p.1) p.2
  injective_index := by
    rintro ⟨⟨t, ht⟩, p⟩ ⟨⟨t', ht'⟩, p'⟩ h
    cases eq_of_operationIndex_eq hF hS h
    rfl

@[simp]
theorem trivialMark_operation : (operation D hL 𝔫 s c 𝔱 hS hF).trivialMark = I.trivialMark := rfl

theorem index_operation (i : J)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    (operation D hL 𝔫 s c 𝔱 hS hF).index ⟨i, p⟩ =
      (ϱ.term i).label.operationIndex m (I.index i) p := rfl

omit [CompactSpace G.carrier] [NeZero N] in
include hS hF in
/-- **The index after an operation is determined on one side of a free collar** (Core, the proof of
`lem:operation-gluing`): if the index of `t` is that of `t₁` in `K`, and both are trivial on a
collar of `w'` layers about the boundary of `K`, then in `K` the small and old components of `t` are
those of `t₁`, the operation may treat the same of them, and with the same answers the index of the
new term of `t` is that of the new term of `t₁`. -/
theorem operationIndex_eq_of_collar (hloc : I.ComponentsLocal P.toOperationParams S) {w w' : ℕ}
    (hL' : I.LabelsLocal w) (hw : w ≤ w') (hc : 3 * P.width + 3 ≤ w')
    {K : Finset (C.r n hn).Idx} {t₁ : ϱ.Index}
    (hin : ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.r n hn).unionSites K →
      I.index t q = I.index t₁ q)
    (hcol : ∀ q : C.HistorySlot n hn,
      q.sites ⊆ (C.r n hn).unionSites (enlargeIter w' K \ shrink w' K) →
        I.index t q = I.trivialMark ∧ I.index t₁ q = I.trivialMark)
    {p : (ϱ.term t).label.Orientations (S t) ×
      (ϱ.term t).label.SmallOldChoice P.toOperationParams (S t)}
    {p₁ : (ϱ.term t₁).label.Orientations (S t₁) ×
      (ϱ.term t₁).label.SmallOldChoice P.toOperationParams (S t₁)}
    (hp : ∀ X ∈ S t, ∀ x ∈ (C.pi n hn).unionSites X, x ∈ (C.r n hn).unionSites K →
      (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K →
        Label.operationAnswers p X = Label.operationAnswers p₁ X)
    {q : C.HistorySlot n hn} (hq : q.sites ⊆ (C.r n hn).unionSites K) :
    (ϱ.term t).label.operationIndex m (I.index t) p q =
      (ϱ.term t₁).label.operationIndex m (I.index t₁) p₁ q := by
  -- the labels agree in `K`, so the small and old components which meet `K` are the same
  have hag : (ϱ.term t).label.AgreeIn (ϱ.term t₁).label ((C.r n hn).unionSites K) :=
    hL'.agreeIn hin fun q hq ↦ hcol q (hq.trans (unionSites_mono
      (sdiff_subset_sdiff (enlargeIter_mono_left hw K) (shrink_subset _ _))))
  have hf := freeCollar hF fun q hq ↦ (hcol q hq).1
  have hf₁ := freeCollar hF fun q hq ↦ (hcol q hq).2
  have hs : ∀ X x, x ∈ (C.pi n hn).unionSites X → x ∈ (C.r n hn).unionSites K →
      ((ϱ.term t).label.IsSmallOld P.toOperationParams X ↔
        (ϱ.term t₁).label.IsSmallOld P.toOperationParams X) := fun X x hx hxK ↦
    hag.isSmallOld_iff_of_freeCollar hf hf₁ hc hx hxK
  -- each lies in `K`, where the marks are the same
  have hXK : ∀ X x, (ϱ.term t).label.IsSmallOld P.toOperationParams X →
      x ∈ (C.pi n hn).unionSites X → x ∈ (C.r n hn).unionSites K →
        (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K := fun X x hX hx hxK ↦
    (unionSites_subset_cover (C.pi_side_dvd_r hn) X).trans (unionSites_mono
      ((hf.cover_subset_shrink (by omega) hX.mem_largeComponents hx hxK).trans
        (shrink_subset _ _)))
  obtain ⟨x, hx⟩ := q.sites_nonempty
  refine Label.operationIndex_congr (hS _) (hS _) (hin q hq) (fun X hqX ↦ ?_) fun X hX hqX ↦
    hp X hX x (hqX hx) (hq hx)
      (hXK X x (Label.mem_smallOldComponents.1 (hS t hX)) (hqX hx) (hq hx))
  have hsX := hs X x (hqX hx) (hq hx)
  by_cases hX : (ϱ.term t).label.IsSmallOld P.toOperationParams X
  · exact hloc t t₁ X hX (hsX.1 hX) fun q' hq' ↦
      hin q' ((Set.mem_ofPred.1 hq').trans (hXK X x hX (hqX hx) (hq hx)))
  · exact iff_of_false (fun h ↦ hX (Label.mem_smallOldComponents.1 (hS _ h))) fun h ↦
      hX (hsX.2 (Label.mem_smallOldComponents.1 (hS _ h)))

/-- **`lem:operation-gluing`** (Core): if (G₀) and the clause of (L) on the sets of the labels hold
for a fresh density with the width `w`, then (G₀) holds for `𝐑ϱ` with every width `w' ≥ w` with
`w' ≥ 3c + 3`, for the width `c` of `def:treated-components`(v), if the marks in a small and old
component decide whether the operation may treat it.  The Core has `w = c`. -/
theorem glues_operation (hloc : I.ComponentsLocal P.toOperationParams S) (hJ : ∀ i, i ∈ J)
    {w w' : ℕ} (hG : I.Glues w) (hL' : I.LabelsLocal w) (hw : w ≤ w')
    (hc : 3 * P.width + 3 ≤ w') : (operation D hL 𝔫 s c 𝔱 hS hF).Glues w' := by
  classical
  rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ K htriv
  simp only [index_operation, trivialMark_operation] at htriv ⊢
  have hold : ∀ q : C.HistorySlot n hn,
      q.sites ⊆ (C.r n hn).unionSites (enlargeIter w' K \ shrink w' K) →
        I.index i₁.1 q = I.trivialMark ∧ I.index i₂.1 q = I.trivialMark := fun q hq ↦ by
    obtain ⟨h₁, h₂⟩ := htriv q (by convert hq)
    exact ⟨Label.index_eq_of_operationIndex_eq_trivial (hS _) (hF.plain _) h₁,
      Label.index_eq_of_operationIndex_eq_trivial (hS _) (hF.plain _) h₂⟩
  -- the term of `ϱ` with the glued index
  obtain ⟨t, ht⟩ := hG i₁.1 i₂.1 K fun q hq ↦
    hold q (hq.trans (unionSites_mono (by convert collar_mono hw K)))
  have ht₁ : ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.r n hn).unionSites K →
      I.index t q = I.index i₁.1 q := fun q hq ↦ by rw [ht]; exact ite_eq_left hq
  have ht₂ : ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.r n hn).unionSites Kᶜ →
      I.index t q = I.index i₂.1 q := fun q hq ↦ by
    rw [ht]
    exact ite_eq_right ((sites_subset_unionSites_compl_iff q.side_dvd).1 hq)
  have ht₀ : ∀ q : C.HistorySlot n hn,
      q.sites ⊆ (C.r n hn).unionSites (enlargeIter w' K \ shrink w' K) →
        I.index t q = I.trivialMark := fun q hq ↦ by
    rw [ht]
    dsimp only
    split_ifs
    exacts [(hold q hq).1, (hold q hq).2]
  -- the choice with the answers of the first in `K` and of the second outside
  obtain ⟨p, hp⟩ := Label.exists_operationAnswers_eq (hS t)
    (fun X ↦ (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K) p₁ p₂
  refine ⟨⟨⟨t, hJ t⟩, p⟩, funext fun q ↦ ?_⟩
  by_cases hq : q.sites ⊆ (C.r n hn).unionSites K
  · rw [ite_eq_left hq]
    exact operationIndex_eq_of_collar hS hF hloc hL' hw hc ht₁
      (fun q hq ↦ ⟨ht₀ q hq, (hold q hq).1⟩)
      (fun X hX _ _ _ hXK ↦ (hp X hX).trans (ite_eq_left hXK)) hq
  · rw [ite_eq_right hq]
    refine operationIndex_eq_of_collar hS hF hloc hL' hw hc ht₂ (fun q hq ↦ ?_)
      (fun X hX x hx hxK _ ↦ (hp X hX).trans (ite_eq_right fun h ↦ ?_))
      ((sites_subset_unionSites_compl_iff q.side_dvd).2 hq)
    · rw [collar_compl w' K] at hq
      exact ⟨ht₀ q hq, (hold q hq).2⟩
    · rw [unionSites_compl, mem_compl] at hxK
      exact hxK (h hx)

omit hS in
/-- The label of a term of `𝐑ϱ` is the new label of the operation. -/
theorem label_term_rCoreMeanOn (i : J)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, p⟩).label =
      (ϱ.term i).label.rLabel p.2.choice (C.lt_L_mul_R_of_le_L hL n) := rfl

/-- **The sets of the labels after an operation are local** (Core, `prop:operation-locality`, the
clause of the condition (L) on the sets of the labels): if the clause holds for a fresh density with
the width `w`, it holds for `𝐑ϱ` with the same width, "the cubes of these components … are given
by the marks of the operation there". -/
theorem labelsLocal_operation {w : ℕ} (hL' : I.LabelsLocal w) :
    (operation D hL 𝔫 s c 𝔱 hS hF).LabelsLocal w := by
  rintro K ⟨i, p⟩ ⟨i', p'⟩ h
  rw [label_term_rCoreMeanOn, label_term_rCoreMeanOn]
  exact agreeIn_rLabel hF hS hL' (fun q hq ↦ h (Set.mem_ofPred.2 hq)) _

/-- **`prop:operation-locality`** (Core), for the condition (G₀) and the clause of the condition (L)
on the sets of the labels: if they hold for a fresh density `ϱ` with the width `c` of
`def:treated-components`(v), and if the marks in a small and old component decide whether the
operation may treat it, they hold for `𝐑ϱ`, indexed as in `lem:operation-gluing`, with the
width `max {3c + 3, 101}`. -/
theorem operation_locality (hloc : I.ComponentsLocal P.toOperationParams S) (hJ : ∀ i, i ∈ J)
    (hG : I.Glues P.width) (hL' : I.LabelsLocal P.width) :
    (operation D hL 𝔫 s c 𝔱 hS hF).Glues (operationWidth P.width) ∧
      (operation D hL 𝔫 s c 𝔱 hS hF).LabelsLocal (operationWidth P.width) :=
  have hw : P.width ≤ operationWidth P.width := by rw [operationWidth]; omega
  ⟨glues_operation D hL 𝔫 s c 𝔱 hS hF hloc hJ hG hL' hw (le_max_left _ _),
    (labelsLocal_operation D hL 𝔫 s c 𝔱 hS hF hL').mono hw⟩

end Operation

/-! ### The density after a step is fresh -/

/-- **The density after a step is indexed as a fresh density** (Core, `def:local-density`: the
trivial mark is that of a cube which lies in `Λ_i`), if the marks of the step are without marks of
an operation. -/
theorem isFresh_step [CompactSpace G.carrier] [NeZero N] {hk : n < C.k}
    (I : ϱ.HistoryIndexing hk.le A) (m : StepMarks A I.trivialMark)
    (m' : OperationMarks A I.trivialMark) (hm : ∀ b, m.mark b ∈ m'.plain) {c : DensityConstants C G}
    (σ : ϱ.StepData c hk) : (I.step m σ).IsFresh m' where
  plain := by
    rintro ⟨t, p⟩ ⟨i, b⟩ hq
    obtain rfl : i = Fin.last n := Fin.ext (Nat.succ_injective hq)
    exact (congrArg (· ∈ m'.plain) (I.stepIndex_last m t p b)).mpr (hm _)
  subset_Λ := by
    rintro ⟨t, p⟩ ⟨i, b⟩ hq h
    obtain rfl : i = Fin.last n := Fin.ext (Nat.succ_injective hq)
    have h := m.mark.injective ((I.stepIndex_last m t p b).symm.trans
      (h.trans m.mark_trivial.symm))
    have hΛ : parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ p.newΛ := by
      simpa using (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [label_term_step, Label.step_Λ_succ]
    exact (sites_subset_unionSites_iff (C.s_side_dvd_r hk)).2 (by simpa using hΛ)

end HistoryIndexing

end Density

end WilsonLoop

end CoreLean
