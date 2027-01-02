module

public import CoreLean.WilsonLoop.Proof.RunFlatTerm
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun

/-!
# The term of origin of a term of `𝐑 F T ϱ` — [WL] `eq:carried-step`

By [WL] `eq:carried-step` the loop on a term of `ϱ_{n+1} = 𝐑 F_{n+1} T ϱ_n` is formed from the loop
on one term of `ϱ_n`.  This file names the index of that term and describes the terms without
large-field regions by their terms of origin.

## Main definitions

* `Density.stepOptParent`: the term of `ϱ` from which a term of `T ϱ` is made.
* `RunData.nextParent`: the term of `ϱ` from which a term of `𝐑 F T ϱ` is made.
* `RunData.HasFlatFreshTerm`: the fresh term of `F T ϱ` from which a term of `𝐑 F T ϱ` is made is
  without large-field regions.

## Main statements

* `Density.stepOptIndex_castSucc`, `Density.relics_term_stepOpt` and `Density.Z_term_stepOpt_of_le`
  identify the earlier marks, relics and large-field regions with those of the term of origin.
* `Density.Z_subset_Z_term_stepOpt` places its last large-field region inside the new one.
* `RunData.nextFactor_congr`: the factor carried to a term reads the old factors at its term of
  origin only.
* `RunData.noLargeFields_next_iff`: a term of `𝐑 F T ϱ` is without large-field regions exactly when
  the region of large fields of its fresh term lies in the components of the first class.
* `RunData.hasFlatFreshTerm_iff`: the fresh term of such a term is without large-field regions
  exactly when the term of origin is.
* `RunData.noLargeFields_parent_or`: the two kinds of such terms.
* `RunData.eq_of_nextParent_eq`: a term of `ϱ` has at most one child whose fresh term is without
  large-field regions.
* `RunData.eq_of_nextParent_eq'`: a term without large-field regions has at most one child without
  large-field regions.

## The two kinds of terms without large-field regions

Let a term of `𝐑 F T ϱ` be without large-field regions.  Either its term of origin is without
large-field regions; then so is its fresh term, and it is the only such child of its term of origin.
Or its term of origin has large-field regions; then so has its fresh term, and the components of the
first class cover them.  There is no other case, for the operation treats old components only: they
meet the region `Z_h` of an order `h ≤ n`, which the step `n + 1` does not change.

## Implementation notes

In the Core the terms with components of the first class are summed into those with `𝒳₁ = ∅`
(`eq:r-exponentiation`).  The densities of `RunData.next` keep them apart, and so they may have
several terms without large-field regions.

## References

* [WL] `eq:carried-step`, `sec:reference-gas`, `prop:old-regions`.
* Core `def:step-regions`(vi), `def:r-operation`, `thm:r-operation`(i), `eq:r-exponentiation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- The label after the operation is without large-field regions exactly when the region `Z_n` lies
in the components of the first class (Core `def:r-operation`). -/
theorem Label.noLargeFields_rLabel_iff {ℓ : Label C n} (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel ρ hLR).NoLargeFields ↔ ℓ.Z n ⊆ ρ.firstRegion := by
  rw [noLargeFields_iff_Z_eq_empty, rLabel_Z_self, Finset.sdiff_eq_empty_iff_subset]

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The term of `ϱ` from which a term of `T ϱ` is made** (Core `lem:step-term`): the first
component of its index.  Without step data `T ϱ` has no terms. -/
def stepOptParent : {σ : Option (ϱ.StepData c hk)} → (ϱ.stepOpt σ).Index → ϱ.Index
  | none, j => isEmptyElim j
  | some _, j => j.1

@[simp]
theorem stepOptParent_some {σ : ϱ.StepData c hk} (j : (ϱ.stepOpt (some σ)).Index) :
    stepOptParent j = j.1 :=
  rfl

open CubeSystem in
/-- At the orders `j ≤ n` the marks of a term of `F T ϱ` are those of its term of origin (Core,
`def:local-density`). -/
theorem stepOptIndex_castSucc {A : Type} {a₀ : A} {s : StepMarks A a₀}
    {𝔥 : ϱ.Index → C.HistorySlot n hk.le → A} {a : ℝ}
    {σ : Option (ϱ.StepData c hk)} (i : (ϱ.stepOpt σ).Index) (q : C.HistorySlot n hk.le) :
    stepOptIndex s 𝔥 a σ i (HistorySlot.castSucc q) = 𝔥 (stepOptParent i) q := by
  cases σ with
  | none => exact isEmptyElim i
  | some σ => exact i.2.index_castSucc s (𝔥 i.1) q

/-- A step preserves the relics of the term of origin (Core `def:step-regions`,
Supplement `def:matched-terms`(iii)). -/
theorem relics_term_stepOpt {σ : Option (ϱ.StepData c hk)} (i : (ϱ.stepOpt σ).Index) :
    ((ϱ.stepOpt σ).term i).label.relics = (ϱ.term (stepOptParent i)).label.relics := by
  cases σ with
  | none => exact isEmptyElim i
  | some σ => rfl

/-- The new large-field region contains the previous last region (Core `def:step-regions`,
[WL] `lem:matched-decomposition`). -/
theorem Z_subset_Z_term_stepOpt {σ : Option (ϱ.StepData c hk)} (i : (ϱ.stepOpt σ).Index) :
    (ϱ.term (stepOptParent i)).label.Z n ⊆ ((ϱ.stepOpt σ).term i).label.Z (n + 1) := by
  cases σ with
  | none => exact isEmptyElim i
  | some σ => exact Label.Z_subset_step_Z i.2.choice (σ.setting i.1).hLR

/-- The large-field regions at all earlier orders come from the term of origin
(Core `def:step-regions`, [WL] `lem:matched-decomposition`). -/
theorem Z_term_stepOpt_of_le {σ : Option (ϱ.StepData c hk)} (i : (ϱ.stepOpt σ).Index)
    {j : ℕ} (hj : j ≤ n) :
    ((ϱ.stepOpt σ).term i).label.Z j = (ϱ.term (stepOptParent i)).label.Z j := by
  cases σ with
  | none => exact isEmptyElim i
  | some σ => exact Label.step_Z_of_ne i.2.choice (σ.setting i.1).hLR (Nat.lt_succ_of_le hj).ne

/-- The three label identities of a step at the same parent (Core `def:step-regions`). -/
theorem stepOptParent_label {σ : Option (ϱ.StepData c hk)} (i : (ϱ.stepOpt σ).Index) :
    ((ϱ.stepOpt σ).term i).label.relics = (ϱ.term (stepOptParent i)).label.relics ∧
    (ϱ.term (stepOptParent i)).label.Z n ⊆ ((ϱ.stepOpt σ).term i).label.Z (n + 1) ∧
    ∀ j ≤ n, ((ϱ.stepOpt σ).term i).label.Z j = (ϱ.term (stepOptParent i)).label.Z j :=
  ⟨relics_term_stepOpt i, Z_subset_Z_term_stepOpt i, fun _ ↦ Z_term_stepOpt_of_le i⟩

/-- The factor which the step carries to a term reads the old factors at its term of origin. -/
theorem stepOptFactor_congr {W W' : ∀ i, (ϱ.term i).Field → ℂ}
    {σ : Option (ϱ.StepData c hk)} (j : (ϱ.stepOpt σ).Index)
    (h : W (stepOptParent j) = W' (stepOptParent j)) :
    stepOptFactor W σ j = stepOptFactor W' σ j := by
  cases σ with
  | none => exact isEmptyElim j
  | some σ =>
    change W j.1 = W' j.1 at h
    simp only [stepOptFactor, stepFactor, h]
    rfl

/-- A term of `T ϱ` without large-field regions is made from one (Core `def:step-regions`(vi)). -/
theorem noLargeFields_stepOptParent {σ : Option (ϱ.StepData c hk)} (j : (ϱ.stepOpt σ).Index)
    (h : ((ϱ.stepOpt σ).term j).label.NoLargeFields) :
    (ϱ.term (stepOptParent j)).label.NoLargeFields :=
  Label.noLargeFields_iff_Z_eq_empty.2 <| Finset.subset_empty.1 <|
    (Z_subset_Z_term_stepOpt j).trans (h.Z_eq_empty le_rfl).subset

/-- The regions of large fields of the orders `m ≤ n` of a term of `T ϱ` are empty if its term of
origin is without large-field regions: the step does not change them (Core `def:step-regions`). -/
theorem Z_term_stepOpt_eq_empty {σ : Option (ϱ.StepData c hk)} (j : (ϱ.stepOpt σ).Index)
    (h : (ϱ.term (stepOptParent j)).label.NoLargeFields) {m : ℕ} (hm : m ≤ n) :
    ((ϱ.stepOpt σ).term j).label.Z m = ∅ :=
  (Z_term_stepOpt_of_le j hm).trans (h.Z_eq_empty hm)

/-- A term of `ϱ` is the origin of at most one term of `T ϱ` without large-field regions, that of
`(𝕋, ∅, 𝕋)` (Core `def:step-regions`(vi)). -/
theorem eq_of_stepOptParent_eq {σ : Option (ϱ.StepData c hk)} {j j' : (ϱ.stepOpt σ).Index}
    (h : ((ϱ.stepOpt σ).term j).label.NoLargeFields)
    (h' : ((ϱ.stepOpt σ).term j').label.NoLargeFields)
    (hj : stepOptParent j = stepOptParent j') : j = j' := by
  have hi := noLargeFields_stepOptParent j h
  cases σ with
  | none => exact isEmptyElim j
  | some σ =>
    obtain ⟨i, q⟩ := j
    obtain ⟨i', q'⟩ := j'
    obtain rfl : i = i' := hj
    have hq := ((label_term_step_eq_top_iff ϱ σ i q).1 (Label.noLargeFields_iff_eq_top.1 h)).2
    have hq' := ((label_term_step_eq_top_iff ϱ σ i q').1 (Label.noLargeFields_iff_eq_top.1 h')).2
    exact congrArg (Sigma.mk i)
      (((Label.newΛ_eq_univ_iff hi).1 hq).trans ((Label.newΛ_eq_univ_iff hi).1 hq').symm)

end Density

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
  {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le} {a : ℝ}

/-- **The term of origin**: the term of `ϱ` from which a term of `𝐑 F T ϱ` is made, and from whose
factor the factor of the new term is formed ([WL] `eq:carried-step`, `nextFactor_congr`). -/
def nextParent (p : (𝔇.next f hk 𝔥 a).Index) : ϱ.Index :=
  Density.stepOptParent (σ := 𝔇.stepData f hk) p.1.1

/-- The fresh term of `F T ϱ` from which a term of `𝐑 F T ϱ` is made is without large-field regions
(Core `thm:step-density`, `def:r-operation`). -/
def HasFlatFreshTerm (p : (𝔇.next f hk 𝔥 a).Index) : Prop :=
  ((𝔇.fresh f hk a).term p.1.1).label.NoLargeFields

/-- **The carried factor reads the factors of `ϱ` at the term of origin only** ([WL]
`eq:carried-step`). -/
theorem nextFactor_congr {W W' : ∀ i, (ϱ.term i).Field → ℂ} (p : (𝔇.next f hk 𝔥 a).Index)
    (h : W (𝔇.nextParent p) = W' (𝔇.nextParent p)) :
    𝔇.nextFactor f W hk 𝔥 a p = 𝔇.nextFactor f W' hk 𝔥 a p :=
  congrArg ((𝔇.nextData f hk 𝔥 a p.1).rCarried _ _ _ _)
    (Density.stepOptFactor_congr (σ := 𝔇.stepData f hk) p.1.1 h)

/-- **The terms without large-field regions after the operation** (Core `def:r-operation`,
`thm:r-operation`(i)): those for which the region of large fields of the fresh term lies in the
components of the first class. -/
theorem noLargeFields_next_iff (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).label.NoLargeFields ↔
      ((𝔇.fresh f hk a).term p.1.1).label.Z (n + 1) ⊆ p.2.2.choice.firstRegion :=
  Label.noLargeFields_rLabel_iff p.2.2.choice (C.lt_L_mul_R_of_le_L 𝔇.hL (n + 1))

variable {𝔇} in
/-- If the fresh term is without large-field regions, so is the term after the operation. -/
theorem HasFlatFreshTerm.noLargeFields {p : (𝔇.next f hk 𝔥 a).Index}
    (h : 𝔇.HasFlatFreshTerm p) : ((𝔇.next f hk 𝔥 a).term p).label.NoLargeFields :=
  (𝔇.noLargeFields_next_iff p).2
    ((Label.noLargeFields_iff_Z_eq_empty.1 h).subset.trans (Finset.empty_subset _))

variable {𝔇} in
/-- If the fresh term is without large-field regions, so is the term of origin. -/
theorem HasFlatFreshTerm.noLargeFields_nextParent {p : (𝔇.next f hk 𝔥 a).Index}
    (h : 𝔇.HasFlatFreshTerm p) : (ϱ.term (𝔇.nextParent p)).label.NoLargeFields :=
  Density.noLargeFields_stepOptParent (σ := 𝔇.stepData f hk) p.1.1 h

/-- **A term without large-field regions has a fresh term without such regions exactly when its term
of origin is without them** (Core `def:treated-components`, `def:r-operation`).  If the term of
origin is, the fresh term has no small and old component, as such a component meets a region of
large fields of an earlier order.  So no component is of the first class, and the operation has
removed no region. -/
theorem hasFlatFreshTerm_iff (p : (𝔇.next f hk 𝔥 a).Index)
    (hp : ((𝔇.next f hk 𝔥 a).term p).label.NoLargeFields) :
    𝔇.HasFlatFreshTerm p ↔ (ϱ.term (𝔇.nextParent p)).label.NoLargeFields := by
  refine ⟨fun h ↦ h.noLargeFields_nextParent, fun h ↦ ?_⟩
  have hm : (𝔇.op (n + 1)).toOperationParams.oldOrder (n + 1) ≤ n := by
    have := (𝔇.op (n + 1)).toOperationParams.one_le_depth
    unfold OperationParams.oldOrder
    omega
  have hS := Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty
    (Density.Z_term_stepOpt_eq_empty (σ := 𝔇.stepData f hk) p.1.1 h hm)
  have ht : p.2.2.choice.treated = ∅ := Finset.subset_empty.1 <|
    (p.2.2.treated_subset.trans (Density.markedOldComponents_subset p.1.1)).trans hS.subset
  have hf : p.2.2.choice.first = ∅ :=
    Finset.subset_empty.1 (p.2.2.choice.first_subset.trans ht.subset)
  refine Label.noLargeFields_iff_Z_eq_empty.2 <|
    Finset.subset_empty.1 (((𝔇.noLargeFields_next_iff p).1 hp).trans fun x hx ↦ ?_)
  obtain ⟨X, hX, -⟩ := p.2.2.choice.mem_firstRegion.1 hx
  simp [hf] at hX

/-- **The two kinds of terms without large-field regions after the operation** ([WL]
`sec:reference-gas`, `prop:old-regions`; Core `def:r-operation`): either the term of origin and the
fresh term are without large-field regions, or both have such regions, and the components of the
first class cover those of the fresh term. -/
theorem noLargeFields_parent_or (p : (𝔇.next f hk 𝔥 a).Index)
    (hp : ((𝔇.next f hk 𝔥 a).term p).label.NoLargeFields) :
    ((ϱ.term (𝔇.nextParent p)).label.NoLargeFields ∧ 𝔇.HasFlatFreshTerm p) ∨
      (¬ (ϱ.term (𝔇.nextParent p)).label.NoLargeFields ∧ ¬ 𝔇.HasFlatFreshTerm p ∧
        ((𝔇.fresh f hk a).term p.1.1).label.Z (n + 1) ⊆ p.2.2.choice.firstRegion) := by
  by_cases h : 𝔇.HasFlatFreshTerm p
  · exact .inl ⟨h.noLargeFields_nextParent, h⟩
  · exact .inr ⟨fun hi ↦ h ((𝔇.hasFlatFreshTerm_iff p hp).2 hi), h,
      (𝔇.noLargeFields_next_iff p).1 hp⟩

variable {𝔇} in
/-- **A term has at most one child whose fresh term is without large-field regions** (Core
`def:step-regions`(vi), `def:r-operation`): the step takes the index `(𝕋, ∅, 𝕋)`, and the
operation has no component to treat. -/
theorem eq_of_nextParent_eq {p p' : (𝔇.next f hk 𝔥 a).Index}
    (h : 𝔇.HasFlatFreshTerm p) (h' : 𝔇.HasFlatFreshTerm p')
    (hp : 𝔇.nextParent p = 𝔇.nextParent p') : p = p' := by
  have hj : p.1.1 = p'.1.1 := Density.eq_of_stepOptParent_eq (σ := 𝔇.stepData f hk) h h' hp
  obtain ⟨⟨j, hJ⟩, r, ρ⟩ := p
  obtain ⟨⟨j', hJ'⟩, r', ρ'⟩ := p'
  obtain rfl : j = j' := hj
  have hS : 𝔇.recordedOldComponents f hk 𝔥 a j = ∅ :=
    Label.eq_empty_of_subset_smallOldComponents_of_eq_top (Density.markedOldComponents_subset j)
      (Label.noLargeFields_iff_eq_top.1 h)
  have hr : r = r' := funext fun X ↦ absurd X.2 (by simp [hS])
  have hρ : ρ = ρ' := by
    have ht := ρ.treatable_eq.trans hS
    have ht' := ρ'.treatable_eq.trans hS
    exact Label.SmallOldChoice.ext
      ((Label.RChoice.treated_eq_empty ht).trans (Label.RChoice.treated_eq_empty ht').symm)
      ((Label.RChoice.first_eq_empty ht).trans (Label.RChoice.first_eq_empty ht').symm)
  rw [hr, hρ]

variable {𝔇} in
/-- **A term without large-field regions has at most one child without large-field regions** (Core
`def:step-regions`(vi), `def:treated-components`, `def:r-operation`). -/
theorem eq_of_nextParent_eq' {p p' : (𝔇.next f hk 𝔥 a).Index}
    (h : ((𝔇.next f hk 𝔥 a).term p).label.NoLargeFields)
    (h' : ((𝔇.next f hk 𝔥 a).term p').label.NoLargeFields)
    (hi : (ϱ.term (𝔇.nextParent p)).label.NoLargeFields)
    (hp : 𝔇.nextParent p = 𝔇.nextParent p') : p = p' :=
  eq_of_nextParent_eq ((𝔇.hasFlatFreshTerm_iff p h).2 hi)
    ((𝔇.hasFlatFreshTerm_iff p' h').2 (hp ▸ hi)) hp

end RunData

end CoreLean.WilsonLoop
