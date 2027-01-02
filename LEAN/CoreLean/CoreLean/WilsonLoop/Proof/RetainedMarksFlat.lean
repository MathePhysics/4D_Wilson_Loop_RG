module

public import CoreLean.WilsonLoop.Proof.FlatFieldBackground
public import CoreLean.WilsonLoop.Proof.RetainedMarks
import CoreLean.WilsonLoop.Core.StepTrivialOn

/-!
# The retained key and the background of flat terms

## Main statements

* `RunData.retainedMarks_eq_trivial_of_not_subset` locates the nontrivial retained marks in
  the last region of large fields.
* `RunData.retainedKey_eq_of_label_eq_top` gives one key for all flat terms of a run.
* `ParameterConstants.ChainRunSetting.backgroundField_flatField_eq_of_flatIndex` gives one
  background for all flat terms of a chain run over a fixed block field.

## Implementation notes

The key uses the marks after summing over the components of the first class. A step enlarges
the last large-field region. The operation removes whole components from it and erases every
mark in those components, including marks of earlier orders. This proves the analogue of
`StepFrame.IsConstructed.index_eq` for the retained marks without identifying the terms of
the run with those of the indexed density.

## References

* Core `def:local-density`, `def:step-regions`, `thm:r-operation`(iii), (iv), `thm:inductive`(ii).
* Supplement `prop:ensemble-operation`(ii), [WL] `eq:flat-value-ratio`.
-/

public section

namespace CoreLean.WilsonLoop

open Cubes

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-- The nontrivial marks after a step lie in its last large-field region, provided the old
marks lie in the preceding one (Core `def:local-density`, `def:step-regions`(iv)–(vi)). -/
theorem Label.StepTermIndex.index_eq_trivial_of_not_subset {hk : n < C.k} {ℓ : Label C n}
    {A : Type} {a₀ : A} (p : ℓ.StepTermIndex hk) (s : Density.StepMarks A a₀)
    {m : C.HistorySlot n hk.le → A}
    (hm : ∀ q : C.HistorySlot n hk.le, ¬ q.sites ⊆ ℓ.Z n → m q = a₀)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (q : C.HistorySlot (n + 1) hk)
    (hq : ¬ q.sites ⊆ (ℓ.step p.choice hLR).Z (n + 1)) :
    p.index s m q = a₀ := by
  revert q
  refine CubeSystem.HistorySlot.forall_succ_iff.2 ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · rw [p.index_castSucc]
    exact hm q fun h ↦ hq (h.trans (Label.Z_subset_step_Z p.choice hLR))
  · obtain ⟨x, hx, hxZ⟩ := Finset.not_subset.1 hb
    change x ∈ (C.s (n + 1) hk).sites b at hx
    have hxΛ := not_not.mp (mt (Label.mem_step_Z p.choice hLR).2 hxZ)
    rw [p.newΛ_choice, CubeGrid.mem_unionSites, ← CubeGrid.parent_cubeOf (C.s_side_dvd_r hk),
      CubeGrid.mem_sites.1 hx] at hxΛ
    rw [p.index_last, p.answers_eq_trivial_of_mem_newΛ hxΛ, s.mark_trivial]

namespace Density

/-- The step with optional data preserves the support of nontrivial marks in the last region
of large fields (Core `def:step-regions`, `def:local-density`). -/
theorem stepOptIndex_eq_trivial_of_not_subset [CompactSpace G.carrier] [NeZero N]
    {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}
    {A : Type} {a₀ : A} (s : StepMarks A a₀) {m : ϱ.Index → C.HistorySlot n hk.le → A}
    (hm : ∀ i (q : C.HistorySlot n hk.le), ¬ q.sites ⊆ (ϱ.term i).label.Z n → m i q = a₀)
    (a : ℝ) (σ : Option (ϱ.StepData c hk)) (i : ((ϱ.stepOpt σ).mulFactor a).Index)
    (q : C.HistorySlot (n + 1) hk)
    (hq : ¬ q.sites ⊆ (((ϱ.stepOpt σ).mulFactor a).term i).label.Z (n + 1)) :
    stepOptIndex s m a σ i q = a₀ := by
  cases σ with
  | none => exact i.elim
  | some σ => exact i.2.index_eq_trivial_of_not_subset s (hm i.1) (σ.setting i.1).hLR q hq

/-- The operation keeps nontrivial retained marks only in the remaining large-field region
(Core `thm:r-operation`(iii), (iv)). The eligible components are small and old, and the incoming
marks of the term are trivial off its large-field region. -/
theorem retainedMark_eq_trivial_of_not_subset {hn : n ≤ C.k} {ϱ : Density C G n}
    {m : ϱ.TermMarks hn} {P : ROperationParams} {S : ϱ.ComponentSets} {i : ϱ.Index}
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i))
    (hS : S i ⊆ (ϱ.term i).label.smallOldComponents P.toOperationParams)
    (hm : ∀ q : C.HistorySlot n hn, ¬ q.sites ⊆ (ϱ.term i).label.Z n → m i q = .trivial)
    (hLR : 27 < C.L * C.R n) (q : C.HistorySlot n hn)
    (hq : ¬ q.sites ⊆ ((ϱ.term i).label.rLabel p.2.choice hLR).Z n) :
    ϱ.retainedMark hn m P S i p q = .trivial := by
  by_cases hf : ∃ X ∈ p.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X
  · exact retainedMark_of_first hf
  have hqZ : ¬ q.sites ⊆ (ϱ.term i).label.Z n := by
    intro h
    apply hq
    rw [Label.rLabel_Z_self]
    intro x hx
    refine Finset.mem_sdiff.2 ⟨h hx, fun hx' ↦ ?_⟩
    obtain ⟨X, hX, hxX⟩ := p.2.choice.mem_firstRegion.1 hx'
    have hsmall := p.2.treatsSmallOld X (p.2.choice.first_subset hX)
    exact hf ⟨X, hX, (q.sites_subset_iff_of_mem hx hsmall.isUnion_r).2 hxX⟩
  rw [retainedMark_of_not_first hf, Label.operationIndex_of_forall_not]
  · exact hm q hqZ
  · intro X hX _ h
    exact hqZ (h.trans (Label.mem_smallOldComponents.1 (hS hX)).unionSites_subset_Z)

end Density

variable [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable (𝔇 : RunData C G)

/-- A step followed by the operation preserves the support of the retained marks
(Core `thm:inductive`(ii), proof of `thm:r-operation`(iii), (iv)). The raw marks select the
components eligible for treatment. Only the retained marks need a support hypothesis. -/
theorem nextRetainedMarks_eq_trivial_of_not_subset {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k} {raw kept : ϱ.TermMarks hk.le}
    (hm : ∀ i (q : C.HistorySlot n hk.le), ¬ q.sites ⊆ (ϱ.term i).label.Z n → kept i q = .trivial)
    (a : ℝ) (j : (𝔇.next f hk raw a).Index) (q : C.HistorySlot (n + 1) hk)
    (hq : ¬ q.sites ⊆ ((𝔇.next f hk raw a).term j).label.Z (n + 1)) :
    𝔇.nextRetainedMarks f hk raw kept a j q = .trivial := by
  obtain ⟨i, r, ρ⟩ := j
  erw [nextRetainedMarks_mk]
  exact Density.retainedMark_eq_trivial_of_not_subset (r, ρ)
    (Density.markedOldComponents_subset i.1)
    (Density.stepOptIndex_eq_trivial_of_not_subset .historyMark hm a (𝔇.stepData f hk) i.1)
    (C.lt_L_mul_R_of_le_L 𝔇.hL (n + 1)) q hq

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- A slot whose cube is not contained in the last large-field region carries the trivial
retained mark (Core `thm:inductive`(ii), proof of `thm:r-operation`(iii), (iv)). -/
theorem retainedMarks_eq_trivial_of_not_subset (n : ℕ) (h : n ≤ C.k)
    (i : (𝔇.run f₀ a n h).Index) (q : C.HistorySlot n h)
    (hq : ¬ q.sites ⊆ ((𝔇.run f₀ a n h).term i).label.Z n) :
    𝔇.retainedMarks f₀ a n h i q = .trivial := by
  induction n with
  | zero => exact q.1.elim0
  | succ n ih =>
    rw [retainedMarks_succ]
    exact 𝔇.nextRetainedMarks_eq_trivial_of_not_subset (ih (Nat.le_of_succ_le h)) (a n) i q hq

/-- All retained marks of a term with the top label are trivial (Core `def:local-density`,
`thm:inductive`(ii)). -/
theorem retainedMarks_eq_trivial_of_label_eq_top (n : ℕ) (h : n ≤ C.k)
    (i : (𝔇.run f₀ a n h).Index) (hi : ((𝔇.run f₀ a n h).term i).label = Label.top C n h) :
    𝔇.retainedMarks f₀ a n h i = fun _ ↦ .trivial :=
  funext fun q ↦ 𝔇.retainedMarks_eq_trivial_of_not_subset f₀ a n h i q fun hq ↦ by
    rw [Label.Z_eq_empty_of_eq_top hi] at hq
    exact (q.sites_nonempty.mono hq).ne_empty rfl

/-- All terms without large fields have the same retained key (Supplement
`prop:ensemble-operation`(ii), [WL] `eq:flat-value-ratio`). -/
theorem retainedKey_eq_of_label_eq_top (n : ℕ) (h : n ≤ C.k) {i j : (𝔇.run f₀ a n h).Index}
    (hi : ((𝔇.run f₀ a n h).term i).label = Label.top C n h)
    (hj : ((𝔇.run f₀ a n h).term j).label = Label.top C n h) :
    𝔇.retainedKey f₀ a n h i = 𝔇.retainedKey f₀ a n h j :=
  Prod.ext (hi.trans hj.symm) ((𝔇.retainedMarks_eq_trivial_of_label_eq_top f₀ a n h i hi).trans
    (𝔇.retainedMarks_eq_trivial_of_label_eq_top f₀ a n h j hj).symm)

end RunData

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  (Z : PC.ChainRunSetting G P eMc O Hc) (n : ℕ) (hn : n ≤ Z.k)

/-- Over any fixed block field, two flat terms have the same background at every order
(Supplement `prop:ensemble-operation`(ii), [WL] `eq:flat-value-ratio`). -/
theorem backgroundField_flatField_eq_of_flatIndex
    (i j : (Z.density n hn).FlatIndex hn)
    (V : GField G (Z.setting.cubeSystem.cellNum n)) :
    ((Z.density n hn).term i).backgroundField ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
      ((Z.density n hn).term j).backgroundField ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V) := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · rw [backgroundField_flatField_zero, backgroundField_flatField_zero]
  · rw [backgroundField_flatField_eq h1, backgroundField_flatField_eq h1, i.2, j.2]

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
