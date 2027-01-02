module

public import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
public import CoreLean.WilsonLoop.Proof.HistoryKeyedTerms
public import CoreLean.WilsonLoop.Proof.HistoryMarkReading
public import CoreLean.WilsonLoop.Proof.RetainedMarks
import CoreLean.WilsonLoop.Core.UntreatedLineage

/-!
# The retained marks determine the history by descent

The retained marks of a term of a run (`RunData.retainedMarks`) are trivial in the components of
the first class.  So the large fields which their step answers give at an order `j` are those of
the step `j` without the sites which an operation of an order `i ≥ j` has treated in the first
class: the regions of the history by descent (`CubeSystem.descentSites`).

## Main statements

* `Density.stepSites_retainedMark`: an operation removes the sites of its first class from the step
  answers of the retained marks, at every order.
* `RunData.stepSites_retainedMarks_all`: at every order the retained marks of a run give the sites
  of the history by descent. Both sets of sites are empty beyond the last step.
* `StepFrame.Run.descentRegions_Z_eq_stepSites_index`: in a summed run the index gives the
  regions of the ancestors through the last step.
* `TubeSetting.historyKeyOf_factorsThrough_retainedKey`: the label and the retained marks of a term
  determine its label with the births and the history volumes of its components.

## Implementation notes

The identity needs no condition on the orders which the operations read. Beyond the last step,
`RegionHistory.Z` extends the regions by the whole torus, so the comparison of regions uses the
identity only up to the last step.
The factorisation is of keys only.  Nothing is claimed on the integrals of the terms with one
retained key.

## References

[WL] `eq:history-quantities`, `eq:young-old`, Supplement `S-def:matched-terms`(iii),
`S-lem:matched-terms`, `S-prop:ensemble-operation`, Core `thm:r-operation`, `eq:r-exponentiation`,
`lem:operation-gluing`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

open Density CubeSystem

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- Beyond the last step the mark at every site is trivial, hence lies in `Λ`
(Core `def:local-density`, `lem:step-gluing`). -/
theorem CubeSystem.stepSites_eq_empty_of_lt {hn : n ≤ C.k}
    (marks : C.HistorySlot n hn → HistoryMark) {j : ℕ} (hj : n < j) :
    stepSites marks j = ∅ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
  ext x
  simp [markAt_succ_of_le (Nat.le_of_lt_succ hj)]

namespace Density

/-- **An operation removes the sites of its first class from the step answers of the retained
marks**, at every order (Core `eq:r-exponentiation`, `lem:operation-gluing`): in the components of
the first class the retained marks are trivial, and elsewhere the operation does not change the
step answers. -/
theorem stepSites_retainedMark {hn : n ≤ C.k} {ϱ : Density C G n} {m : ϱ.TermMarks hn}
    {P : ROperationParams} {S : ϱ.ComponentSets} {i : ϱ.Index}
    (hS : S i ⊆ (ϱ.term i).label.smallOldComponents P.toOperationParams)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) (j : ℕ) :
    stepSites (ϱ.retainedMark hn m P S i p) j =
      stepSites (m i) j \ p.2.choice.firstRegion := by
  ext x
  rw [mem_sdiff, p.2.choice.mem_firstRegion]
  rcases j with _ | j
  · simp
  rcases lt_or_ge j n with hj | hj
  · let q : C.HistorySlot n hn := ⟨⟨j, hj⟩, (C.s (j + 1) (hj.trans_le hn)).cubeOf x⟩
    have hxq : x ∈ q.sites := CubeGrid.mem_sites_cubeOf x
    have hfirst : (∃ X ∈ p.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X) ↔
        ∃ X ∈ p.2.choice.first, x ∈ (C.pi n hn).unionSites X :=
      exists_congr fun X ↦ and_congr_right fun hX ↦ q.sites_subset_iff_of_mem hxq
        (Label.mem_smallOldComponents.1
          (hS (p.2.treated_subset (p.2.choice.first_subset hX)))).isUnion_r
    by_cases h : ∃ X ∈ p.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X
    · rw [mem_stepSites, markAt_of_mem (q := q) rfl hxq, retainedMark_of_first h]
      exact iff_of_false (by simp [HistoryMark.inΛ, HistoryMark.trivial])
        fun hx ↦ hx.2 (hfirst.1 h)
    · rw [mem_stepSites, mem_stepSites, markAt_of_mem (q := q) rfl hxq,
        markAt_of_mem (q := q) rfl hxq, retainedMark_of_not_first h, inΛ_operationIndex]
      exact (and_iff_left (mt hfirst.2 h)).symm
  · simp [stepSites_eq_empty_of_lt _ (Nat.lt_succ_of_le hj)]

end Density

variable [NeZero N] [CompactSpace G.carrier]

namespace RunData

/-- **The step answers of the retained marks are the regions of the history by descent** (Core, the
proof of `thm:r-operation`(iii), (iv), Supplement `S-def:matched-terms`(iii)): at every order
`j ≤ n`, the large fields of the step `j` without the sites which an operation of an order
`i ∈ [j, n]` has treated in the first class. -/
theorem stepSites_retainedMarks (𝔇 : RunData C G) {ϱ₀ : Density C G 0}
    (f₀ : ∀ j, (ϱ₀.term j).ComponentForm) (a : ℕ → ℝ) (n : ℕ) (hn : n ≤ C.k)
    (i : (𝔇.run f₀ a n hn).Index) {j : ℕ} (hj : j ≤ n) :
    CubeSystem.stepSites (𝔇.retainedMarks f₀ a n hn i) j =
      CubeSystem.descentSites (𝔇.runMarks f₀ a n hn i) j := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Nat.le_zero.1 hj
    rw [stepSites_zero, descentSites_zero]
  | succ n ih =>
    have hk := Nat.le_of_succ_le hn
    let f := 𝔇.runForm f₀ a n hk
    let raw := 𝔇.runMarks f₀ a n hk
    let kept := 𝔇.retainedMarks f₀ a n hk
    let σ := 𝔇.stepData f hn
    let u := stepOptParent (σ := σ) i.1.1
    have hfirst : firstSites (𝔇.runMarks f₀ a (n + 1) hn i) (n + 1) =
        i.2.2.choice.firstRegion := 𝔇.firstSites_nextMarks f raw (a n) i
    have hkept : stepSites (𝔇.retainedMarks f₀ a (n + 1) hn i) j =
        stepSites (𝔇.freshMarks f hn kept (a n) i.1.1) j \ i.2.2.choice.firstRegion :=
      stepSites_retainedMark (Density.markedOldComponents_subset i.1.1) i.2 j
    rw [hkept]
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · -- At an earlier order both families of marks are those of the same term of origin.
      have hraw (q) : 𝔇.runMarks f₀ a (n + 1) hn i (HistorySlot.castSucc q) = raw u q :=
        (𝔇.nextMarks_castSucc f raw (a n) i q).trans (stepOptIndex_castSucc (σ := σ) i.1.1 q)
      rw [descentSites_castSucc hraw hj, hfirst, ← ih hk u hj]
      exact congrArg (· \ _) (stepSites_castSucc (stepOptIndex_castSucc (σ := σ) i.1.1) hj)
    · -- At the order of the step both families have the answers of the step.
      have hraw : stepSites (𝔇.runMarks f₀ a (n + 1) hn i) (n + 1) =
          stepSites (𝔇.freshMarks f hn raw (a n) i.1.1) (n + 1) :=
        stepSites_operationIndex i.2 _
      rw [descentSites, Icc_self, singleton_biUnion, hfirst, hraw]
      exact congrArg (· \ _) ((stepSites_stepOptIndex (𝔤 := kept) σ (a n) i.1.1).trans
        (stepSites_stepOptIndex (𝔤 := raw) σ (a n) i.1.1).symm)

/-- The retained marks give the sites surviving by descent at every order
(Supplement `S-def:matched-terms`(iii), [WL] `eq:history-quantities`). Beyond the last step both
sets of sites are empty. -/
theorem stepSites_retainedMarks_all (𝔇 : RunData C G) {ϱ₀ : Density C G 0}
    (f₀ : ∀ j, (ϱ₀.term j).ComponentForm) (a : ℕ → ℝ) (n : ℕ) (hn : n ≤ C.k)
    (i : (𝔇.run f₀ a n hn).Index) (j : ℕ) :
    CubeSystem.stepSites (𝔇.retainedMarks f₀ a n hn i) j =
      CubeSystem.descentSites (𝔇.runMarks f₀ a n hn i) j := by
  rcases le_or_gt j n with hj | hj
  · exact 𝔇.stepSites_retainedMarks f₀ a n hn i hj
  · simp [descentSites, stepSites_eq_empty_of_lt _ hj]

end RunData

/-- In a summed run the step answers of the index recover every region of the history
by descent ([WL] `eq:history-quantities`), including the predecessors of components
retained in the second class. -/
theorem StepFrame.Run.descentRegions_Z_eq_stepSites_index {Φ : StepFrame C G}
    {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G}
    {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (m : ℕ) (hm : m ≤ n)
    (i : (𝓡.after m hm).density.Index) (j : ℕ) (hj : j ≤ m) :
    (𝓡.genealogy.descentRegions (n := m) ⟨hm, i⟩).Z j = stepSites ((𝓡.after m hm).index i) j := by
  induction m with
  | zero =>
    obtain rfl := Nat.le_zero.1 hj
    exact ((𝓡.genealogy.descentRegions (n := 0) ⟨hm, i⟩).Z_zero).trans stepSites_zero.symm
  | succ m ih =>
    have hO := 𝓡.isOperationOf m hm
    have hS := 𝓡.isStepOf m hm
    -- The representative of an operation has empty first class, so keeps all step answers.
    rw [hO.index_eq i, StepFrame.operationIndex_of_first_eq_empty (hO.first_origin i),
      stepSites_operationIndex]
    let p := (hO.origin i).1
    have hidx := hS.exists_index.choose_spec.2.1 p
    rcases Nat.le_succ_iff.1 hj with hj' | rfl
    · refine (𝓡.genealogy.descentRegions_Z_succ (n := m) ⟨hm, i⟩ hj').trans ?_
      refine (ih (Nat.le_of_succ_le hm) (hS.origin p).1 hj').trans ?_
      rw [hidx]
      refine (stepSites_castSucc (fun q ↦ ?_) hj').symm
      exact (𝓡.after m (Nat.le_of_succ_le hm)).indexing.stepIndex_castSucc
        Density.StepMarks.historyMark (hS.origin p).1 (hS.origin p).2 q
    · refine (𝓡.genealogy.descentRegions_Z_last (n := m + 1) ⟨hm, i⟩).trans ?_
      refine (hO.label_Z_last i).trans ?_
      obtain ⟨_, hl⟩ := hS.exists_label_eq p
      rw [hidx]
      refine Eq.trans ?_ (stepSites_index _ _).symm
      rw [hl, Label.step_Z_succ, Label.StepTermIndex.newΛ_choice]
      rfl

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (n : ℕ) (hn : n ≤ S.k)

/-- The retained marks of a term determine its history by descent
([WL] `eq:history-quantities`). -/
theorem descentRegions_eq_of_retainedMarks_eq {i i' : (S.historyDensity 𝔇 β x n hn).Index}
    (h : 𝔇.retainedMarks (Density.initialForm (S.parameterSystem x).coupling)
        (historyCoeff β x) n hn i =
      𝔇.retainedMarks (Density.initialForm (S.parameterSystem x).coupling)
        (historyCoeff β x) n hn i') :
    S.descentRegions 𝔇 β x n hn i = S.descentRegions 𝔇 β x n hn i' := by
  refine RegionHistory.ext (funext fun j ↦ ?_)
  rcases le_or_gt j n with hj | hj
  · rw [S.descentRegions_Z 𝔇 β x n hn i hj, S.descentRegions_Z 𝔇 β x n hn i' hj]
    exact (𝔇.stepSites_retainedMarks_all _ _ n hn i j).symm.trans
      ((congrArg (stepSites · j) h).trans (𝔇.stepSites_retainedMarks_all _ _ n hn i' j))
  · rw [RegionHistory.Z_of_lt _ _ hj, RegionHistory.Z_of_lt _ _ hj]

/-- **The label and the retained marks of a term determine its history key** ([WL]
`eq:history-quantities`, `eq:young-old`, Supplement `S-def:matched-terms`(iii)): its label with the
birth and the history volume by descent of each surviving component.  This is the relation of keys
which `TermExpansion.IsSummedLoop.coarsen` takes. -/
theorem historyKeyOf_factorsThrough_retainedKey :
    (Density.historyKeyOf (S.historyDensity 𝔇 β x n hn) hn
      (S.descentRegions 𝔇 β x n hn)).FactorsThrough
      (𝔇.retainedKey (Density.initialForm (S.parameterSystem x).coupling)
        (historyCoeff β x) n hn) := by
  intro i i' h
  have hlabel : (S.historyDensity 𝔇 β x n hn).labelOf i =
      (S.historyDensity 𝔇 β x n hn).labelOf i' := Subtype.ext (congrArg Prod.fst h)
  have hregions := S.descentRegions_eq_of_retainedMarks_eq 𝔇 β x n hn (congrArg Prod.snd h)
  exact Subtype.ext (congrArg₂ (Density.historyKey _ hn) hlabel hregions)

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
