module

public import CoreLean.WilsonLoop.Proof.CoreRunMatchedTerms
public import CoreLean.WilsonLoop.Proof.CoreRunPairPresentation
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun

/-!
# Partners of the members of a history key in the other Core run

Two history keys which agree under the shift of the runs have their members in two Core runs. This
file shows that every member of run B with a trivial extra step has a partner among the members of
run A, and that every member of run A has a partner among those of run B. If all members of run B
have a trivial extra step, every shared choice has a term in both runs, so no mass of the pair is
without a partner.

## Main statements

* `TubeSetting.IsShift.operationsAgreeShifted`: the operations of the two runs act by the same
  rules, for run data of the two tubes.
* `HistoryRun.agreeShifted_descentRegions`: the histories by descent of matched terms agree.
* `TubeSetting.IsShift.exists_historyMembers_left`,
  `TubeSetting.IsShift.exists_historyMembers_right`: the partners of a member.
* `TubeSetting.IsShift.exists_sharedChoice_eq_some`: a member of run B with a trivial extra step
  shares a choice with a member of run A.
* `TubeSetting.IsShift.SharedChoice.exists_left_right_eq_some`: if the extra step is trivial at all
  members of run B, every choice has a member in each run.

## Implementation notes

The triviality of the extra step is a hypothesis. For keys which agree under the shift it is the
first half of [WL] `lem:matched-decomposition` and is not proved here.

Two arbitrary Core runs need not have the same operations at the shared scales, so their agreement
(`OperationsAgreeShifted`) is a hypothesis on the runs. It holds for the Core runs of two histories
(`TubeSetting.IsShift.operationsAgreeShifted_of_isHistoryCoreRun`).

## References

Supplement `def:matched-terms`, `lem:matched-terms`; [WL] `lem:matched-decomposition`,
`lem:shared-parameters`, `eq:young-old`, `eq:history-quantities`, `sec:cauchy-proof`; Core
`lem:step-gluing`, `lem:operation-gluing`, `def:local-density`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

open CubeSystem

variable {N n L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} {S S' : PC.TubeSetting}

/-- **The operations of run data of two shifted tubes act by the same rules at the shared scales**
([WL] `lem:shared-parameters`(i)), if the widths agree where the operation of run A is active. -/
theorem IsShift.operationsAgreeShifted {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}
    (hS : S.IsShift S') (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇') (hw : 𝔇.IsShiftWidths 𝔇')
    (hn : n ≤ S.k) : OperationsAgreeShifted S.cubeSystem S'.cubeSystem 𝔇.op 𝔇'.op n where
  eq_of_isActive _ hj ha := hS.toOperationParams_succ hR hR' hw (hj.trans hn) ha
  oldOrder_eq_one _ _ ha ha' := hS.oldOrder_succ_eq_one hR hR' ha ha'

/-- **The operations of the Core runs of two shifted histories act by the same rules at the shared
scales** ([WL] `lem:shared-parameters`(i)): a run which carries the densities of a history has the
operations of its run data. -/
theorem IsShift.operationsAgreeShifted_of_isHistoryCoreRun {𝔇 : RunData S.cubeSystem G}
    {𝔇' : RunData S'.cubeSystem G} {K K' : DensityConstructionConstants} {F F' : CoreRunNumbers G L}
    {β₁ βc β₁' βc' : ℕ → (ℕ → ℝ) → ℝ} {x x' : ℕ → ℝ} {R : S.HistoryRun G} {R' : S'.HistoryRun G}
    (hS : S.IsShift S') (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇') (hw : 𝔇.IsShiftWidths 𝔇')
    (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (h' : S'.IsHistoryCoreRun 𝔇' K' F' β₁' βc' x' R')
    (hn : n ≤ S.k) : OperationsAgreeShifted S.cubeSystem S'.cubeSystem R.op R'.op n := by
  rw [h.op_eq, h'.op_eq]
  exact hS.operationsAgreeShifted hR hR' hw hn

/-- **The histories by descent of two terms of Core runs agree at the shared scales** if their
marks do and the extra step is trivial (Supplement `def:matched-terms`(i), (iii); [WL]
`eq:history-quantities`). -/
theorem HistoryRun.agreeShifted_descentRegions (hC : S.cubeSystem.IsShift S'.cubeSystem)
    {R : S.HistoryRun G} {R' : S'.HistoryRun G} {hn : n ≤ S.k} {hn' : n + 1 ≤ S'.k}
    {i : (R.density n hn).density.Index} {i' : (R'.density (n + 1) hn').density.Index}
    (hm : MarksAgreeShifted ((R.density n hn).index i) ((R'.density (n + 1) hn').index i'))
    (ht : IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index i')) :
    (R.descentRegions n hn i).AgreeShifted (R'.descentRegions (n + 1) hn' i') where
  Z_one := (R'.run.descentRegions_Z_eq_stepSites_index (n + 1) hn' i' 1 (by omega)).trans
    ht.stepSites_one
  Z_succ j hj hjn :=
    (R'.run.descentRegions_Z_eq_stepSites_index (n + 1) hn' i' (j + 1) (by omega)).trans <|
      (hm.stepSites_succ hC hj hjn).trans <| congrArg _
        (R.run.descentRegions_Z_eq_stepSites_index n hn i j hjn).symm

namespace IsShift

variable {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}
  {β β' : ℕ → (ℕ → ℝ) → ℝ} {x x' : ℕ → ℝ} {hn : n ≤ S.k} {hn' : n + 1 ≤ S'.k}
  {R : S.HistoryRun G} {R' : S'.HistoryRun G} (hS : S.IsShift S')
  {k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)}
  {k' : (S'.historyDensity 𝔇' β' x' (n + 1) hn').historyKeys hn'
    (S'.descentRegions 𝔇' β' x' (n + 1) hn')}

include hS

/-- A term of run A matched with a member of run B with a trivial extra step is a member of the key
of run A ([WL] `lem:matched-decomposition`, `eq:history-quantities`). -/
theorem historyKeyIs_left (hk : k.1.AgreeShifted k'.1) {i : (R.density n hn).density.Index}
    (j' : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k')
    (hm : Density.AreMatched (R.density n hn).index (R'.density (n + 1) hn').index i j'.1)
    (ht : IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index j'.1)) :
    S.HistoryKeyIs 𝔇 β x n hn k ((R.density n hn).density.term i).label
      (R.descentRegions n hn i) := by
  obtain ⟨hℓ', he'⟩ := j'.2
  have hl' := S'.label_historyMembers 𝔇' β' x' (n + 1) hn' j'
  have hl : ((R.density n hn).density.term i).label = k.1.label.1 :=
    (hl' ▸ hm.agreeShifted).left_unique hS.cubeSystem hk.label
  have hℓ : ((R.density n hn).density.term i).label ∈ (S.historyDensity 𝔇 β x n hn).labels :=
    hl ▸ k.1.label.2
  have h := Density.HistoryKey.AgreeShifted.historyKey (hn := hn) (hn' := hn') hS.cubeSystem
    (ℓ := ⟨_, hℓ⟩) (ℓ' := ⟨_, hℓ'⟩) hm.agreeShifted hm.Z_one
    (HistoryRun.agreeShifted_descentRegions hS.cubeSystem hm.marks ht)
  rw [he'] at h
  exact ⟨hℓ, h.left_unique_of_counts_eq_zero hS.cubeSystem hk
    (fun _ ↦ Density.historyKey_counts_of_notMem _ hn _ _)
    fun _ ↦ Density.historyKeys_counts_eq_zero_of_notMem _ hn _ k⟩

/-- A term of run B with a trivial extra step matched with a member of run A is a member of the key
of run B ([WL] `lem:matched-decomposition`, `eq:history-quantities`). -/
theorem historyKeyIs_right (hk : k.1.AgreeShifted k'.1)
    {i' : (R'.density (n + 1) hn').density.Index} (j : S.historyMembers 𝔇 β x n hn R k)
    (hm : Density.AreMatched (R.density n hn).index (R'.density (n + 1) hn').index j.1 i')
    (ht : IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index i')) :
    S'.HistoryKeyIs 𝔇' β' x' (n + 1) hn' k' ((R'.density (n + 1) hn').density.term i').label
      (R'.descentRegions (n + 1) hn' i') := by
  obtain ⟨hℓ, he⟩ := j.2
  have hl := S.label_historyMembers 𝔇 β x n hn j
  have hl' : ((R'.density (n + 1) hn').density.term i').label = k'.1.label.1 :=
    (hl ▸ hm.agreeShifted).right_unique hk.label hm.Z_one hk.Z_one
  have hℓ' : ((R'.density (n + 1) hn').density.term i').label ∈
      (S'.historyDensity 𝔇' β' x' (n + 1) hn').labels := hl' ▸ k'.1.label.2
  have h := Density.HistoryKey.AgreeShifted.historyKey (hn := hn) (hn' := hn') hS.cubeSystem
    (ℓ := ⟨_, hℓ⟩) (ℓ' := ⟨_, hℓ'⟩) hm.agreeShifted hm.Z_one
    (HistoryRun.agreeShifted_descentRegions hS.cubeSystem hm.marks ht)
  rw [he] at h
  exact ⟨hℓ', h.right_unique_of_counts_eq_zero hS.cubeSystem hk
    (fun _ ↦ Density.historyKey_counts_of_notMem _ hn' _ _)
    fun _ ↦ Density.historyKeys_counts_eq_zero_of_notMem _ hn' _ k'⟩

variable (ho : OperationsAgreeShifted S.cubeSystem S'.cubeSystem R.op R'.op n)
  (hk : k.1.AgreeShifted k'.1)
include ho hk

/-- **A member of run B with a trivial extra step has a partner in run A** (Supplement
`lem:matched-terms`): a member of the key of run A with which it is matched. -/
theorem exists_historyMembers_left (j' : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k')
    (ht : IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index j'.1)) :
    ∃ j : S.historyMembers 𝔇 β x n hn R k,
      Density.AreMatched (R.density n hn).index (R'.density (n + 1) hn').index j.1 j'.1 := by
  obtain ⟨i, hm⟩ := R.run.exists_areMatched_of_isTrivialAtFirstStep R'.run hS.cubeSystem ho n
    le_rfl hn hn' j'.1 ht
  exact ⟨⟨i, hS.historyKeyIs_left hk j' hm ht⟩, hm⟩

/-- **A member of run A has a partner in run B**, whose extra step is trivial (Supplement
`lem:matched-terms`). -/
theorem exists_historyMembers_right (j : S.historyMembers 𝔇 β x n hn R k) :
    ∃ j' : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k',
      Density.AreMatched (R.density n hn).index (R'.density (n + 1) hn').index j.1 j'.1 ∧
        IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index j'.1) := by
  obtain ⟨i', hm, ht⟩ := R.run.exists_areMatched_isTrivialAtFirstStep R'.run hS.cubeSystem ho n
    le_rfl hn hn' j.1
  exact ⟨⟨i', hS.historyKeyIs_right hk j hm ht⟩, hm, ht⟩

/-- **A member of run B with a trivial extra step shares a choice with a member of run A**
(Supplement `def:matched-terms`(i), `lem:matched-terms`). -/
theorem exists_sharedChoice_eq_some (j' : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k')
    (ht : IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index j'.1)) :
    ∃ (i : hS.SharedChoice R R' k k') (j : S.historyMembers 𝔇 β x n hn R k),
      SharedChoice.left hS i = some j ∧ SharedChoice.right hS i = some j' := by
  obtain ⟨j, hm⟩ := hS.exists_historyMembers_left ho hk j' ht
  obtain ⟨i, hi⟩ := (hS.exists_sharedChoice_iff hk j j').2 ⟨hm, ht⟩
  exact ⟨i, j, hi⟩

/-- **No choice has a term in one run only**, if every member of the key of run B has a trivial
extra step (Supplement `lem:matched-terms`, [WL] `lem:matched-decomposition`): each choice has a
member of run A and a member of run B, and they are matched. -/
theorem SharedChoice.exists_left_right_eq_some
    (ht : ∀ j' : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k',
      IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index j'.1))
    (i : hS.SharedChoice R R' k k') :
    ∃ j j', SharedChoice.left hS i = some j ∧ SharedChoice.right hS i = some j' ∧
      Density.AreMatched (R.density n hn).index (R'.density (n + 1) hn').index j.1 j'.1 := by
  suffices h : ∃ j j', SharedChoice.left hS i = some j ∧ SharedChoice.right hS i = some j' by
    obtain ⟨j, j', hj, hj'⟩ := h
    exact ⟨j, j', hj, hj', ((hS.exists_sharedChoice_iff hk j j').1 ⟨i, hj, hj'⟩).1⟩
  rcases i.2 with ⟨j, hj⟩ | ⟨j', hj'⟩
  · have hi : SharedChoice.left hS i = some j := (SharedChoice.left_eq_some_iff hS).2 hj
    obtain ⟨j', hm, ht'⟩ := hS.exists_historyMembers_right ho hk j
    obtain ⟨i', hl, hr⟩ := (hS.exists_sharedChoice_iff hk j j').2 ⟨hm, ht'⟩
    obtain rfl := (SharedChoice.existsUnique_left hS j).unique hi hl
    exact ⟨j, j', hl, hr⟩
  · have hi : SharedChoice.right hS i = some j' := (SharedChoice.right_eq_some_iff hS).2 hj'
    obtain ⟨i', j, hl, hr⟩ := hS.exists_sharedChoice_eq_some ho hk j' (ht j')
    obtain rfl := (SharedChoice.existsUnique_right hS j').unique hi hr
    exact ⟨j, j', hl, hr⟩

end IsShift

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
