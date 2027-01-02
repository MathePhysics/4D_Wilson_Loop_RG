module

public import CoreLean.WilsonLoop.Proof.CoreRunPairPresentation
public import CoreLean.WilsonLoop.Proof.RetainedHistoryKey

/-!
# The young members of a history key in a Core run

An operation of the Core sums the components of the first class, so a term of a Core run keeps no
mark of them. A nontrivial mark of a step therefore lies in a region which survives in the history
by descent. A member of a history key whose components are all born after the first step has no such
region at this step, and its marks there are trivial.

## Main statements

* `StepFrame.Run.index_eq_trivial_of_not_subset_descentRegions`: off the regions by descent the
  index of a term of a Core run is trivial, at every order.
* `HistoryRun.isTrivialAtFirstStep_index_iff`: the first step of a term is trivial exactly when its
  first region by descent is empty.
* `TubeSetting.isTrivialAtFirstStep_historyMembers`: the members of a key whose components have
  birth at least two have a trivial first step.
* `Density.one_le_birth_historyKeys`, `Density.HistoryKey.AgreeShifted.two_le_birth`: the births of
  a key are at least one, and those of a key of run B which agrees with one of run A at least two.
* `TubeSetting.IsShift.exists_sharedChoice_iff_areMatched`: for two keys which agree under the
  shift, two members have a choice in common exactly when they are matched.

## Implementation notes

Births are orders of run B, where the extra step is the first one. The shared scale `0` of the
source is order one there, and youth at a shared scale `≥ 1` is birth at least two.

Two keys which agree under the shift need no hypothesis of youth: the births of run A are at least
one, so those of run B are at least two. This covers the pair of the trivial keys, which have no
components.

These statements fail for the concrete history, which keeps the marks of the components of the first
class: there a term with a nontrivial first step can have the key of a young term, and only a twin
has a trivial one (`TubeSetting.exists_isTrivialAtFirstStep_descentRegions_eq_of_isYoung`).

That every member of run B with a trivial extra step has a partner in run A is not proved here.

## References

[WL] `lem:matched-decomposition`, `eq:young-old`, `sec:cauchy-proof`; Supplement
`def:matched-terms`(i), (iii), `lem:matched-terms`; Core `thm:r-operation`, `eq:r-exponentiation`,
`def:local-density`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

open CubeSystem

variable {N n : ℕ} {G : GaugeGroup N}

/-! ### The marks of a term of a Core run -/

/-- **Off the regions by descent the index of a term of a Core run is trivial** (Core
`thm:r-operation`, `def:local-density`; Supplement `def:matched-terms`(iii)): a slot of the step to
the order `q.1 + 1` which does not lie in the region of this order has the trivial mark, because the
operations leave no mark of the components of the first class. -/
theorem StepFrame.Run.index_eq_trivial_of_not_subset_descentRegions [NeZero N]
    [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams}
    {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {hn : n ≤ C.k}
    (𝓡 : Φ.Run op hL s₀ K n hn) (m : ℕ) (hm : m ≤ n) (i : (𝓡.after m hm).density.Index)
    (q : C.HistorySlot m (hm.trans hn))
    (hq : ¬ q.sites ⊆ (𝓡.genealogy.descentRegions (n := m) ⟨hm, i⟩).Z (q.1 + 1)) :
    (𝓡.after m hm).index i q = .trivial := by
  induction m with
  | zero => exact q.1.elim0
  | succ m ih =>
    have hO := 𝓡.isOperationOf m hm
    have hS := 𝓡.isStepOf m hm
    revert q
    refine HistorySlot.forall_succ_iff.2 ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
    · -- An earlier mark is that of the ancestor: neither the step nor the operation changes it.
      have hj : (q.1 : ℕ) + 1 ≤ m := q.1.isLt
      rw [hO.index_eq i, StepFrame.operationIndex_of_first_eq_empty (hO.first_origin i),
        Label.operationIndex_castSucc, hS.exists_index.choose_spec.2.1]
      let p := (hO.origin i).1
      refine ((𝓡.after m (Nat.le_of_succ_le hm)).indexing.stepIndex_castSucc
        Density.StepMarks.historyMark (hS.origin p).1 (hS.origin p).2 q).trans ?_
      refine ih (Nat.le_of_succ_le hm) (hS.origin p).1 q fun h ↦ hq ?_
      exact h.trans_eq (𝓡.genealogy.descentRegions_Z_succ (n := m) ⟨hm, i⟩ hj).symm
    · -- At the last order the region by descent is that of the label.
      refine (𝓡.after_isConstructed (m + 1) hm).index_eq i _ fun h ↦ hb ?_
      exact h.trans_eq (𝓡.genealogy.descentRegions_Z_last (n := m + 1) ⟨hm, i⟩).symm

namespace ParameterConstants.TubeSetting

variable {L : ℕ} [CompactSpace G.carrier] [NeZero N] {PC : ParameterConstants L}

/-- **The first step of a term of a Core run is trivial exactly when its first region by descent is
empty** (Supplement `def:matched-terms`(i), (iii)). -/
theorem HistoryRun.isTrivialAtFirstStep_index_iff {S : PC.TubeSetting} (R : S.HistoryRun G)
    {hn : n ≤ S.k} (h1 : 1 ≤ n) (i : (R.density n hn).density.Index) :
    IsTrivialAtFirstStep .trivial ((R.density n hn).index i) ↔
      (R.descentRegions n hn i).Z 1 = ∅ := by
  have hZ : (R.descentRegions n hn i).Z 1 = stepSites ((R.density n hn).index i) 1 :=
    R.run.descentRegions_Z_eq_stepSites_index n hn i 1 h1
  constructor
  · intro h
    rw [hZ]
    refine eq_empty_of_forall_notMem fun y hy ↦ ?_
    have hm : markAt ((R.density n hn).index i) (0 + 1) y = .trivial :=
      (markAt_succ_of_lt h1).trans (h _ rfl)
    have hy : (markAt ((R.density n hn).index i) (0 + 1) y).inΛ = false := mem_stepSites.1 hy
    rw [hm] at hy
    simp at hy
  · intro h q hq
    refine R.run.index_eq_trivial_of_not_subset_descentRegions n hn i q fun hs ↦ ?_
    obtain ⟨y, hy⟩ := q.sites_nonempty
    have hy' := hs hy
    rw [hq] at hy'
    exact notMem_empty y (h.subset hy')

/-! ### The members of a young key -/

section members

variable {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
  {hn : n ≤ S.k} {R : S.HistoryRun G}
  {k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)}

/-- The history by descent of a member of a key is young when the births of the key are
([WL] `eq:young-old`, `eq:history-quantities`). -/
theorem isYoung_descentRegions_historyMembers {b : ℕ}
    (hy : ∀ X ∈ k.1.label.1.largeComponents, b ≤ (k.1.counts X).birth)
    (j : S.historyMembers 𝔇 β x n hn R k) : (R.descentRegions n hn j.1).IsYoung b := by
  obtain ⟨hℓ, he⟩ := j.2
  have hZ : (R.descentRegions n hn j.1).Z n = ((R.density n hn).density.term j.1).label.Z n :=
    R.run.genealogy.descentRegions_Z_last (n := n) ⟨hn, j.1⟩
  intro X hX
  rw [RegionHistory.largeComponents, hZ] at hX
  rw [← he] at hy
  have hb := hy X hX
  rwa [Density.historyKey_counts _ hn ⟨_, hℓ⟩ _ hX] at hb

/-- **A member of a young key has a trivial first step** ([WL] `lem:matched-decomposition`,
`eq:young-old`): if every component of the key is born at an order at least two, which for run B
is a shared scale at least one, then the members of the key in a Core run have trivial marks at the
first step. The trivial key has no components, so it is included. -/
theorem isTrivialAtFirstStep_historyMembers
    (hy : ∀ X ∈ k.1.label.1.largeComponents, 2 ≤ (k.1.counts X).birth)
    (j : S.historyMembers 𝔇 β x n hn R k) :
    IsTrivialAtFirstStep .trivial ((R.density n hn).index j.1) := by
  rcases n.eq_zero_or_pos with rfl | h1
  · exact fun q ↦ q.1.elim0
  · exact (R.isTrivialAtFirstStep_index_iff h1 j.1).2
      ((isYoung_descentRegions_historyMembers hy j).Z_one_eq_empty le_rfl h1)

end members

end ParameterConstants.TubeSetting

/-- Every key in `historyKeys`, including the adjoined all-small-field key, has births at least one
on the components of its label ([WL] `eq:young-old`, `eq:history-quantities`). -/
theorem Density.one_le_birth_historyKeys {C : CubeSystem} {ρ : Density C G n} {hn : n ≤ C.k}
    {R : ρ.Index → RegionHistory C n} (k : ρ.historyKeys hn R)
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ k.1.label.1.largeComponents) :
    1 ≤ (k.1.counts X).birth := by
  have hne := CubeGrid.unionSites_nonempty.2 (Label.nonempty_of_mem_largeComponents hX)
  rcases k with ⟨k, rfl | ⟨i, rfl⟩⟩ <;>
    exact (RegionHistory.one_le_birthScale hne).trans_eq
      (congrArg HistoryCounts.birth (Density.historyKey_counts _ hn _ _ hX)).symm

/-- A key of run B which agrees with a key of run A has births at least two: a component of run A is
born at an order at least one, and the shift adds one (Supplement `def:matched-terms`(iii)). -/
theorem Density.HistoryKey.AgreeShifted.two_le_birth {C C' : CubeSystem} {ρ : Density C G n}
    {ρ' : Density C' G (n + 1)} {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k}
    {R : ρ.Index → RegionHistory C n} {a : ρ.historyKeys hn R} {b : ρ'.HistoryKey hn'}
    (hC : C.IsShift C') (h : a.1.AgreeShifted b) :
    ∀ Y ∈ b.label.1.largeComponents, 2 ≤ (b.counts Y).birth := by
  intro Y hY
  have hm := hY
  rw [h.label.largeComponents_eq_map_of_Z_one hC h.Z_one] at hm
  obtain ⟨X, hX, rfl⟩ := mem_map.1 hm
  rw [h.counts X hX _ hY ((hC.isLift_pi hn hn').unionSites_map X)]
  exact Nat.succ_le_succ (Density.one_le_birth_historyKeys a hX)

namespace ParameterConstants.TubeSetting.IsShift

variable {L : ℕ} [CompactSpace G.carrier] [NeZero N] {PC : ParameterConstants L}
  {S S' : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}
  {β β' : ℕ → (ℕ → ℝ) → ℝ} {x x' : ℕ → ℝ} {hn : n ≤ S.k} {hn' : n + 1 ≤ S'.k}
  {R : S.HistoryRun G} {R' : S'.HistoryRun G}
  {k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)}
  {k' : (S'.historyDensity 𝔇' β' x' (n + 1) hn').historyKeys hn'
    (S'.descentRegions 𝔇' β' x' (n + 1) hn')}

/-- **Two members of matching keys have a choice in common exactly when they are matched**
(Supplement `def:matched-terms`(i), `lem:matched-terms`): the extra step of the member of run B is
trivial, because the key of run B has no component born at it ([WL] `lem:matched-decomposition`).
The existence of a partner in run A is not claimed. -/
theorem exists_sharedChoice_iff_areMatched (hS : S.IsShift S') (hk : k.1.AgreeShifted k'.1)
    (j : S.historyMembers 𝔇 β x n hn R k) (j' : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k') :
    (∃ i : hS.SharedChoice R R' k k',
        SharedChoice.left hS i = some j ∧ SharedChoice.right hS i = some j') ↔
      Density.AreMatched (R.density n hn).index (R'.density (n + 1) hn').index j.1 j'.1 :=
  (hS.exists_sharedChoice_iff hk j j').trans <| and_iff_left <|
    isTrivialAtFirstStep_historyMembers (hk.two_le_birth hS.cubeSystem) j'

end ParameterConstants.TubeSetting.IsShift

end CoreLean.WilsonLoop
