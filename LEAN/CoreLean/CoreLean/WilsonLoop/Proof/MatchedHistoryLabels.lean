module

public import CoreLean.WilsonLoop.Core.TwinTerms
public import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
public import CoreLean.WilsonLoop.Proof.SharedParameters
public import CoreLean.WilsonLoop.Proof.TwoRunTermEstimates

/-!
# The labels of matched terms of two runs at every order — Supplement `S-lem:matched-terms`

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `sec:matched-terms`) matches
the terms of the densities `ϱ^A_n` of run A with those of `ϱ^B_{n+1}` of run B whose choices at the
extra step are trivial (`S-def:matched-terms`), and shows that matched terms have the same labels
at the shared scales `j ≥ 1` (`S-lem:matched-terms`): "the steps and the operations form the labels
from the choices by rules which read the grids, the depth, and the widths of the shared scale".
[WL] `lem:matched-decomposition` is this lemma at the order `K'`.

This file states the lemma for the labels of the densities of histories of two tube settings of
run A and run B (`TubeSetting.IsShift`), with run data whose operations have the same width at the
shared scales where the operation of run A is active (`RunData.IsShiftWidths`), and derives from it
the first half of [WL] `lem:matched-decomposition` for every construction
(`ZeroCouplingSetting.WLConstruction.hasShiftedLabels`), whose run data have this property for a
large cutoff.

## Main definitions

* `RunData.IsShiftWidths 𝔇 𝔇'`: the operations of `𝔇'` at the orders `j + 1` have the widths of
  those of `𝔇` at the orders `j ≤ k` where these are active.

## Main statements

* `ParameterConstants.TubeSetting.IsShift.toOperationParams_succ`: the operations of the two runs
  at a shared scale where that of run A is active are the same.
* `ParameterConstants.RunFamily.IsSettingRun.isShiftWidths`: run data of the construction have
  this property when the first two steps of run A are not both rare.
* `ParameterConstants.TubeSetting.IsShift.oldOrder_succ_eq_one`: where the operation of run A is
  not active and that of run B at the same shared scale is, the latter has the old order `1`.
* `ParameterConstants.TubeSetting.IsShift.exists_areMatched_isTrivialAtFirstStep` proves
  Supplement `S-lem:matched-terms` in the forward direction for labels and marks at every order.
  `ParameterConstants.TubeSetting.IsShift.exists_areMatched` forgets the extra-step marks.
* `ParameterConstants.TubeSetting.IsShift.exists_agreeShifted_of_mem_labels`: **Supplement
  `S-lem:matched-terms`** for the labels, at every order: every label of `ϱ^A_n` agrees at the
  shared scales with a label of `ϱ^B_{n+1}` without large fields at the extra step.
* `StoppingTerms.hasShiftedLabels_castStep_iff`: the shifted labels of labelled terms recast to
  another step.
* `ZeroCouplingSetting.WLConstruction.hasShiftedLabels`: [WL] `lem:matched-decomposition`, first
  half, for every construction.

## Implementation notes

* **What the labels read of the run data.**  The new terms of a step are indexed by the label and
  the cube system alone (`Label.StepTermIndex`), once the step data exist (`RunData.stepData`,
  `TubeSetting.exists_isConstruction_historyDensity`); the terms of an operation are indexed by the
  small and old components with the marks of the term and the choices `𝒳₁ ⊆ 𝒳`, which read the
  depth and the width of the operation (`Label.SmallOldChoice`, `OperationParams`), once no term is
  dropped (`TubeSetting.hasROperationData_historyDensity`).  So the hypotheses are those of the
  existence of the step data and of the integrals of the operation for run B, and
  `RunData.IsShiftWidths`.  Of run A only its run data (`TubeSetting.IsRunData`, which pins the
  depths) and the widths (`RunData.IsShiftWidths`) are asked: neither the existence of its step
  data nor of its integrals, since its terms are formed by steps and operations which run B
  repeats at the shared scales.  The step and the operation of a term read, besides its label, the
  marks of its index (the condition (iv) of Core `def:treated-components`), which the induction
  carries with the labels (`Density.AreMatched`).
* **The shared operations of a construction.**  The run data of a tube pin the depth
  (`TubeSetting.IsRunData`), and the depths of the two runs agree wherever the operation of run A
  is active (`TubeSetting.IsShift.depth_succ_of_isActive`, `Proof/SharedParameters.lean`).  The
  width is free in the run data of a family (`ParameterConstants.RunFamily`), and those of the
  construction have the width which the Core derives from the scale, that of the fresh density of
  the order (`RunFamily.IsSettingRun.width_eq`, the remark before Core `prop:step-locality`).  The
  widths so derived agree at the shared scales from the third on when the first two steps of run A
  are not both rare (`CubeSystem.IsShift.freshWidth_succ_of_three_le`), which holds for a large
  cutoff (`StoppingData.eventually_cubeExp_add_two_le`); and an operation is active only from the
  order `4` on.  At the shared scales `1` and `2` the widths of the two runs may differ, after a
  rare first step, but no operation is active there.  Where the operation of run A is not active,
  that of run B is either not active or of the old order `1`
  (`TubeSetting.IsShift.oldOrder_succ_eq_one`), and then has no small and old component on a
  label without large fields at the extra step; neither operation treats a component.
* **The extra step.**  The label of run B matched to a label of run A has `Z^B_1 = ∅`: its extra
  step has the trivial choices, `Ω_1 = Λ_1 = 𝕋`, a step changes the sets of its new scale only
  (`Label.step`), and an operation enlarges the sets `Λ_j` (`Label.rLabel`).

## References

* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* [WL] `sec:two-runs`, `lem:shared-parameters`, `lem:matched-decomposition`.
* Core `def:step-regions`, `def:treated-components`, `thm:r-operation`(i).
-/

@[expose] public section

open Filter

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### Run data with the widths of another at the shared scales -/

/-- **The operations of `𝔇'` at the shared scales have the widths of those of `𝔇` where these are
active** (Supplement `S-lem:matched-terms`): the operation of the order `j + 1` of `𝔇'` has the
width of the operation of the order `j ≤ k` of `𝔇`, wherever the latter is active
(`OperationParams.IsActive`, Core `def:treated-components`).  The width is read by the formation
of the labels only through the small and old components (`Label.SmallOldChoice`), which exist only
at active orders; the run data of a tube pin the depth there
(`TubeSetting.IsShift.depth_succ_of_isActive`), and the Core derives the width from the scale
(the remark before Core `prop:step-locality`). -/
def RunData.IsShiftWidths {C C' : CubeSystem} (𝔇 : RunData C G) (𝔇' : RunData C' G) : Prop :=
  ∀ j ≤ C.k, (𝔇.op j).IsActive C j → (𝔇'.op (j + 1)).width = (𝔇.op j).width

open CubeSystem Density in
/-- A step at a shared scale can repeat the choices of the previous run while preserving
triviality at run B's extra step (Supplement `S-def:matched-terms`(i), `S-lem:matched-terms`). -/
private theorem Density.exists_areMatched_stepOpt_isTrivialAtFirstStep
    {C C' : CubeSystem} (hC : C.IsShift C') {n : ℕ} {ϱ : Density C G n}
    {ϱ' : Density C' G (n + 1)} {hk : n < C.k} {hk' : n + 1 < C'.k}
    {𝔥 : ϱ.TermMarks hk.le} {𝔥' : ϱ'.TermMarks hk'.le}
    (h : ∀ t, ∃ t', AreMatched 𝔥 𝔥' t t' ∧ IsTrivialAtFirstStep .trivial (𝔥' t'))
    {c : DensityConstants C G} {c' : DensityConstants C' G} (σ : Option (ϱ.StepData c hk))
    {σ' : Option (ϱ'.StepData c' hk')} (hσ' : σ'.isSome) (a a' : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    ∃ i', AreMatched (stepOptIndex .historyMark 𝔥 a σ) (stepOptIndex .historyMark 𝔥' a' σ') i i' ∧
      IsTrivialAtFirstStep .trivial (stepOptIndex .historyMark 𝔥' a' σ' i') := by
  obtain ⟨σ', rfl⟩ := Option.isSome_iff_exists.1 hσ'
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t', hm, ht⟩ := h i.1
    obtain ⟨p', hp', hans⟩ := hm.agreeShifted.exists_stepTermIndex hC hm.Z_one
      (σ.setting i.1).hLR i.2
    refine ⟨⟨t', p'⟩, ⟨hp', (Label.step_Z_one p'.choice (σ'.setting t').hLR).trans hm.Z_one,
      hm.marks.stepIndex .historyMark i.2 p' hans⟩, ?_⟩
    exact HistorySlot.forall_succ_iff.2
      ⟨fun q hq ↦ (p'.index_castSucc .historyMark (𝔥' t') q).trans (ht q hq),
        fun _ hq ↦ absurd hq (Nat.succ_ne_zero n)⟩

open CubeSystem Density in
/-- In the induction of Supplement `S-lem:matched-terms`, both the step and the operation
preserve the trivial marks of the extra step. Where run A's operation is inactive, an active
operation of run B reads old order one, where there are no large fields. -/
theorem RunData.exists_areMatched_next_isTrivialAtFirstStep
    {C C' : CubeSystem} {𝔇 : RunData C G} {𝔇' : RunData C' G} (hC : C.IsShift C')
    {n : ℕ} {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)}
    {f : ∀ i, (ϱ.term i).ComponentForm} {f' : ∀ i, (ϱ'.term i).ComponentForm}
    {hk : n < C.k} {hk' : n + 1 < C'.k} {𝔥 : ϱ.TermMarks hk.le} {𝔥' : ϱ'.TermMarks hk'.le}
    {a a' : ℝ} (h : ∀ t, ∃ t', AreMatched 𝔥 𝔥' t t' ∧ IsTrivialAtFirstStep .trivial (𝔥' t'))
    (hσ' : (𝔇'.stepData f' hk').isSome) (hJ' : 𝔇'.HasROperationData f' hk' 𝔥' a')
    (hP : (𝔇.op (n + 1)).IsActive C (n + 1) →
      (𝔇'.op (n + 2)).toOperationParams = (𝔇.op (n + 1)).toOperationParams)
    (hP' : ¬(𝔇.op (n + 1)).IsActive C (n + 1) → (𝔇'.op (n + 2)).IsActive C' (n + 2) →
      (𝔇'.op (n + 2)).oldOrder (n + 2) = 1)
    (t : (𝔇.next f hk 𝔥 a).Index) :
    ∃ t', AreMatched (𝔇.nextMarks f hk 𝔥 a) (𝔇'.nextMarks f' hk' 𝔥' a') t t' ∧
      IsTrivialAtFirstStep .trivial (𝔇'.nextMarks f' hk' 𝔥' a' t') := by
  obtain ⟨⟨i, hi⟩, p⟩ := t
  obtain ⟨i', hm, ht⟩ := Density.exists_areMatched_stepOpt_isTrivialAtFirstStep hC h
    (𝔇.stepData f hk) hσ' a a' i
  have hm : AreMatched (𝔇.freshMarks f hk 𝔥 a) (𝔇'.freshMarks f' hk' 𝔥' a') i i' :=
    ⟨hm.agreeShifted, hm.Z_one, hm.marks⟩
  have hLR := C.lt_L_mul_R_of_le_L 𝔇.hL (n + 1)
  suffices ∃ p', AreMatched (𝔇.nextMarks f hk 𝔥 a) (𝔇'.nextMarks f' hk' 𝔥' a')
      ⟨⟨i, hi⟩, p⟩ ⟨⟨i', hJ' i'⟩, p'⟩ by
    obtain ⟨p', hp'⟩ := this
    refine ⟨_, hp', fun q hq ↦ ?_⟩
    exact (Label.operationIndex_of_forall_not (m := .historyMark) (p := p')
      (𝔥 := 𝔇'.freshMarks f' hk' 𝔥' a' i') fun _ _ he _ ↦ by omega).trans (ht q hq)
  by_cases ha : (𝔇.op (n + 1)).IsActive C (n + 1)
  · obtain ⟨p', hp', hmk⟩ := hm.agreeShifted.exists_operation_of_isActive hC
      .historyMark hm.marks (hP ha) ha hLR p
    exact ⟨p', hp', Finset.subset_empty.1 ((Label.rLabel_Z_subset p'.2.choice
      (hC.lt_L_mul_R_succ hLR) 1).trans hm.Z_one.subset), hmk⟩
  obtain ⟨hS, hS'⟩ := hm.markedOldComponents_eq_empty hP' ha
  have he := hm.rCoreMeanOn_of_eq_empty (𝔇.nextData f hk 𝔥 a) (𝔇'.nextData f' hk' 𝔥' a')
    𝔇.hL 𝔇'.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) (𝔇'.c.stageNumbers ϱ'.couplings.coupling)
    𝔇.s 𝔇'.s 𝔇.c 𝔇'.c 𝔇.c.𝔱 𝔇'.c.𝔱 hS hS' hi (hJ' i') p (fun _ ↦ 1, default)
  exact ⟨(fun _ ↦ 1, default), he.agreeShifted, he.Z_one, he.marks⟩

namespace ParameterConstants

variable {L : ℕ} {PC : ParameterConstants L}

/-- **Run data of the construction have the widths of run A at the shared scales where its operation
is active** (Core, the remark before `prop:step-locality`), on the tube settings of two runs whose
first two steps of run A are not both rare (Core `lem:component-sizes`(i)): the widths are those
which the Core derives from the scale (`RunFamily.IsSettingRun.width_eq`), which agree from the
shared scale `3` on (`CubeSystem.IsShift.freshWidth_succ_of_three_le`), and an operation is active
only from the order `4` on. -/
theorem RunFamily.IsSettingRun.isShiftWidths {𝔇 : PC.RunFamily G} {P : ZeroCouplingSetting G L}
    (h : 𝔇.IsSettingRun P) {S S' : PC.TubeSetting} (hS : S.IsShift S')
    (hrare : S.cubeSystem.NoConsecutiveRareFrom 0 2) :
    (𝔇.runData S).IsShiftWidths (𝔇.runData S') := by
  intro j hj ha
  have h3 : 3 ≤ j := by
    obtain ⟨h2, hd, -⟩ := ha.isStartDepth
    have := ha.depth_lt
    omega
  have hL : 11 ≤ S.cubeSystem.L := by
    have := P.twentyEight_le_L
    simp only [TubeSetting.cubeSystem_L]
    omega
  rw [h.width_eq, h.width_eq]
  exact hS.cubeSystem.freshWidth_succ_of_three_le hL (by omega) hrare h3

namespace TubeSetting

variable {S S' : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}

/-- **The operations of run B at the shared scales are those of run A where these are active**
([WL] `lem:shared-parameters`(i) for the depth, the widths which the Core derives from the scale
for the width): the depth by `TubeSetting.IsShift.depth_succ_of_isActive`, and the width by
`RunData.IsShiftWidths`. -/
theorem IsShift.toOperationParams_succ (h : S.IsShift S') (hR : S.IsRunData 𝔇)
    (hR' : S'.IsRunData 𝔇') (hw : 𝔇.IsShiftWidths 𝔇') {j : ℕ} (hj : j ≤ S.k)
    (ha : (𝔇.op j).IsActive S.cubeSystem j) :
    (𝔇'.op (j + 1)).toOperationParams = (𝔇.op j).toOperationParams := by
  have hd := h.depth_succ_of_isActive hR hR' ha
  have hw := hw j hj ha
  generalize (𝔇'.op (j + 1)).toOperationParams = P' at hd hw ⊢
  generalize (𝔇.op j).toOperationParams = P at hd hw ⊢
  cases P
  cases P'
  simp only at hd hw
  subst hd hw
  rfl

/-- **Where the operation of run A is not active and that of run B at the next order is, the latter
has the old order `1`** (Core `def:treated-components`, `def:depth`): a start of the depth of run B
below its depth is a start of run A (`CubeSystem.IsShift.isDepthStart_succ_iff`), so the two depths
agree (`TubeSetting.IsShift.depth_succ`), and the operation of run A, which has this start, is not
active only if its old order is `0`.  This is the order at which run B's operation would first read
the extra step, `h^A = 0`, `h^B = 1`. -/
theorem IsShift.oldOrder_succ_eq_one (h : S.IsShift S') (hR : S.IsRunData 𝔇)
    (hR' : S'.IsRunData 𝔇') {j : ℕ} (ha : ¬(𝔇.op j).IsActive S.cubeSystem j)
    (ha' : (𝔇'.op (j + 1)).IsActive S'.cubeSystem (j + 1)) :
    (𝔇'.op (j + 1)).oldOrder (j + 1) = 1 := by
  have hdB := ha'.depth_lt
  obtain ⟨h2, hlt, -⟩ := ha'.isStartDepth
  rcases h.cubeSystem.isDepthStart_succ_iff.1 (ha'.isStartDepth.isDepthStart hdB.le) with
    hA | ⟨hN, -⟩
  · have hd := h.depth_succ hR hR' (Or.inl ⟨_, hA⟩)
    obtain ⟨-, -, hRA⟩ := hA
    have hsA : (𝔇.op j).IsStartDepth S.cubeSystem j ((𝔇'.op (j + 1)).startDepth S'.cubeSystem
        (j + 1)) := ⟨h2, hd ▸ hlt, by rw [← Nat.sub_add_comm (by omega)]; exact hRA⟩
    have h0 : ¬1 ≤ (𝔇.op j).oldOrder j := fun h1 ↦ ha ⟨h1, _, hsA⟩
    have h1 := ha'.one_le_oldOrder
    unfold OperationParams.oldOrder at h0 h1 ⊢
    omega
  · omega

/-- For each term of run A, the forward matching in Supplement `S-lem:matched-terms`
can be chosen with trivial marks at the extra step of run B (`S-def:matched-terms`(i)).
Use the term of small fields at order one, then repeat the step and operation at each
shared scale. In particular the extra step is trivial even before later treatments. -/
theorem IsShift.exists_areMatched_isTrivialAtFirstStep [ConnectedSpace G.carrier]
    (h : S.IsShift S') (hR : S.IsRunData 𝔇)
    (hR' : S'.IsRunData 𝔇') (hop' : S'.IsOperationNumbers 𝔇') (hroom' : S'.IsStageRoomNumbers 𝔇')
    (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ) {x x' : ℕ → ℝ}
    (hx' : S'.tube.IsHistory S'.K S'.k x') :
    ∀ {n : ℕ} (hn : n ≤ S.k), (∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j) →
      ∀ t : (S.historyDensity 𝔇 β x n hn).Index, ∃ t' : (S'.historyDensity 𝔇' β' x' (n + 1)
        ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).Index,
        Density.AreMatched (S.historyMarks 𝔇 β x n hn) (S'.historyMarks 𝔇' β' x' (n + 1) _) t t' ∧
        CubeSystem.IsTrivialAtFirstStep .trivial (S'.historyMarks 𝔇' β' x' (n + 1) _ t') := by
  intro n hn hnum' t
  induction n with
  | zero =>
    obtain ⟨t', ht', htop⟩ := S'.hasTrivialTopTerm_historyDensity 𝔇' β' x' hR'
      ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm) hnum'
    exact ⟨t', Density.areMatched_of_ord_eq_zero _ _ t htop, fun q _ ↦ congrFun ht' q⟩
  | succ n ih =>
    have hk' : n + 1 + 1 ≤ S'.k := (Nat.succ_le_succ hn).trans_eq h.k_eq.symm
    obtain ⟨σ, -, hσ⟩ := 𝔇'.exists_stepData_eq_some
      (S'.exists_isConstruction_historyDensity 𝔇' β' x' hR' hk' (hnum' (n + 1) (by omega)))
    exact RunData.exists_areMatched_next_isTrivialAtFirstStep (𝔇 := 𝔇)
      (f := S.historyForm 𝔇 β x n _) (a := historyCoeff β x n) h.cubeSystem
      (ih (Nat.le_of_succ_le hn) fun j hj ↦ hnum' j (by omega))
      (Option.isSome_iff_exists.2 ⟨σ, hσ⟩)
      (S'.hasROperationData_historyDensity 𝔇' β' x' hR' hop' hroom' hx' hreg' hk')
      (fun ha ↦ h.toOperationParams_succ hR hR' hw hn ha)
      (fun ha ha' ↦ h.oldOrder_succ_eq_one hR hR' ha ha') t

/-- The label and shared marks of the matched term at every order
(Supplement `S-lem:matched-terms`), forgetting the extra-step marks. -/
theorem IsShift.exists_areMatched [ConnectedSpace G.carrier] (h : S.IsShift S') (hR : S.IsRunData 𝔇)
    (hR' : S'.IsRunData 𝔇') (hop' : S'.IsOperationNumbers 𝔇') (hroom' : S'.IsStageRoomNumbers 𝔇')
    (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ) {x x' : ℕ → ℝ}
    (hx' : S'.tube.IsHistory S'.K S'.k x') :
    ∀ {n : ℕ} (hn : n ≤ S.k), (∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j) →
      ∀ t : (S.historyDensity 𝔇 β x n hn).Index, ∃ t' : (S'.historyDensity 𝔇' β' x' (n + 1)
        ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).Index,
        Density.AreMatched (S.historyMarks 𝔇 β x n hn)
          (S'.historyMarks 𝔇' β' x' (n + 1) _) t t' := by
  intro n hn hnum' t
  obtain ⟨t', hm, -⟩ :=
    h.exists_areMatched_isTrivialAtFirstStep hR hR' hop' hroom' hreg' hw β β' hx' hn hnum' t
  exact ⟨t', hm⟩

/-- **Supplement `S-lem:matched-terms` for the labels, at every order** (with [WL]
`lem:shared-parameters`): for the tube settings `S` of run A and `S'` of run B, run data of the two
tubes whose operations have the same widths at the shared scales where that of run A is active
(`RunData.IsShiftWidths`), under which run B has the step data of the construction at every step
and drops no term in the operations, and histories `x`, `x'` of the two tubes, every label of the
density `ϱ^A_n` of run A agrees at the shared scales with a label of the density `ϱ^B_{n+1}` of run
B which has no large field at the extra step (`Label.AgreeShifted`, `Z^B_1 = ∅`): the label of the
term of run B with the trivial choices at the extra step and the choices of the term of run A at
the shared scales (`TubeSetting.IsShift.exists_areMatched`), and the label without large fields of
run B for that of run A (`Label.agreeShifted_top`).

Of run A only the run data (`hR`, which pins the depths) and the widths (`hw`) are asked, not the
existence of its step data or of its integrals: a term of run A is formed by steps and operations
which run B, with its data, can repeat at the shared scales. -/
theorem IsShift.exists_agreeShifted_of_mem_labels [ConnectedSpace G.carrier]
    (h : S.IsShift S') (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇')
    (hop' : S'.IsOperationNumbers 𝔇') (hroom' : S'.IsStageRoomNumbers 𝔇')
    (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ) {x x' : ℕ → ℝ}
    (hx' : S'.tube.IsHistory S'.K S'.k x') {n : ℕ} (hn : n ≤ S.k)
    (hnum' : ∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j)
    {ℓ : Label S.cubeSystem n} (hℓ : ℓ ∈ (S.historyDensity 𝔇 β x n hn).labels) :
    ∃ ℓ' ∈ (S'.historyDensity 𝔇' β' x' (n + 1)
        ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).labels,
      ℓ.AgreeShifted ℓ' ∧ ℓ'.Z 1 = ∅ := by
  rcases hℓ with hℓ | ⟨t, rfl⟩
  · refine ⟨Label.top _ (n + 1) ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm),
      Or.inl (Label.noLargeFields_iff_eq_top.2 rfl), ?_, Label.top_Z (by omega)⟩
    rw [Label.noLargeFields_iff_eq_top.1 hℓ]
    exact Label.agreeShifted_top
  · obtain ⟨t', ht'⟩ := h.exists_areMatched hR hR' hop' hroom' hreg' hw β β' hx' hn hnum' t
    exact ⟨_, Or.inr ⟨t', rfl⟩, ht'.agreeShifted, ht'.Z_one⟩

end TubeSetting

end ParameterConstants

/-! ### Labelled terms recast to another step -/

namespace StoppingTerms

variable {W W' : ℂ} {L K' K₁ : ℕ} (A : StoppingTerms W L K') (T : StoppingTerms W' L K₁)

/-- A statement about some label of labelled terms recast to another step is the statement about
the cast of some label of the terms. -/
theorem exists_label_castStep_iff {K'' : ℕ} (e : K₁ = K'')
    (p : ∀ C : CubeSystem, Label C K'' → Prop) :
    (∃ ℓ, p (T.castStep e).cubeSystem ((T.castStep e).label ℓ)) ↔
      ∃ ℓ, p T.cubeSystem (e ▸ T.label ℓ) := by
  subst e
  rfl

/-- **The shifted labels of labelled terms recast to the step `K' + 1`** (`HasShiftedLabels`): every
label of `A` agrees at the shared scales with the cast of a label of `T` which has no large field
at the extra step. -/
theorem hasShiftedLabels_castStep_iff (e : K₁ = K' + 1) :
    A.HasShiftedLabels (T.castStep e) ↔
      ∀ ℓ, ∃ ℓ', (A.label ℓ).AgreeShifted (e ▸ T.label ℓ' : Label T.cubeSystem (K' + 1)) ∧
        (e ▸ T.label ℓ' : Label T.cubeSystem (K' + 1)).Z 1 = ∅ :=
  forall_congr' fun ℓ ↦ T.exists_label_castStep_iff e
    fun _ ℓ' ↦ (A.label ℓ).AgreeShifted ℓ' ∧ ℓ'.Z 1 = ∅

end StoppingTerms

/-- The labels of the density of a history at an order are, cast, those at an equal order. -/
theorem ParameterConstants.TubeSetting.exists_cast_eq_of_mem_labels {L : ℕ}
    {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) {m m' : ℕ} (e : m = m') (hm : m ≤ S.k) (hm' : m' ≤ S.k)
    {ℓ : Label S.cubeSystem m'} (hℓ : ℓ ∈ (S.historyDensity 𝔇 β x m' hm').labels) :
    ∃ ℓ'' ∈ (S.historyDensity 𝔇 β x m hm).labels, e ▸ ℓ'' = ℓ := by
  subst e
  exact ⟨ℓ, hℓ, rfl⟩

/-! ### The first half of the matched decomposition for a construction -/

namespace ZeroCouplingSetting.WLConstruction

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
  {w : P.WLConstruction T}

open ConstructionConstants in
/-- **[WL] `lem:matched-decomposition`, first half, for a construction** (Supplement
`S-lem:matched-terms` at the order `K'`): for `K` large, every label of run A at its stopping step
`K'` agrees at the shared scales with a label of run B at `K' + 1` with no large field at the extra
step.  The tube settings of the two stopping steps are shifts (`stoppingTubeSetting_isShift`); for
`K` large the first two steps of run A are not both rare
(`StoppingData.eventually_cubeExp_add_two_le`), so that the operations of the two runs have the same
widths where that of run A is active (`RunFamily.IsSettingRun.isShiftWidths`); and
`TubeSetting.IsShift.exists_agreeShifted_of_mem_labels` applies with the hypotheses of the runs of
the construction. -/
theorem hasShiftedLabels [ConnectedSpace G.carrier] (w : P.WLConstruction T) (Λstar : ℝ) :
    w.HasShiftedLabels Λstar := by
  intro mT q hmq g hg hle E _ _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((w.PC.stoppingDataOf (tube hg (w.le_γ₀ hle))).eventually_cubeExp_add_two_le
      (tube hg (w.le_γ₀ hle)).gbar)
  refine ⟨N₁ + 2, fun K hK hNK DA DB ↦ ?_⟩
  have hS := stoppingTubeSetting_isShift (w := w) (hg := hg) (hle := hle) (mT := mT) hK.le
  set SA := w.stoppingTubeSetting hg hle mT q K hK.le
  set SB := w.stoppingTubeSetting hg hle mT q (K + 1) (hK.le.trans K.le_succ)
  have hrare : SA.cubeSystem.NoConsecutiveRareFrom 0 2 := by
    refine CubeSystem.noConsecutiveRareFrom_zero_two _ ?_
    have := hN₁ (K - 2) (by omega)
    rw [show K - 2 + 2 = K by omega] at this
    exact this
  rw [stoppingTermsSucc, StoppingTerms.hasShiftedLabels_castStep_iff]
  intro ℓ
  obtain ⟨ℓB, hℓB, hagree, hZ⟩ := hS.exists_agreeShifted_of_mem_labels (w.runFamily.isRunData SA)
    (w.runFamily.isRunData SB) (isOperationNumbers_levelTubeSetting _ hmq)
    (w.isWLConstruction.isWLRun.isStageRoomNumbers _)
    (w.isWLConstruction.isWLRun.hasRegularHistories SB)
    (w.isWLConstruction.isWLRun.isShiftWidths hS hrare) (w.flowCoeff hg hle K)
    (w.flowCoeff hg hle (K + 1)) (isHistory_levelTubeSetting _) le_rfl
    (fun j hj ↦ isStepNumbers_levelTubeSetting _ j (hj.trans_eq hS.k_eq.symm)) ℓ.2
  obtain ⟨ℓ'', hℓ'', rfl⟩ := SB.exists_cast_eq_of_mem_labels _ _ _
    (Nat.sub_add_comm (m := 1) hK.le) le_rfl hS.k_eq.ge hℓB
  exact ⟨⟨ℓ'', hℓ''⟩, hagree, hZ⟩

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
