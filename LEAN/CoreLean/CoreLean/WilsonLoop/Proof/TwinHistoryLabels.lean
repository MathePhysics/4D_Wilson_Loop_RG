module

public import CoreLean.WilsonLoop.Core.BoxUnion
public import CoreLean.WilsonLoop.Core.ReplayedTermsBirth
public import CoreLean.WilsonLoop.Core.TwinTerms
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels
public import CoreLean.WilsonLoop.Proof.TwinBirthMap
public import CoreLean.WilsonLoop.Proof.TwinBirthLabels

/-!
# The terms of run B with the trivial extra step are matched — Supplement `S-lem:matched-terms`

Supplement `S-lem:matched-terms` (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`) says that
matching is a bijection between the terms of the density `ϱ^A_n` of run A and the terms of
`ϱ^B_{n+1}` of run B whose choices at the extra step are trivial.
`TubeSetting.IsShift.exists_areMatched` (`Proof/MatchedHistoryLabels.lean`) matches every term of
run A with a term of run B.  This file matches every term of run B whose extra step is trivial with
a term of run A (`TubeSetting.IsShift.exists_areMatched_of_succ`), by the induction over the orders
read backwards (`Core/TwinTerms.lean`).

It also proves the step from the labels of run B to its terms which the second half of [WL]
`lem:matched-decomposition` needs (`TubeSetting.exists_isTrivialAtFirstStep_of_mem_labels`: a
label without large fields at the extra step, with no relic region of a scale at which the
operation is of an old order `≤ 1`, is the label of a term whose extra step is trivial). Terms on
which an operation of old order `1` has acted use the birth map
(`TubeSetting.exists_isTrivialAtFirstStep_of_not_plainOn`). A term on which no such
operation has acted is replayed from the scale `2` on by a term whose first step is trivial
(`TubeSetting.exists_replaysFrom_historyDensity`, `Core/ReplayedTerms.lean`); that uses
`TubeSetting.hasROperationData_historyDensity`, for the numbers `TubeSetting.IsStageRoomNumbers`.

## Main statements

* `ParameterConstants.TubeSetting.label_historyDensity_one_eq_top`: the terms of `ϱ^B_1` with the
  trivial extra step carry the label without large fields.
* `ParameterConstants.TubeSetting.IsShift.exists_areMatched_of_succ`: **Supplement
  `S-lem:matched-terms`, from run B to run A**: every term of `ϱ^B_{n+1}` whose extra step is
  trivial is matched with a term of `ϱ^A_n`.
* `ParameterConstants.TubeSetting.exists_replaysFrom_historyDensity`: the terms of a run on which
  no operation of an old order `h < e` has acted are replayed from the scale `e` on by terms with
  trivial choices below `e`.
* `ParameterConstants.TubeSetting.exists_isTrivialAtFirstStep_of_plainOn`,
  `ParameterConstants.TubeSetting.exists_isTrivialAtFirstStep_of_not_plainOn` cover the
  terms without and with a mark of an operation of the old order `1`.
* `ParameterConstants.TubeSetting.exists_isTrivialAtFirstStep_of_mem_labels`: **[WL]
  `lem:matched-decomposition`, last sentence, for the labels of one run**, reduced to
  `exists_isTrivialAtFirstStep_of_not_plainOn`.

## Implementation notes

* **The hypotheses.**  The induction from run B to run A forms the terms of run A, so it asks of
  run A what `TubeSetting.IsShift.exists_areMatched` asks of run B: the step data of the
  construction at every step and no term dropped by the operations.  Of run B it asks the run data
  (which pin the depths) and the widths.
* **The labels and the terms.**  The Lean run is in the first indexing of the Core
  (`lem:operation-gluing`): a treatment of the first class keeps the choices of the term, and terms
  with the same label are merged in the labelled terms (`StoppingTerms`). For the label version
  of [WL] `lem:matched-decomposition`, `exists_isTrivialAtFirstStep_of_mem_labels` seeks a
  representative of the same label whose extra step was trivial.

## References

* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* [WL] `lem:matched-decomposition`, `lem:shared-parameters`.
* Core `def:treated-components`, the new label after `lem:r-integrals`, `lem:operation-gluing`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace ParameterConstants

variable {L : ℕ} {PC : ParameterConstants L} {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  [NeZero N]

namespace TubeSetting

variable {S S' : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}

/-- **The terms of `ϱ_1` whose first step is trivial carry the label without large fields**
(Supplement `S-def:matched-terms`(i): the trivial extra step of run B): the marks of the first step
cover the remaining large fields by `RunData.retainsWindow_run`. -/
theorem label_historyDensity_one_eq_top (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (h1 : 0 + 1 ≤ S.k)
    (t : (S.historyDensity 𝔇 β x (0 + 1) h1).Index)
    (ht : CubeSystem.IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x (0 + 1) h1 t)) :
    ((S.historyDensity 𝔇 β x (0 + 1) h1).term t).label = Label.top _ (0 + 1) h1 := by
  have hw := 𝔇.retainsWindow_run (H := 1) (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) 1 h1 (fun j hj _ ↦ ((𝔇.op j).oldOrder_le j).trans hj) t 1 le_rfl le_rfl
  refine Label.noLargeFields_iff_eq_top.1 (Label.noLargeFields_iff_Z_eq_empty.2
    (Finset.eq_empty_of_forall_notMem fun y hy ↦ ?_))
  have hm : y ∈ CubeSystem.stepSites (S.historyMarks 𝔇 β x 1 h1 t) (0 + 1) :=
    (Finset.mem_sdiff.1 (hw.1 hy)).1
  have he : CubeSystem.markAt (S.historyMarks 𝔇 β x 1 h1 t) (0 + 1) y = .trivial :=
    (CubeSystem.markAt_succ_of_lt (Nat.zero_lt_succ 0)).trans (ht _ rfl)
  have hfalse : true = false := (congrArg Density.HistoryMark.inΛ he.symm).trans
    (CubeSystem.mem_stepSites.1 hm)
  contradiction

/-- **Supplement `S-lem:matched-terms` for the terms, from run B to run A, at every order**: for
the tube settings `S` of run A and `S'` of run B, run data of the two tubes whose operations have
the same widths at the shared scales where that of run A is active, under which run A has the step
data of the construction at every step and drops no term in the operations, and histories `x`,
`x'` of the two tubes, every term of the density `ϱ^B_{n+1}` of run B whose extra step is trivial
(`CubeSystem.IsTrivialAtFirstStep`) is matched with a term of `ϱ^A_n` (`Density.AreMatched`).

By induction over the orders: at the order `0` the term of run B carries the label without large
fields (`label_historyDensity_one_eq_top`); then the operation
(`Density.exists_areMatched_rCoreMeanOn_of_succ`) and the step
(`Density.exists_areMatched_stepOpt_of_succ`) read backwards, with the same data in the two runs
where the operation of run A is active (`TubeSetting.IsShift.toOperationParams_succ`), and of the
old order `1` in run B where that of run B is active and that of run A is not
(`TubeSetting.IsShift.oldOrder_succ_eq_one`). -/
theorem IsShift.exists_areMatched_of_succ [ConnectedSpace G.carrier] (h : S.IsShift S')
    (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇') (hop : S.IsOperationNumbers 𝔇)
    (hroom : S.IsStageRoomNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇) (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ)
    {x x' : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) :
    ∀ {n : ℕ} (hn : n ≤ S.k), (∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      ∀ t' : (S'.historyDensity 𝔇' β' x' (n + 1)
        ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).Index,
        CubeSystem.IsTrivialAtFirstStep .trivial (S'.historyMarks 𝔇' β' x' (n + 1) _ t') →
        ∃ t : (S.historyDensity 𝔇 β x n hn).Index,
          Density.AreMatched (S.historyMarks 𝔇 β x n hn) (S'.historyMarks 𝔇' β' x' (n + 1) _) t t'
  | 0, hn, _, t', ht' =>
    ⟨PUnit.unit, Density.areMatched_of_ord_eq_zero _ _ _
      (label_historyDensity_one_eq_top S' 𝔇' β' x' _ t' ht')⟩
  | n + 1, hn, hnum, t', ht' => by
    have ih := h.exists_areMatched_of_succ hR hR' hop hroom hreg hw β β' (x' := x') hx
      (Nat.le_of_succ_le hn) fun j hj ↦ hnum j (by omega)
    obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
      (S.exists_isConstruction_historyDensity 𝔇 β x hR hn (hnum n (by omega)))
    have hn' := (Nat.succ_le_succ hn).trans_eq h.k_eq.symm
    let f := S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)
    let f' := S'.historyForm 𝔇' β' x' (n + 1) (Nat.le_of_succ_le hn')
    let m := S.historyMarks 𝔇 β x n (Nat.le_of_succ_le hn)
    let m' := S'.historyMarks 𝔇' β' x' (n + 1) (Nat.le_of_succ_le hn')
    let a := historyCoeff β x n
    let a' := historyCoeff β' x' (n + 1)
    obtain ⟨t, hm⟩ := Density.exists_areMatched_rCoreMeanOn_of_succ h.cubeSystem
      (𝔥 := 𝔇.freshMarks f hn m a) (𝔥' := 𝔇'.freshMarks f' hn' m' a') (fun i' hi' ↦ by
        obtain ⟨i, hi⟩ := Density.exists_areMatched_stepOpt_of_succ h.cubeSystem ih
          (σ := 𝔇.stepData (S.historyForm 𝔇 β x n _) hn) (by rw [hσ]; rfl)
          (𝔇'.stepData f' hn') a a' i' hi'
        exact ⟨i, hi.agreeShifted, hi.Z_one, hi.marks⟩)
      (by omega) (fun ha ↦ h.toOperationParams_succ hR hR' hw hn ha)
      (fun ha ha' ↦ h.oldOrder_succ_eq_one hR hR' ha ha')
      (𝔇.nextData f hn m a) (𝔇'.nextData f' hn' m' a')
      (S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg hn) 𝔇.hL 𝔇'.hL
      (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).couplings.coupling)
      (𝔇'.c.stageNumbers
        (S'.historyDensity 𝔇' β' x' (n + 1) (Nat.le_of_succ_le hn')).couplings.coupling)
      𝔇.s 𝔇'.s 𝔇.c 𝔇'.c 𝔇.c.𝔱 𝔇'.c.𝔱 t' ht'
    exact ⟨t, hm.agreeShifted, hm.Z_one, hm.marks⟩

/-- **The terms of a run are replayed from the scale `e` on** (`Density.ReplaysFrom`) by terms
whose choices below `e` are trivial, as long as no operation of an old order `h < e` has acted on
them (`Density.OperationMarks.PlainOn`): for a tube setting with run data under which the run
drops no term in the operations, every term of `ϱ_n` whose marks carry no mark of an operation of
an old order below `e` has a term of `ϱ_n` which has no large fields and trivial marks below `e` and
the same label and marks from `e` on.

By induction over the orders, with the step (`Density.exists_replaysFrom_stepOpt`: below `e` the
trivial index, at `e` the region of large fields of the term born at the step `e`, above `e` the
index with the same sets) and the operation (`Density.exists_replaysFrom_rCoreMeanOn`). -/
theorem exists_replaysFrom_historyDensity [ConnectedSpace G.carrier] (e : ℕ) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇) (hreg : S.HasRegularHistories 𝔇)
    (β : ℕ → (ℕ → ℝ) → ℝ)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) :
    ∀ {n : ℕ} (hn : n ≤ S.k), (∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      ∀ t, Density.OperationMarks.historyMark.PlainOn {j | (𝔇.op j).oldOrder j < e}
        (S.historyMarks 𝔇 β x n hn t) →
        ∃ t', Density.ReplaysFrom e (S.historyMarks 𝔇 β x n hn) t' t
  | 0, _, _, t, _ => ⟨t, Density.replaysFrom_self_of_ord_eq_zero _ t⟩
  | n + 1, hn, hnum, t, ht => by
    have ih := exists_replaysFrom_historyDensity e hR hop hroom hreg β hx (Nat.le_of_succ_le hn)
      fun j hj ↦ hnum j (by omega)
    let f := S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)
    let m := S.historyMarks 𝔇 β x n (Nat.le_of_succ_le hn)
    let a := historyCoeff β x n
    obtain ⟨t', hr⟩ := Density.exists_replaysFrom_rCoreMeanOn (𝔥 := 𝔇.freshMarks f hn m a)
      (O := {j | (𝔇.op j).oldOrder j < e}) (e := e) (fun i hi ↦ by
        obtain ⟨i', hr⟩ := Density.exists_replaysFrom_stepOpt ih (𝔇.stepData f hn) a i hi
        exact ⟨i', hr.agreeFrom, hr.Z_eq_empty, hr.marks, hr.isTrivialBelow⟩)
      (Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _) (fun _ h ↦ h)
      (𝔇.nextData f hn m a)
      (S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg hn)
      𝔇.hL (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).couplings.coupling)
      𝔇.s 𝔇.c 𝔇.c.𝔱 t ht
    exact ⟨t', hr.agreeFrom, hr.Z_eq_empty, hr.marks, hr.isTrivialBelow⟩

/-- **The term of `ϱ_{n+1}` whose first step is trivial, for a term on which no operation of the old
order `1` has acted**: the term which replays it from the scale `2` on
(`exists_replaysFrom_historyDensity`) has the same label if the term has no large fields at the
scale `1` (`Label.AgreeFrom.eq_of_Z_eq_empty`). -/
theorem exists_isTrivialAtFirstStep_of_plainOn [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇) (hreg : S.HasRegularHistories 𝔇)
    (β : ℕ → (ℕ → ℝ) → ℝ)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j < n + 1, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t : (S.historyDensity 𝔇 β x (n + 1) hn).Index}
    (ht : Density.OperationMarks.historyMark.PlainOn {j | (𝔇.op j).oldOrder j < 2}
      (S.historyMarks 𝔇 β x (n + 1) hn t))
    (hZ : ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label.Z 1 = ∅) :
    ∃ t', ((S.historyDensity 𝔇 β x (n + 1) hn).term t').label =
        ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label ∧
      CubeSystem.IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x (n + 1) hn t') := by
  obtain ⟨t', ht'⟩ := exists_replaysFrom_historyDensity 2 hR hop hroom hreg β hx hn hnum t ht
  exact ⟨t', ht'.agreeFrom.eq_of_Z_eq_empty le_rfl hZ (ht'.Z_eq_empty 1 one_lt_two (by omega)),
    CubeSystem.isTrivialBelow_two_iff.1 ht'.isTrivialBelow⟩

/-- **[WL] `lem:matched-decomposition`, last sentence, for the terms on which an operation of the
old order `1` has acted**: the case of `exists_isTrivialAtFirstStep_of_mem_labels` which
`exists_isTrivialAtFirstStep_of_plainOn` leaves, a term whose marks carry the mark of an
operation of an old order `h ≤ 1` (Core `lem:operation-gluing`).

Such an operation, at an order `j`, found a component `E` of the old order `1` which it could treat,
and marked the slots of its order in `E` with its answers (Core `lem:operation-gluing`): it left
`E`, or treated it in the first or in the second class.  The proof replays the term by a
twin (`Density.ReplaysWith`) which makes the trivial first step and performs no operation of the old
order `1`, and in which the large fields of `E` are born later, at the birth scale `j` or `j + 1`
after the last such operation on `E`, and elsewhere at the scale `2` (`CubeSystem.birthMap`).  The
birth scale on `E` (`CubeSystem.birthOrder`) is `j + 1` if `E` was treated in the first class, or if
no other component of the order `j` joins `E` at the step `j + 1` (`CubeSystem.Fuses`); otherwise it
is `j`.  It is not the old order `h` of a later treatment of `E`:
with such a birth the twin can have small and old components which the term has not, at the
operations between.  The steps keep the relation (`Density.exists_replaysWith_stepOpt`), if at
every order the sites whose large fields are not yet born are separated from the other large fields
of the term (`Label.IsUnbornRegion`).  For the large fields which the marks record this is
`CubeSystem.RecordsBirths.lt_birthMap_of_near`, by the freeness (v) of `def:treated-components`.
The recorded step regions identify the fresh large fields. At old orders `h ≥ 2`,
`birthMap_compatible` gives the same marked components and the replay copies the
operation. By `hZ` and `hrel`, every such `E` has been erased by the end of the run. In
particular a second-class relic at `j` must have been absorbed by a later treatment. Thus the
two labels are trivial below birth and equal (`label_eq_of_replaysWith_birthMap`). -/
theorem exists_isTrivialAtFirstStep_of_not_plainOn [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇)
    (β : ℕ → (ℕ → ℝ) → ℝ) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hnum : ∀ j < n + 1, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t : (S.historyDensity 𝔇 β x (n + 1) hn).Index}
    (ht : ¬Density.OperationMarks.historyMark.PlainOn {j | (𝔇.op j).oldOrder j < 2}
      (S.historyMarks 𝔇 β x (n + 1) hn t))
    (hZ : ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label.Z 1 = ∅)
    (hrel : ∀ r ∈ ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label.relics,
      2 ≤ (𝔇.op r.1).oldOrder r.1) :
    ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label.NoLargeFields ∨
      ∃ t', ((S.historyDensity 𝔇 β x (n + 1) hn).term t').label =
          ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label ∧
        CubeSystem.IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x (n + 1) hn t') := by
  -- Replay applies even to plain histories. Here it gives the second disjunct directly.
  have _ := ht
  obtain ⟨t', hr⟩ := exists_replaysWith_historyDensity (β := β) (hn := hn) hR
    (fun j hj ↦ S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg (hj.trans hn))
    t (birthMap_compatible hR hop hreg hx hnum t) le_rfl t (fun _ _ ↦ rfl)
  refine .inr ⟨t', label_eq_of_replaysWith_birthMap hR hop hreg hx hnum hr hZ hrel,
    CubeSystem.isTrivialBelow_two_iff.1 ?_⟩
  intro q hq
  obtain ⟨y, hy⟩ := q.sites_nonempty
  exact hr.marks_isTrivialBelowAt q y hy (hq.trans_le CubeSystem.two_le_birthMap)

/-- **The label version of [WL] `lem:matched-decomposition` for one run.** Suppose the run
has the step data of the construction at every step and drops no term in the operations.
Consider a label of `ϱ_{n+1}` with `Z_1 = ∅` and no relic of a scale at which the operation
has old order `≤ 1`. It is the label without large fields or the label of a term whose first
step is trivial (`CubeSystem.IsTrivialAtFirstStep`).

In [WL] `lem:matched-decomposition` a component descended from the extra step keeps birth
zero through a treatment of the second class (Supplement `S-def:matched-terms`(iii)).
In the first indexing of the Core (`lem:operation-gluing`), a treatment at order `m` erases
the earlier large-field regions inside the treated component `X` (the new label after
`lem:r-integrals`). The label can therefore have `Z_1 = ∅` even for a nontrivial first step.
To find a representative with trivial first step, distinguish the class of the treatment
and the old order `h_m` of the operation at `m`.

* **first class** (any `h_m`): the operation sets `Ω_j ⊇ X`, `Λ_j ⊇ X`, `S_j ∩ X = ∅` at the
  scales `j ≤ m`, so the label is that of the term formed without the region; removing `X` frees no
  component which was not free, since the freeness (v) is symmetric in the pair;
* **second class with `h_m = 1`**: the treatment leaves a relic of the old order `1`, which `hrel`
  excludes (a later operation which absorbs that relic falls under one of the other two cases at
  the later order);
* **second class with `h_m ≥ 2`**: the label keeps `X`, `S_m ∩ X` and the relic `(m, X)`, and it is
  the label of a twin term in which the region is born at a later step than the first: at the step
  `2` if no operation of the old order `1` has acted in `X` before, and otherwise at the birth scale
  described at `exists_isTrivialAtFirstStep_of_not_plainOn`.

A term on which no operation of the old order `1` has acted is replayed from the scale `2` on by a
term whose first step is trivial (`exists_isTrivialAtFirstStep_of_plainOn`), whatever the
treatments of the old orders `h ≥ 2`: the operations read the label and the marks at the scales
`j ≥ h` only, and the region of large fields of the scale `2` is born at the step `2`
(`Label.newRegions_subset_of_Zp_subset`).
The terms on which such an operation has acted, where the first class and the relics of the old
order `1` enter, are `exists_isTrivialAtFirstStep_of_not_plainOn`. -/
theorem exists_isTrivialAtFirstStep_of_mem_labels [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇) (hreg : S.HasRegularHistories 𝔇)
    (β : ℕ → (ℕ → ℝ) → ℝ)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j < n + 1, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {ℓ : Label S.cubeSystem (n + 1)} (hℓ : ℓ ∈ (S.historyDensity 𝔇 β x (n + 1) hn).labels)
    (hZ : ℓ.Z 1 = ∅) (hrel : ∀ r ∈ ℓ.relics, 2 ≤ (𝔇.op r.1).oldOrder r.1) :
    ℓ.NoLargeFields ∨ ∃ t, ((S.historyDensity 𝔇 β x (n + 1) hn).term t).label = ℓ ∧
      CubeSystem.IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x (n + 1) hn t) := by
  rcases hℓ with hℓ | ⟨t, rfl⟩
  · exact .inl hℓ
  by_cases ht : Density.OperationMarks.historyMark.PlainOn {j | (𝔇.op j).oldOrder j < 2}
    (S.historyMarks 𝔇 β x (n + 1) hn t)
  · exact .inr (exists_isTrivialAtFirstStep_of_plainOn hR hop hroom hreg β hx hn hnum ht hZ)
  · exact exists_isTrivialAtFirstStep_of_not_plainOn hR hop hroom hreg β hx hn hnum ht hZ hrel

end TubeSetting

end ParameterConstants

end WilsonLoop

end CoreLean
