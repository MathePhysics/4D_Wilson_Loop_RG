module

public import CoreLean.WilsonLoop.Core.MatchedTerms
public import CoreLean.WilsonLoop.Proof.OperationData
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
* `ParameterConstants.TubeSetting.IsShift.exists_areMatched`: **Supplement `S-lem:matched-terms`**
  for the terms, at every order: every term of `ϱ^A_n` is matched with a term of `ϱ^B_{n+1}`
  (`Density.AreMatched`, `Core/MatchedTerms.lean`), by induction over the orders.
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

/-- **Supplement `S-lem:matched-terms` for the terms, at every order**: for the tube settings `S`
of run A and `S'` of run B, run data of the two tubes whose operations have the same widths at the
shared scales where that of run A is active, under which both runs have the step data of the
construction at every step and drop no term in the operations, and histories `x`, `x'` of the two
tubes, every term of the density `ϱ^A_n` of run A is matched with a term of `ϱ^B_{n+1}` of run B
(`Density.AreMatched`): their labels and their marks agree at the shared scales, and the label of
run B has no large field at the extra step.

By induction over the orders: at the order `0` the term of run B with the trivial extra step
(`Density.exists_label_term_stepOpt_eq_top`); then the step (`Density.exists_areMatched_stepOpt`)
and the operation (`Density.exists_areMatched_rCoreMeanOn`), whose data are the same in the two runs
where that of run A is active (`TubeSetting.IsShift.toOperationParams_succ`), and of the old order
`1` in run B where that of run B is active and that of run A is not
(`TubeSetting.IsShift.oldOrder_succ_eq_one`). -/
theorem IsShift.exists_areMatched [ConnectedSpace G.carrier] (h : S.IsShift S') (hR : S.IsRunData 𝔇)
    (hR' : S'.IsRunData 𝔇') (hop' : S'.IsOperationNumbers 𝔇') (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ) {x x' : ℕ → ℝ}
    (hx' : S'.tube.IsHistory S'.K S'.k x') :
    ∀ {n : ℕ} (hn : n ≤ S.k), (∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j) →
      ∀ t : (S.historyDensity 𝔇 β x n hn).Index, ∃ t' : (S'.historyDensity 𝔇' β' x' (n + 1)
        ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).Index,
        Density.AreMatched (S.historyMarks 𝔇 β x n hn) (S'.historyMarks 𝔇' β' x' (n + 1) _) t t'
  | 0, hn, hnum', t => by
    have h1 : 0 + 1 ≤ S'.k := (Nat.succ_le_succ hn).trans_eq h.k_eq.symm
    obtain ⟨σ, -, hσ⟩ := 𝔇'.exists_stepData_eq_some
      (S'.exists_isConstruction_historyDensity 𝔇' β' x' hR' h1 (hnum' 0 (Nat.zero_lt_one)))
    obtain ⟨i, hi⟩ := Density.exists_label_term_stepOpt_eq_top
      (σ := 𝔇'.stepData (S'.historyForm 𝔇' β' x' 0 _) h1) (by rw [hσ]; rfl) (historyCoeff β' x' 0)
      (((S'.historyDensity 𝔇' β' x' 0 (Nat.le_of_succ_le h1)).term
        PUnit.unit).label.eq_top_of_ord_zero)
    obtain ⟨p, hp⟩ := Density.exists_label_term_rCoreMeanOn_eq_top (𝔇'.nextData _ h1 _ _) _ _ _
      _ _ _ (S'.hasROperationData_historyDensity 𝔇' β' x' hR' hop' hx' hreg' h1
        fun j hj ↦ hnum' j (by omega)) hi
    exact ⟨p, Density.areMatched_of_ord_eq_zero _ _ t hp⟩
  | n + 1, hn, hnum', t => by
    have hk' : n + 1 + 1 ≤ S'.k := (Nat.succ_le_succ hn).trans_eq h.k_eq.symm
    have ih := h.exists_areMatched hR hR' hop' hreg' hw β β' (x := x) hx' (Nat.le_of_succ_le hn)
      fun j hj ↦ hnum' j (by omega)
    obtain ⟨σ, -, hσ⟩ := 𝔇'.exists_stepData_eq_some
      (S'.exists_isConstruction_historyDensity 𝔇' β' x' hR' hk' (hnum' (n + 1) (by omega)))
    exact Density.exists_areMatched_rCoreMeanOn h.cubeSystem
      (Density.exists_areMatched_stepOpt h.cubeSystem ih _
        (σ' := 𝔇'.stepData (S'.historyForm 𝔇' β' x' (n + 1) _) hk') (by rw [hσ]; rfl) _ _)
      (fun ha ↦ h.toOperationParams_succ hR hR' hw hn ha)
      (fun ha ha' ↦ h.oldOrder_succ_eq_one hR hR' ha ha') _ (𝔇'.nextData _ hk' _ _)
      (S'.hasROperationData_historyDensity 𝔇' β' x' hR' hop' hx' hreg' hk'
        fun j hj ↦ hnum' j (by omega)) _ _ _ _ _ _ _ _ _ _ t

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
    (hop' : S'.IsOperationNumbers 𝔇') (hreg' : S'.HasRegularHistories 𝔇')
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
  · obtain ⟨t', ht'⟩ := h.exists_areMatched hR hR' hop' hreg' hw β β' hx' hn hnum' t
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
