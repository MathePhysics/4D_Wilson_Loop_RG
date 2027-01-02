module

public import CoreLean.WilsonLoop.Proof.FlatProductionSize
public import CoreLean.WilsonLoop.Proof.FlatProductionTransfer

/-!
# Recorded production sizes in the induction for dressed loops — [WL] `sec:assembly`

## Main definitions

* `InductiveStepData.ControlsOldSizes` compares the size on the space of the current step with
  the recorded size for every group of each flat old term.
* `InductiveStepData.HasSizedEndpointOutput` requires the comparison when the new term is flat.
* `TubeSetting.NewSizedLoopFor` asks for the one-term step preserving this comparison.

## Main statements

* `IsInductiveStepSetting.exists_sizedFamily` carries the comparison from the leading forms
  to every step, assuming the one-term step.
* `IsInductiveStepSetting.exists_sizedEndpointFamily` carries both the endpoint choice and
  the size bound in the same family.
* `InductiveStepAt.endpointRegrouping_of_sizedStep` reduces endpoint regrouping to the step
  that preserves both properties at the same thresholds.

## Implementation notes

The comparison used in [WL] `lem:cross-wrapping`(ii) concerns the space of the step. The bound
on the production domain in `IsFullyDressed` alone does not give that comparison. At a flat
successor `controlsProductionSize_flatCarriedData` also needs inclusion of the step spaces
and the size bound for every new group, including those made by the `𝐑`-operation. These
inputs to the one-term step remain to be supplied. The comparison is required only on the
selected forms of terms without large-field regions. On other terms [WL] `lem:cross-wrapping`
treats regular cross groups through the flat term of `prop:old-regions`(ii). The separate
witnesses in `HasEnsembleFlatRegularParts` need not be selected forms.

## References

[WL] `def:dressed-loop`(vii), `lem:space-inclusion`(ii), `lem:cross-wrapping`(ii),
`thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- At step zero even the type of groups is empty (the remark after [WL] `def:dressed-loop`).
In particular the leading forms satisfy the size comparison. -/
theorem FullDressedLoopForm.controlsProductionSize_zero {C : CubeSystem}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
    {t : CoreTerm C G 0} (F : FullDressedLoopForm t γ (d := d)) :
    F.ControlsProductionSize :=
  fun W ↦ Fin.elim0 W.1

namespace ParameterConstants

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} {Λ : ℝ}

namespace ChainRunSetting

variable {PC : ParameterConstants L} {Z : PC.ChainRunSetting G P eMc O Hc}
  {γs : StoppingCouplingBound} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}

/-- On each old term without large-field regions, the sizes recorded at production in
[WL] `def:dressed-loop`(vii) bound the current sizes. Persistence of this comparison
is expected from `lem:space-inclusion`(ii), as in `lem:cross-wrapping`(ii). -/
def InductiveStepData.ControlsOldSizes {n : ℕ} {h : n + 1 ≤ Z.k}
    (D : Z.InductiveStepData Λ γs c q E n h) : Prop :=
  ∀ i, ((Z.density n (Nat.le_of_succ_le h)).term i).label.NoLargeFields →
    (D.oldForm i).ControlsProductionSize

/-- [WL] `cor:dressed-every-step` on a fixed run. Assume the one-term step of
`thm:inductive-step` with the comparison of `def:dressed-loop`(vii) on flat inputs and outputs.
At each successor the input consists of the forms obtained at the preceding step. -/
theorem IsInductiveStepSetting.exists_sizedFamily {rg : RGConstruction G L}
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h), D.ControlsOldSizes →
      ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F ∧
        (D.newTerm.label.NoLargeFields → F.ControlsProductionSize))
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k) :
    ∃ F, Z.setting.IsEnsembleFullyDressedAt rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq c q hZ.isLevel.le E hG n hn F ∧
      ∀ i, ((Z.density n hn).term i).label.NoLargeFields → (F i).ControlsProductionSize :=
  hZ.exists_dressedFamily hκ (fun {_} {t} F ↦ t.label.NoLargeFields → F.ControlsProductionSize)
    (fun _ _ ↦ FullDressedLoopForm.controlsProductionSize_zero _) hs hG n hn

variable {n : ℕ} {h : n + 1 ≤ Z.k}

/-- The endpoint step of [WL] `sec:assembly`. If the new term has no large-field regions,
the output form also satisfies the size bound of `def:dressed-loop`(vii). The separate
flat witness is required to be endpoint. -/
def InductiveStepData.HasSizedEndpointOutput (D : Z.InductiveStepData Λ γs c q E n h) : Prop :=
  ∃ F, Z.IsEndpointForm c D.isLevel.le E D.lieInput D.newNormalisation (n + 1) h D.newIndex F ∧
    Z.HasEndpointFlatRegularPart c D.isLevel.le E D.lieInput D.newNormalisation (n + 1) h
      D.newIndex F ∧ (D.newTerm.label.NoLargeFields → F.ControlsProductionSize)

/-- [WL] `cor:dressed-every-step` with the endpoint choice of `sec:assembly` on all terms
and the size comparison of `def:dressed-loop`(vii) on flat terms. The one-term step
preserving both is assumed here. -/
theorem IsInductiveStepSetting.exists_sizedEndpointFamily {rg : RGConstruction G L}
    (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2)
    (hs : ∀ n h (D : Z.InductiveStepData Λ γs c q E n h),
      D.HasEndpointInputs ∧ D.ControlsOldSizes → D.HasSizedEndpointOutput)
    (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k) :
    ∃ F, Z.IsEndpointFamily c hZ.isLevel.le E hG n hn rg F ∧
      ∀ i, ((Z.density n hn).term i).label.NoLargeFields → (F i).ControlsProductionSize :=
  hZ.exists_invariantFamily (c := c) hκ
    (fun n hn rg F ↦ Z.IsEndpointFamily c hZ.isLevel.le E hG n hn rg F ∧
      ∀ i, ((Z.density n hn).term i).label.NoLargeFields → (F i).ControlsProductionSize)
    (fun n hn κ i F ↦ Z.IsEndpointForm c hZ.isLevel.le E hG κ n hn i F ∧
      Z.HasEndpointFlatRegularPart c hZ.isLevel.le E hG κ n hn i F ∧
      (((Z.density n hn).term i).label.NoLargeFields → F.ControlsProductionSize))
    ⟨_, hZ.isEndpointFamily_zero c hG, fun _ _ ↦ FullDressedLoopForm.controlsProductionSize_zero _⟩
    (fun _ _ _ hF i ↦ ⟨hF.1.stepData hZ hκ i, rfl, rfl, rfl⟩) hs
    (fun _ _ _ hF ↦ ⟨fun i ↦ ⟨(hF i).1, (hF i).2.1⟩, fun i ↦ (hF i).2.2⟩) n hn

/-- Assuming the joint step, reconstruct the inputs of [WL] `thm:inductive-step` on the
given run, keeping the construction and the new term. -/
theorem InductiveStepData.exists_sizedEndpointStepData (D : Z.InductiveStepData Λ γs c q E n h)
    (hs : ∀ n h (A : Z.InductiveStepData Λ γs c q E n h),
      A.HasEndpointInputs ∧ A.ControlsOldSizes → A.HasSizedEndpointOutput) :
    ∃ A : Z.InductiveStepData Λ γs c q E n h,
      (A.HasEndpointInputs ∧ A.ControlsOldSizes) ∧ A.rg = D.rg ∧ A.newIndex = D.newIndex := by
  obtain ⟨F, hf, hsize⟩ := D.isInductiveStepSetting.exists_sizedEndpointFamily
    D.hasRunRecoveredStepFactorsAt hs D.lieInput n (Nat.le_of_succ_le h)
  exact ⟨hf.stepData D.isInductiveStepSetting D.hasRunRecoveredStepFactorsAt D.newIndex,
    ⟨hf, hsize⟩, rfl, rfl⟩

/-- The joint step gives the endpoint output of [WL] `thm:inductive-step` independently of
the caller's old forms, including for runs without prescribed densities or fixed numbers. -/
theorem InductiveStepData.hasEndpointOutput_of_sizedStep (D : Z.InductiveStepData Λ γs c q E n h)
    (hs : ∀ n h (A : Z.InductiveStepData Λ γs c q E n h),
      A.HasEndpointInputs ∧ A.ControlsOldSizes → A.HasSizedEndpointOutput) :
    D.HasEndpointOutput := by
  obtain ⟨A, hin, hrg, hi⟩ := D.exists_sizedEndpointStepData hs
  have hout := hs n h A hin
  unfold InductiveStepData.HasSizedEndpointOutput InductiveStepData.newNormalisation at hout
  rw [hrg, hi] at hout
  exact hout.imp fun _ hf ↦ ⟨hf.1, hf.2.1⟩

end ChainRunSetting

namespace TubeSetting

/-- [WL] `thm:inductive-step` with the size comparison of `def:dressed-loop`(vii) on flat
terms at both steps. One family and one stopping bound serve all steps. -/
def NewSizedLoopFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    InductiveStepAt C P eMc O Hc Λ J I c fun D ↦ D.ControlsOldSizes →
      ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F ∧
        (D.newTerm.label.NoLargeFields → F.ControlsProductionSize)

variable {C : PreCouplingConstants L} {J : DensityConstructionConstants → Prop}
  {I : FixedNumbers G L → Prop}

/-- Forget the size bound on the output of [WL] `thm:inductive-step`, retaining the input
condition and the common choice of constants. -/
theorem NewSizedLoopFor.newLoop_of_controlsOldSizes
    (hs : NewSizedLoopFor C P eMc O Hc Λ J I) :
    ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
      InductiveStepAt C P eMc O Hc Λ J I c fun D ↦ D.ControlsOldSizes →
        ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F := by
  obtain ⟨c, hc, h⟩ := hs
  exact ⟨c, hc, h.mono fun _ hD hsize ↦ (hD hsize).imp fun _ hF ↦ ⟨hF.1, hF.2.1⟩⟩

/-- [WL] `sec:assembly`: assume regrouping and a sized endpoint successor on the joint
inputs. Reconstruct the old forms on this run, then transfer the regrouping at the prescribed
new index. The stopping bound, class constants and range of couplings are unchanged. -/
theorem InductiveStepAt.endpointRegrouping_of_sizedStep
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀}
    (hs : InductiveStepAt C P eMc O Hc Λ J I c fun D ↦
      D.HasEndpointInputs ∧ D.ControlsOldSizes → D.HasEndpointRegrouping ∧
        D.HasSizedEndpointOutput) :
    InductiveStepAt C P eMc O Hc Λ J I c fun D ↦
      D.HasEndpointInputs → D.HasEndpointRegrouping := by
  obtain ⟨γs, hs⟩ := hs
  refine ⟨γs, ?_⟩
  filter_upwards [hs] with γ hs hγ Z hd q E n h D _
  specialize hs hγ Z hd q E
  obtain ⟨A, hin, hrg, hi⟩ := D.exists_sizedEndpointStepData fun j hj B hB ↦ (hs j hj B hB).2
  exact (hs n h A hin).1.transfer D hrg hi

end TubeSetting

end ParameterConstants

end CoreLean.WilsonLoop
