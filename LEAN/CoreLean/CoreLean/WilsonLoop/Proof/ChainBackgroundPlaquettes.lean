module

public import CoreLean.WilsonLoop.Core.ChainNewLabelBackground
public import CoreLean.WilsonLoop.Proof.PlaquetteHistories
public import CoreLean.WilsonLoop.Proof.TermDataRuns

/-!
# The plaquettes of the backgrounds at an operation — `prop:history-regular`(ii)

The operation `𝐑` of the order `n + 1` acts in the run of a history on the terms of the fresh
density `F_{n+1} T ϱ^h_n`.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the remark after
`prop:membership-background`) uses `eq:layer-plaquettes-all` for the background `U^{(0)}` of such a
term, "a term before the operation": its data have a history, and the test function of the label
does not vanish at them.  This file proves that bound for the terms of the runs.  In
`lem:component-hypotheses`(ii) it is the bound of the plaquettes of the configuration `c₁` at the
new background.  The same proposition for the new label bounds the plaquettes of the new background
itself, the bound (E1) of the gauge field there.

## Main statements

* `ParameterConstants.TubeSetting.layerPlaquettesLE_backgroundField_fresh`: at the fields at which
  the integrand of `τ_{t,𝒳}` does not vanish, `A_j(U^{(0)}) ≤ K_b ε̄_j` for all `j ≤ n + 1`.
* `ParameterConstants.TubeSetting.layerPlaquettesLE_of_chainNewMember_fresh`: `A_j(U_n) ≤ K_b ε̄_j`
  for the new background there, at the fields after the operation at which the tests of the
  operation pass and the test function of the new label does not vanish.

## References

* Core, `prop:history-regular`(ii), `eq:layer-plaquettes-all`, `prop:membership-background`,
  `lem:component-hypotheses`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {Hc : HistoryPlaquetteConstants}

/-- **The data of a term before the operation have a history** (Core, `def:history`,
`def:density`(iv)): along the run of a history of the tube, at the fields of a term `t` of
`F_{n+1} T ϱ^h_n` at which the integrand does not vanish, the data of `t` have a history, and the
test function of the label does not vanish at them. -/
theorem hasHistory_data_fresh (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t : CoreTerm S.cubeSystem G (n + 1)} (ht : t ∈ Set.range (S.historyFresh 𝔇 β x hn).term)
    {y : t.Field} (hy : t.integrand y ≠ 0) :
    t.formation.HasHistory 𝔇.c.historyNumbers (t.data y) ∧
      𝔇.c.historyTests.labelTest t.label (t.data y (n + 1)) ≠ 0 := by
  obtain ⟨i, rfl⟩ := ht
  obtain ⟨hhist, hχ⟩ :=
    S.hasHistorySupport_fresh_historyDensity 𝔇 β x hR hop hx hn hnum i y hy
  exact ⟨𝔇.hasHistories_fresh (S.stateLocal_historyForm 𝔇 β x n hn.le)
    (S.hasHistories_historyDensity 𝔇 β x hn.le) _ i y hhist,
    by rwa [(𝔇.stateLocal_freshForm (S.stateLocal_historyForm 𝔇 β x n hn.le) hn _ i).data_self y]⟩

/-- **The plaquettes of the background of a term before the operation** (Core,
`eq:layer-plaquettes-all`, the remark after `prop:membership-background`): along the run of a
history of the tube, at the fields of a term `t` of `F_{n+1} T ϱ^h_n` at which the integrand of
`τ_{t,𝒳}` does not vanish, the background `U^{(0)}` of the label of `t` at the data of `t` satisfies
`A_j(U^{(0)}) ≤ K_b ε̄_j` in every layer `j ≤ n + 1`. -/
theorem layerPlaquettesLE_backgroundField_fresh (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hP : S.HasPlaquetteHistories 𝔇 Hc) {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t : CoreTerm S.cubeSystem G (n + 1)} (ht : t ∈ Set.range (S.historyFresh 𝔇 β x hn).term)
    {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
    {T 𝒳 : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field}
    (hy : (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s T 𝒳).integrand y ≠ 0) :
    t.label.LayerPlaquettesLE
      (t.label.backgroundField (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling).𝔱 (t.data y)) fun j ↦
      Hc.Kb 𝔇.c.minimiser.B₃ *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
  rw [CoreTerm.integrand_rDecompositionTerm] at hy
  obtain ⟨hV, hχ⟩ := hasHistory_data_fresh hR hop hx hn hnum ht (left_ne_zero_of_mul hy)
  exact hP.historyLayerPlaquettes hR _ _ _ n.succ_pos hV hχ

/-- **The plaquettes of the new background at a term before the operation** (Core,
`eq:layer-plaquettes-all`, as used in `lem:component-hypotheses`(ii)): along the run of a history of
the tube, let `y` be a field of a term `t` of `F_{n+1} T ϱ^h_n` at which the integrand of `τ_{t,𝒳}`
does not vanish, let `V_n` be `V''` off the boxes for the data of `t` at `y`, let the tests of the
operation pass at `V_n`, and let the test function of the new label not vanish at the new data.
Then every gauge field `U` which continues the new background `U_n` satisfies `A_j(U) ≤ K_b ε̄_j` in
every layer `j ≤ n + 1` of the new label.  The integrals over the old fields give such fields `V_n`
(`DensityTerm.ComponentForm.ROperationData.isOperationField_smul`). -/
theorem layerPlaquettesLE_of_chainNewMember_fresh (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hP : S.HasPlaquetteHistories 𝔇 Hc) {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t : CoreTerm S.cubeSystem G (n + 1)} (ht : t ∈ Set.range (S.historyFresh 𝔇 β x hn).term)
    {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
    {T 𝒳 : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field}
    (hy : (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s T 𝒳).integrand y ≠ 0)
    {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
    {Vn : GField G (S.cubeSystem.cellNum (n + 1))}
    (hVn : t.label.EqOffTreatedBoxes (𝔇.op (n + 1)).toOperationParams ρ.treated
      (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)) Vn)
    (hT : 𝔇.c.historyNumbers.OperationTestsPass ρ Vn)
    (hχ : 𝔇.c.historyTests.labelTest
      (t.label.rLabel ρ (S.cubeSystem.lt_L_mul_R_of_le_L 𝔇.hL (n + 1)))
        (ρ.newData (t.data y) Vn (n + 1)) ≠ 0)
    {U : GField G S.cubeSystem.size}
    (hU : SupportField.restrict (t.label.chainNewSupport ρ.treated) U =
      ρ.chainNewMember (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
        (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)) Vn) :
    (t.label.rLabel ρ (S.cubeSystem.lt_L_mul_R_of_le_L 𝔇.hL (n + 1))).LayerPlaquettesLE U fun j ↦
      Hc.Kb 𝔇.c.minimiser.B₃ *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
  rw [CoreTerm.integrand_rDecompositionTerm] at hy
  obtain ⟨hV, hχt⟩ := hasHistory_data_fresh hR hop hx hn hnum ht (left_ne_zero_of_mul hy)
  exact (hP.historyLayerPlaquettes hR).of_chainNewMember rfl 𝔇.hL n.succ_ne_zero hV hχt hρ hVn hT
    hχ hU

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
