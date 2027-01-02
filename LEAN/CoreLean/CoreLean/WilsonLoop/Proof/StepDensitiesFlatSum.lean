module

public import CoreLean.WilsonLoop.Proof.InductiveStepAssembly
public import CoreLean.WilsonLoop.Proof.SummedEndpointContinuity
import CoreLean.WilsonLoop.Proof.FlatSumJointLaw

/-!
# The step densities give the continuous flat sum on a chain run — [WL] `eq:flat-value-ratio`

The words of a chain run are quotients by the density, at the trivial field, of the part with the
label of `ℓ₀`. The evaluations of these words ask for a representative of this density which is
continuous there (`TubeSetting.HasContinuousFlatSum`). The densities of [WL] `thm:densities` on the
run (`ChainRunSetting.HasStepDensities`) contain a run of the Core with the same joint laws, and
this run supplies the representative.

## Main statements

* `ChainRunSetting.HasStepDensities.hasContinuousFlatSum`: the flat sum of every order of the run
  has a representative continuous at the trivial field.
* `ChainRunSetting.HasDataOn.hasContinuousFlatSum`: the same on every torus with the data of a
  construction.
* `ChainRunSetting.IsSummedEndpointFamily.conditionalWord_eq_summedLoop_of_hasStepDensities`: the
  conditional word is the value of the summed loop at the trivial field, from the densities.

## References

* [WL] `thm:densities`, `eq:flat-value-ratio`, `lem:flat-values`; Supplement `prop:flat-values`.
* Core `thm:step-density`, `def:pair-space`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc} {K : DensityConstructionConstants}
  {F : CoreRunNumbers G L} {p : FixedNumbers G L}

/-- **The step densities give the continuous flat sum** ([WL] `thm:densities`,
`eq:flat-value-ratio`; Supplement `prop:flat-values`): at every order `n` of a chain run with the
densities, the density of the part with the label of `ℓ₀` has a representative continuous at
`V_n = 1`. It comes from the run of the Core in `HasStepDensities`, whose joint laws and whose
agreement of the spaces of pairs are clauses of `TubeSetting.IsHistoryCoreRun`. -/
theorem HasStepDensities.hasContinuousFlatSum (h : Z.HasStepDensities K F) (n : ℕ)
    (hn : n ≤ Z.k) : Z.setting.HasContinuousFlatSum Z.runData Z.run.β Z.run.x n hn := by
  obtain ⟨-, βc, R, hβ, hR⟩ := h
  rw [hβ]
  exact hR.hasContinuousFlatSum Z.isRunData Z.isOperationNumbers Z.isHistory hn
    fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)

/-- **The flat sum is continuous on every torus with the data of a construction** ([WL]
`thm:densities`, `eq:flat-value-ratio`; Supplement `prop:flat-values`): on a tube setting `S` of an
order at most that of the run and with the data `HasDataOn`, the density of the part with the label
of `ℓ₀` has at every order `n ≤ S.k` a representative continuous at `V_n = 1`. With
`HasDataOnTori` this applies to the covers and the dilations of the torus on which the recovery of
the step factors forms its words (`eq:recover-step`). -/
theorem HasDataOn.hasContinuousFlatSum {S : PC.TubeSetting} {hS : S.tube = Z.tube ∧ S.K = Z.K}
    (h : Z.HasDataOn K p S hS) (hk : S.k ≤ Z.k) (n : ℕ) (hn : n ≤ S.k) :
    S.HasContinuousFlatSum (Z.run.runData ⟨S, hS⟩) Z.run.β Z.run.x n hn := by
  have hx : S.tube.IsHistory S.K S.k Z.run.x := by
    rw [hS.1.trans Z.setting_tube.symm, hS.2.trans Z.setting_K.symm]
    exact Z.isHistory.mono hk
  obtain ⟨βc, R, hβ, hR⟩ := h.exists_isHistoryCoreRun
  rw [hβ]
  exact hR.hasContinuousFlatSum (Z.run.isRunData ⟨S, hS⟩) h.isOperationNumbers hx hn
    fun j hj ↦ h.isStepNumbers j (hj.trans_le hn)

/-- **The conditional word is the summed loop at the trivial field**, on every flat term `j` of a
chain run with the densities of [WL] `thm:densities` ([WL] `eq:flat-value-ratio`,
`lem:flat-values`). The summed family is assumed here (expected from Supplement
`prop:ensemble-operation`(ii)), as in `IsSummedEndpointFamily.conditionalWord_eq_summedLoop`. -/
theorem IsSummedEndpointFamily.conditionalWord_eq_summedLoop_of_hasStepDensities
    [ConnectedSpace G.carrier] {n : ℕ} {hn : n ≤ Z.k} {Λ : ℝ}
    {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {hG : G.LieInput} {κ₀ : ℂ}
    {F' : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ (E.loops.get j).2.dim) (PendingValue G Z.setting.cubeSystem)}
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F' W') (hd : Z.HasStepDensities K F)
    (j : (Z.density n hn).FlatIndex hn) :
    Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn =
      W' j ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j 1) :=
  h.conditionalWord_eq_summedLoop (hd.hasContinuousFlatSum n hn) j

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
