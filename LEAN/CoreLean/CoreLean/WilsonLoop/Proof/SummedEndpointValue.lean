module

public import CoreLean.WilsonLoop.Proof.FlatSumLoop
public import CoreLean.WilsonLoop.Proof.FlatSumWord
public import CoreLean.WilsonLoop.Proof.SummedEndpointFamily

/-!
# The conditional word at a supported summed endpoint — [WL] `eq:flat-value-ratio`

The conditional word of an ensemble at an order `n` of a chain run is the quotient of two sums over
the flat terms of `ϱ^h_n`, the terms with the label of `ℓ₀`. For a summed family
(`ChainRunSetting.IsSummedEndpointFamily`) the numerator is the density times one function of the
block field, the common value of the summed loop `W'` on the flat terms. The value of the dressed
form of a flat term is `W'` only on the support of the term, so the word is evaluated at a term
whose integrand does not vanish near `V_n = 1`. Such a term exists at every order of the run.

## Main statements

* `ChainRunSetting.exists_eventually_integrand_ne_zero_flatField`: some flat term of `ϱ^h_n` has an
  integrand which does not vanish near the trivial field.
* `ChainRunSetting.continuous_value_leading_flatField_zero`: at the order `0` the value of the form
  without groups is continuous in the block field.
* `ChainRunSetting.IsSummedEndpointFamily.ae_flatNumerator_eq`: the flat numerator of the carried
  loop is the flat sum times the value of `W'` on any one flat term.
* `ChainRunSetting.IsSummedEndpointFamily.conditionalWord_eq_value`: the conditional word is the
  value at `V_n = 1` of the dressed form of such a term.

## Implementation notes

* The continuity at the trivial field is assumed for the form of the one chosen term only, and
  nothing is asked of the supports of the other flat terms.
* The numerator identity holds at almost every block field of the whole group because it is stated
  with `W'`, which has one value on all flat terms, and not with the forms.
* The section variable `F` uses `E.loops.get j` so its type uses the index bound in `j` and
  can be imported without a private proof of the bound.

## References

* [WL] `eq:term-integral`, `lem:flat-values`, `eq:flat-value-ratio`; Supplement
  `prop:ensemble-operation`, `prop:flat-values`.
-/

public section

open Filter MeasureTheory

open scoped Topology ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- **Some flat term is supported near the trivial field** ([WL] `sec:reference-gas`: the trivial
field lies "in the support of all its test functions"; `eq:flat-value-ratio`): at every order
`n ≤ k` of a chain run, a term of `ϱ^h_n` with the label of `ℓ₀` has an integrand which does not
vanish at the block fields near `V_n = 1`. It is the continuous positive term of
`TubeSetting.hasContinuousPositiveTopTerm_historyDensity`. -/
theorem exists_eventually_integrand_ne_zero_flatField [ConnectedSpace G.carrier]
    (Z : PC.ChainRunSetting G P eMc O Hc) {n : ℕ} (hn : n ≤ Z.k) :
    ∃ i : (Z.density n hn).FlatIndex hn,
      ∀ᶠ V in 𝓝 (1 : GField G (Z.setting.cubeSystem.cellNum n)),
        ((Z.density n hn).term i).integrand ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) ≠ 0 := by
  obtain ⟨i, hi, _, hc, hpos⟩ := Z.setting.hasContinuousPositiveTopTerm_historyDensity Z.runData
    Z.run.β Z.run.x Z.isRunData Z.isOperationNumbers Z.isHistory hn
    fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)
  exact ⟨⟨i, hi⟩, (hc 1 (Z.setting.one_mem_topReach _ _ _ hn)).eventually_ne hpos.ne'⟩

/-- **The value of the form without groups is continuous at the order `0`** ([WL], the remark after
`def:dressed-loop`): over the block field `V` it is the normalised observable of the ensemble at
`V`. With `isSummedEndpointFamily_zero` this gives the hypotheses on the family and on the value in
`IsSummedEndpointFamily.conditionalWord_eq_value` at the order `0`. -/
theorem continuous_value_leading_flatField_zero (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ}
    (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
    (κ₀ : ℂ) (h : 0 ≤ Z.k) (i : (Z.density 0 h).FlatIndex h) :
    Continuous fun V ↦ (FullDressedLoopForm.leading ((Z.density 0 h).term i)
      (Z.setting.loopPath hq E) (d := fun j ↦ E.loops[j].2.dim)).value
        (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.scales.spacing 0) hG κ₀
        ((Z.density 0 h).flatField h
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x 0 h) i V) := by
  refine ((Z.setting.continuous_ensembleObservable hq E).const_mul κ₀).congr fun V ↦ ?_
  have hV := (Z.density 0 h).toBlock_flatField h
    (Z.setting.historyForm Z.runData Z.run.β Z.run.x 0 h) i V
  rw [FullDressedLoopForm.leading_toDressedLoopForm, DressedLoopForm.value_leading,
    Z.setting.ensembleObservable_eq_leadingWord hq E]
  conv_lhs => rw [← hV]
  exact congrArg (κ₀ * GField.leadingWord _ _ ·) (Density.backgroundField_initialTerm _ _).symm

variable {Λ : ℝ} {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
  {hG : G.LieInput} {κ₀ : ℂ} {n : ℕ} {hn : n ≤ Z.k}
  [ConnectedSpace G.carrier]
  {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim) (PendingValue G Z.setting.cubeSystem)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

omit [ConnectedSpace G.carrier] in
/-- The almost-everywhere identity before evaluating [WL] `eq:flat-value-ratio`.
Only the sums of Supplement `prop:ensemble-operation`(ii) and a common loop value
on flat terms are needed. -/
theorem ae_flatNumerator_eq_of_isSummedLoop
    (h : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W')
    (he : ∀ i j : (Z.density n hn).FlatIndex hn, ∀ V,
      W' i ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
      W' j ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V))
    (i : (Z.density n hn).FlatIndex hn) :
    ∀ᵐ V ∂haarField G (Z.setting.cubeSystem.cellNum n),
      (Z.density n hn).flatNumerator hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn)
          (Z.ensembleLoop hq E n hn) V =
        (Z.density n hn).flatSum hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) V *
          W' i ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) := by
  have hF := Z.setting.integrable_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory hn fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)
  exact (Z.density n hn).ae_flatNumerator_eq_flatSum_mul hn _
    (Z.setting.isPositive_historyDensity Z.runData Z.run.β Z.run.x n hn) hF
    (Z.setting.measurable_carriedLoop _ _ _ _ _ n hn)
    ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩ h measurable_fst (fun _ _ ↦ rfl)
    (s := {κ | κ.1 = Label.top Z.setting.cubeSystem n hn}) (fun _ ↦ Iff.rfl)
    fun j V _ ↦ he j i V

namespace IsSummedEndpointFamily

omit [ConnectedSpace G.carrier] in
/-- **The flat numerator is the flat sum times the summed loop** ([WL] `eq:flat-value-ratio`;
Supplement `prop:ensemble-operation`), at almost every block field: the factor is the value of the
summed loop `W'` on any one flat term `i`, since `W'` has one value on all flat terms. That the
family exists is assumed here (expected from Supplement `prop:ensemble-operation`). -/
theorem ae_flatNumerator_eq
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (i : (Z.density n hn).FlatIndex hn) :
    ∀ᵐ V ∂haarField G (Z.setting.cubeSystem.cellNum n),
      (Z.density n hn).flatNumerator hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn)
          (Z.ensembleLoop hq E n hn) V =
        (Z.density n hn).flatSum hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) V *
          W' i ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) :=
  ae_flatNumerator_eq_of_isSummedLoop h.isSummedLoop h.eq_on_flat i

/-- **The conditional word is the value of the dressed form of a supported flat term** ([WL]
`eq:flat-value-ratio`, `lem:flat-values`; Supplement `prop:ensemble-operation`,
`prop:flat-values`): for a summed family of an ensemble at the order `n` and a flat term `i` whose
integrand does not vanish near `V_n = 1`, the word is the value of the form `F i` at the field over
`V_n = 1`. Such a term exists (`exists_eventually_integrand_ne_zero_flatField`). No group of the
form is bound to a relic region on a flat term, so its value reads no pending variable.

The summed family is assumed here (expected from Supplement `prop:ensemble-operation`). We also
assume continuity of the value of `F i` at `V_n = 1`. At order zero
`continuous_value_leading_flatField_zero` proves this for the leading form. At every order
`IsSummedEndpointFamily.continuousAt_value_flatField` supplies this continuity for any flat
index. Supplement `prop:flat-values` gives symmetries of the flat values.

The density of the part with the label of `ℓ₀` is assumed to have a representative continuous at
`V_n = 1` (`TubeSetting.HasContinuousFlatSum`). A run of the Core with the joint laws of the
history, whose spaces of pairs agree with those of each step (`StepFrame.SeqAgree`), gives it
(`TubeSetting.HasJointLaws.hasContinuousFlatSum`). -/
theorem conditionalWord_eq_value
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (hc : Z.setting.HasContinuousFlatSum Z.runData Z.run.β Z.run.x n hn)
    (i : (Z.density n hn).FlatIndex hn)
    (hs : ∀ᶠ V in 𝓝 (1 : GField G (Z.setting.cubeSystem.cellNum n)),
      ((Z.density n hn).term i).integrand ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) ≠ 0)
    (hv : ContinuousAt (fun V ↦
      (F i).toFullDressedLoopForm.value (fun j ↦ E.loops[j].2.toUnitaryRep)
      (Z.scales.spacing 0) hG κ₀ ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)) 1) :
    Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn =
        (F i).toFullDressedLoopForm.value (fun j ↦ E.loops[j].2.toUnitaryRep)
          (Z.scales.spacing 0) hG κ₀
          ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) := by
  have hnum : ∀ j < n, Z.runData.IsStepNumbers (Z.setting.parameterSystem Z.run.x).coupling j :=
    fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)
  have hval := hs.mono fun _ hV ↦ ((h.isEndpointFormOf_of_flat i).value_eq _ hV).symm
  obtain ⟨g, hg, hg₁⟩ := hc
  exact (Z.setting.conditionalWord_eq_of_ae_eq_flatSum_mul Z.runData Z.run.β Z.run.x _ _
    Z.isRunData Z.isOperationNumbers Z.isHistory hn hnum
    ⟨1, fun _ ↦ E.norm_observable_le_one _ _⟩ hg hg₁ (hv.congr hval)
    (h.ae_flatNumerator_eq i)).trans hval.self_of_nhds.symm

end IsSummedEndpointFamily

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
