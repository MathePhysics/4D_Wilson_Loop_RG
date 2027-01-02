module

public import CoreLean.WilsonLoop.Proof.RetainedHistoryKey
public import CoreLean.WilsonLoop.Proof.SummedEndpointFamily

/-!
# The summed endpoint family over the histories by descent

The loop `W'` of a summed endpoint family (`ChainRunSetting.IsSummedEndpointFamily`) has the sums
of the carried loop over the terms with the same label and the same retained marks. The retained
marks determine the births and the history volumes by descent of the components of the label, those
which continue through components of the second class included
(`TubeSetting.historyKeyOf_factorsThrough_retainedKey`). Hence `W'` has the sums of the carried loop
also over the terms with the same label, births and history volumes.

## Main statements

* `ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history`: these sums, tested on the block
  field and the background.
* `ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history_const`: the sums of the integrals,
  without a test function.

## Implementation notes

The sums over the labels (`IsSummedEndpointFamily.isSummedLoop_label`) do not suffice here: a label
does not determine the history volumes. The loops are not divided by the normalisation `κ₀`. The
family is a hypothesis, and its existence along a run is not proved here.

The section variable `F` uses `E.loops.get j` so the index bound comes from `j` and the exported
statements need no private proof of that bound.

## References

* [WL] `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`, `eq:history-quantities`.
* Supplement `S-prop:ensemble-operation`(ii), `S-def:matched-terms`(iii).
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
variable {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {hG : G.LieInput}
  {κ₀ : ℂ} {n : ℕ} {hn : n ≤ Z.k}
  {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim) (PendingValue G Z.setting.cubeSystem)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

/-- The retained key determines the history by descent (Supplement
`def:matched-terms`(iii)). The sums of `prop:ensemble-operation`(ii) therefore pass
to this history without any assumption on the form of the loop. -/
theorem isSummedLoop_history_of_retainedKey
    (h : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      ((Z.density n hn).historyKeyOf hn
        (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn))
      (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W' :=
  h.coarsen (o := id)
    (Z.setting.historyKeyOf_factorsThrough_retainedKey Z.runData Z.run.β Z.run.x n hn)
    measurable_id

/-- The integrated version of `isSummedLoop_history_of_retainedKey` for the numerators
in [WL] `lem:old-component`. -/
theorem isSummedLoop_history_const_of_retainedKey
    (h : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      ((Z.density n hn).historyKeyOf hn
        (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn))
      (fun _ _ ↦ ()) (Z.ensembleLoop hq E n hn) W' :=
  (isSummedLoop_history_of_retainedKey h).coarsen (o := fun _ ↦ ())
    (fun _ _ hk ↦ hk) measurable_const

/-- **The sums over the terms with one history** (Supplement `S-prop:ensemble-operation`(ii),
`S-def:matched-terms`(iii), [WL] `eq:history-quantities`): the loop of a summed endpoint family has
the sums of the carried loop over the terms with the same label, births and history volumes by
descent, tested on the block field and the background. -/
theorem IsSummedEndpointFamily.isSummedLoop_history
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      ((Z.density n hn).historyKeyOf hn
        (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn))
      (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W' :=
  isSummedLoop_history_of_retainedKey h.isSummedLoop

/-- **The sums of the integrals over the terms with one history** ([WL] `eq:term-integral`,
`eq:term-expectation`, for the terms grouped as in Supplement `S-def:matched-terms`(iii)):
`IsSummedEndpointFamily.isSummedLoop_history` without a test function. This is the relation which
`TubeSetting.norm_termNumerator_historyStoppingTerms_le_of_summed` assumes, before the division by
the normalisation. -/
theorem IsSummedEndpointFamily.isSummedLoop_history_const
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      ((Z.density n hn).historyKeyOf hn
        (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn))
      (fun _ _ ↦ ()) (Z.ensembleLoop hq E n hn) W' :=
  isSummedLoop_history_const_of_retainedKey h.isSummedLoop

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
