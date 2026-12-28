module

public import CoreLean.WilsonLoop.Core.ComponentIntegralChangeOfVariables
public import CoreLean.WilsonLoop.Core.ComponentNearData
public import CoreLean.WilsonLoop.Core.StageChainEnds
public import CoreLean.WilsonLoop.Core.StageChainLocalData
public import CoreLean.WilsonLoop.Core.StageReadLayerBonds
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariablesJacobian
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun
public import CoreLean.WilsonLoop.Proof.OperationNumbers
public import CoreLean.WilsonLoop.Proof.RunLocalHaarBlocks
public import CoreLean.WilsonLoop.Proof.RunLabels

/-!
# The integrals over the old fields along the run of a history — `thm:r-operation`(i), (v)

The step of the run of a history (`RunData.next`) applies the operation `𝐑` with integrals over the
old fields of the small and old components of the terms of `F_{n+1} T ϱ^h_n`.  This file states that
these terms have such integrals (Core `Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`,
`lem:stage-coordinates`), and derives the bounds of the box densities which the domination of the
new terms needs.

## Main statements

* `ParameterConstants.TubeSetting.exists_haarBlock_stageFineBonds_historyDensity`: the data of the
  stages are Haar distributed in the reference measure of a treated component, in a block which is
  in local form on the bonds of the layers which meet the component.
* `ParameterConstants.TubeSetting.exists_isConstruction_rOperationData_historyDensity`: the terms of
  `F_{n+1} T ϱ^h_n` have integrals over the old fields with the properties of the construction
  (`sorry`, a debt), for the component forms which the run carries;
  `ParameterConstants.TubeSetting.hasROperationData_historyDensity`: so the step
  `RunData.next` drops no term of the densities of a history.

## References

* Core, `thm:r-operation`, `lem:stage-coordinates`, `def:r-operation`, `def:step-operation`,
  `def:component-measure`, `prop:box-denominator`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The terms of the densities of a history have fields**: at the order `0` the field is `V_0`,
and at the order `n + 1` a term is formed from values of the old fields
(`Density.nonempty_field_term_rCoreMeanOn`). -/
theorem nonempty_field_historyDensity :
    ∀ {n : ℕ} (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index),
      Nonempty ((S.historyDensity 𝔇 β x n hn).term i).Field
  | 0, _, _ => ⟨fun _ _ ↦ (1 : G.carrier)⟩
  | _ + 1, _, i => Density.nonempty_field_term_rCoreMeanOn (𝔇.nextData _ _ _ _) _ _ _ _ _ _ i

/-- **The data of the stages are Haar distributed in a treated component** (Core,
`lem:stage-coordinates`(iii), `def:component-measure`, `def:step-operation`): in a term of
`F_{n+1} T ϱ^h_n`, with the component form which the run carries (`historyForm`), the reference
measure `τ_X` of a component `X` on which the operation acts has the data `V_j` of the label on the
bonds of `𝖻(D_j)` with an end in `Ω_j`, for all the stages `h ≤ j ≤ n` of the operation (`h` its
old order), as Haar distributed variables, independent of each other and of the other fields of
`X`.

The stage `m = j - h` integrates the field `V^{(m)}_j` on `𝖻(D_j)` against the Haar measure at
fixed values of the other fields (`lem:stage-coordinates`(iii)).  On the bonds of `𝖻(D_j)` with an
end in `Ω_j` this field is the datum `V_j` of the label (`def:successive-sequences`(ii)), the
variable of `τ_X` which this statement asks.  The other bonds of `𝖻(D_j)` have their ends in `X`
off `Ω_j`, hence in `D_{j-1}` (`Ω''_{j+1} ∩ X ⊆ Ω''_j`); there `V^{(m)}_j` is the average
`M(V^{(m-1)}_{j-1})` on `𝖼(D_{j-1})`, a coordinate `W` of the previous stage, whose Haar
distribution that stage's change of variables gives, and not a variable of `τ_X`.  At the first
stage `j = h` all the bonds of `𝖻(D_h)` have an end in `Ω_h`, since `X \ Ω_h ⊆ Z''_h ⊆ Z''_{h+1}`
(`lem:reduced-regions`).

In the terms of `F T ϱ^h_n` every component has a block on its Haar distributed bonds
in local form on the bonds of the layers which meet it (`Label.componentHaarBonds`,
`Label.componentLayerBonds`; `RunData.hasLocalComponentHaarBlocks_freshForm`,
`RunData.hasLocalComponentHaarBlocks_runForm`), and the bonds of `𝖻(D_j)` with an end in `Ω_j` are
among them (`Label.IsSmallOld.mem_componentHaarBonds_of_mem_stageFineBonds`), since the relic
regions of the labels of a run are isolated (`Density.isSpaced_label_stepOpt`).

The block is in local form on these layers (`HaarBlock.IsLocalOn`): off its bonds, the data there
are functions of the rest of the block and of the fields of the other components.  The stages read
the data `V₀` from which their chain starts on such bonds only
(`Label.IsSmallOld.stageReadBonds_subset`), so that `V₀` can be taken a function of the fields
which the stages do not integrate (`HaarBlock.IsLocalOn.data_eqOn_localData`). -/
theorem exists_haarBlock_stageFineBonds_historyDensity {n : ℕ} (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hX : X.1 ∈ S.historyOldComponents 𝔇 β x n hn i) :
    ∃ B : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n) i).HaarBlock X
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X.1)
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).label.stageHaarBond (𝔇.op (n + 1)).toOperationParams X.1),
      B.IsLocalOn (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).label.componentLayerBonds X.1) := by
  -- The steps put the Haar measure of `V^{out}_j` into the components which its bonds meet, and the
  -- operations of the run keep the blocks of the components which they do not treat, in local form
  -- on the layers which meet the components.
  obtain ⟨B, hB⟩ := 𝔇.hasLocalComponentHaarBlocks_freshForm
    (S.stateLocal_historyForm 𝔇 β x n _) (S.componentLocal_historyForm 𝔇 β x n _)
    (𝔇.hasLocalComponentHaarBlocks_runForm (Density.stateLocal_initialForm _)
      (Density.componentLocal_initialForm _) _ n _) hn _ i X
  have hXo := (Label.mem_markedOldComponents.1 hX).1
  have hℓ := (Density.isSpaced_label_stepOpt (S.isSpaced_label_historyDensity 𝔇 β x n _) _
    i).isolatedRelics
  exact ⟨_, hB.comap (fun k ↦ ⟨_, hXo.mem_componentHaarBonds_of_mem_stageFineBonds hℓ
    (Finset.mem_Ico.1 k.1.2).2 (Finset.mem_inter.1 k.2.2).1 (Finset.mem_inter.1 k.2.2).2⟩)
    (fun _ _ h ↦ Label.stageHaarBond_injective (Subtype.mk.inj h)) fun _ ↦ rfl⟩

/-- **The terms of `F_{n+1} T ϱ^h_n` have integrals over the old fields of their small and old
components** (Core, `thm:r-operation`(i), (v), `lem:stage-coordinates`): data of the operation of
the order `n + 1` for the component form of the term, with the properties of the construction
(`ROperationData.IsConstruction`): a change of variables over the field `V_{n+1}` on the slab, of
bounded mass, which does not vanish where the test function of the new label does not.  The Core
takes the coordinates of the stages; the predicate does not ask for them
(`Core/ComponentIntegral.lean`, implementation notes).

The hypotheses are those of the theorem: the constants of the construction (`IsRunData`,
`HasRegularHistories`), its sizes and choices (`IsOperationNumbers`), and the numbers of the steps
up to the order `n`, which make `T ϱ^h_n` the fresh density of the construction.

The small tori are excluded by the theorem's own conditions, `20 M a_k < ℓ_𝕋` and
`516 M R_i a_i ≤ ℓ_𝕋`, which are fields of `IsOperationNumbers`; the tori which admit the step `k`
(`TubeSetting.Admits`) satisfy them, and the run data of the construction have `IsOperationNumbers`
on these tori (`RunFamily.IsWLRun`).

The integrals are asked in the components on which the operation acts (`historyOldComponents`).  If
there are none there is nothing to prove (`HasROperationData.of_eq_empty`).

The component form is the one which the run carries (`historyForm`): its splitting sends each
variable of an earlier step, the outer variable `A'^out` among them, to the component which its bond
meets, with its own measure.  So the change of variables of a component concerns the fields of this
component alone.

`sorry`, a debt: the Core proves the change of variables for the terms of the construction, by
`lem:stage-coordinates`.  The composite of the stages is a change of variables for any data `V₀`
from which the stages read their fixed fields
(`MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageChain`); here `V₀` is identified with
the data of the label (`def:successive-sequences`(ii)).
Tentative: the clause `mass_ne_zero` of `IsConstruction` is not stated in the Core
(`Core/ComponentIntegral.lean`, implementation notes). -/
theorem exists_isConstruction_rOperationData_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index) :
    ∃ D : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n) i).ROperationData (𝔇.op (n + 1)),
      D.IsConstruction (S.historyOldComponents 𝔇 β x n hn i) 𝔇.hL (𝔇.c.stageNumbers
        (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).couplings.coupling) 𝔇.s := by
  have : Nonempty ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).Field := Density.nonempty_field_term_stepOpt
    (S.nonempty_field_historyDensity 𝔇 β x (Nat.le_of_succ_le hn)) _ i
  by_cases hX : S.historyOldComponents 𝔇 β x n hn i = ∅
  · exact DensityTerm.ComponentForm.HasROperationData.of_eq_empty _ hX
  -- The coordinates of the stages (`lem:stage-coordinates`): the measure of the old fields is
  -- disintegrated over the block field, one stage at a time.
  have _ := @MinimiserConstants.exists_isStageReferenceConstant
  have _ := @MinimiserConstants.IsStageReferenceConstant.isReferenceFamily
  have _ := hop.exists_isStageConstant
  have _ := @Label.IsSmallOld.val_stageScaledCoordinate
  have _ := @MinimiserConstants.IsStageNumbers.integral_smul_eq.{0}
  -- Where `φ_m χ'_j ≠ 0` the field of the stage lies in the image of its coordinates.
  have _ := @MinimiserConstants.IsStageNumbers.mem_stageImage
  -- How the stages are chained: the field of the stage `j + 1` is the datum of the label on the
  -- bonds of `𝖻(D_{j+1})` with an end in `Ω_{j+1}` and the averages of the stage `j` on the others;
  -- the field of the first stage is the datum of the label; the averages of the last stage off the
  -- box are the field `V_{n+1}` on the slab.
  have _ := @Label.IsSmallOld.stageCoarseBonds_inter_stageFineBonds_succ
  have _ := @Label.IsSmallOld.stageFineBonds_oldOrder_subset_bondsMeeting_Ω
  have _ := @Label.IsSmallOld.slabBonds_eq
  have _ := @Label.IsSmallOld.slabBonds_subset_stageCoarseBonds
  -- The stages compose: their composite carries the measure of the variables of the integral of
  -- the component, with the product of the densities of the stages, to the product Haar measure of
  -- the old fields (`thm:r-operation`(v), `lem:stage-coordinates`(iii)).  The composite holds for
  -- every `V₀`; with `V₀` the data of the label it is the composite of the Core
  -- (`def:successive-sequences`(ii)), and the levels `n`, `h` are the variables of the integral and
  -- the old fields: these identifications are steps of this proof.
  have _ := @MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageChain
  -- The ends of the chain: the variables of the level `h` are the data of the stages, which with
  -- the rest of their Haar block are the old fields of the component, with the measure `τ_X`;
  -- those of the level `n` are the field on the slab and the other variables of the integral.  In
  -- these coordinates the composite of the stages carries the product of the Haar measure on the
  -- slab and of the measures of the other variables to the product Haar measure of the data of the
  -- stages.
  have _ := @DensityTerm.ComponentForm.HaarBlock.measurePreserving_stageOldFieldsEquiv
  have _ := @DensityTerm.ComponentForm.HaarBlock.stageOldFieldsEquiv_fst_apply
  have _ := @Label.IsSmallOld.measurePreserving_stageSlabEquiv
  have _ := @MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageChain_slab
  -- What a stage reads: its map, density and domain read the data `V₀` overwritten by the kept
  -- variables on `stageReadBonds` only, which contain no bond of `𝖻(D_i)`, `i ≤ j`, or of `𝖼(D_i)`,
  -- `i ≥ j`.
  have _ := @Label.IsSmallOld.dependsOnBonds_stageMap
  have _ := @Label.IsSmallOld.dependsOnBonds_stageDensity
  have _ := @Label.IsSmallOld.dependsOnBonds_stageCoordinateDomain
  have _ := @Label.IsSmallOld.disjoint_stageReadBonds_stageVariableBonds
  have _ := @Label.IsSmallOld.disjoint_stageReadBonds_stageAverageBonds
  -- The factorisation of the data of the label on these bonds: on `𝖣_X` the data are a measurable
  -- function of the old fields near `X`, and for a block in local form on the bonds which the
  -- stages read, a measurable function `localData` of the Haar field near `X` and of the rest of
  -- the block off its bonds.  Then `V₀ := localData (W_near, r)` is a function of the parameters
  -- which the composite keeps; on the bonds of the block it has fixed values, which the variables
  -- of the chain overwrite before any stage reads them.  The block of the run is in local form on
  -- the layers which meet `X` (`exists_haarBlock_stageFineBonds_historyDensity`), and the bonds
  -- which the stages read and no earlier stage writes are such bonds, in `𝖣_X`.
  have _ := @Label.IsSmallOld.stageReadBonds_subset
  have _ := @Label.IsSmallOld.stageReadBonds_subset_dataBonds
  have _ := @DensityTerm.ComponentForm.data_eqOn_nearData
  have _ := @DensityTerm.ComponentForm.measurable_nearData
  have _ := @DensityTerm.ComponentForm.HaarBlock.IsLocalOn.data_eqOn_localData
  have _ := @DensityTerm.ComponentForm.HaarBlock.measurable_localData
  have _ := @DensityTerm.ComponentForm.HaarBlock.localData_toBond
  have _ := @DensityTerm.ComponentForm.HaarBlock.IsLocalOn.comap
  -- So the chain at the data of the label is the chain at `V₀ := localData (localParam x)`: the
  -- stages read the data of the chain on `stageDataReadBonds` only (`stageChain_congr`), which are
  -- layer bonds meeting `X`, in `𝖣_X`, off the bonds of the block (`stageDataReadBonds_subset`);
  -- the parameters `localParam x` (the Haar field near `X`, the rest of the block) do not read the
  -- coordinates of the block, the variables of the level `h` (`localParam_congr`).
  have _ := @DensityTerm.ComponentForm.HaarBlock.IsLocalOn.stageChain_data_eq
  have _ := @DensityTerm.ComponentForm.HaarBlock.IsLocalOn.stageStepSet_data_eq
  have _ := @DensityTerm.ComponentForm.HaarBlock.IsLocalOn.stageStepWeight_data_eq
  have _ := @DensityTerm.ComponentForm.HaarBlock.localParam_congr
  have _ := @DensityTerm.ComponentForm.HaarBlock.measurable_localParam
  -- The density `J(W, g_j B_j) g_j^{d #D*_j}` of `eq:stage-jacobian` in the coordinates `B_j`: the
  -- change of variables formula of Mathlib on a set where the map is injective and differentiable.
  have _ := @MeasureTheory.Measure.isChangeOfVariables_of_hasFDerivWithinAt.{0}
  have _ := @IsDiffeomorphOn.isChangeOfVariables.{0}
  have _ := @MeasureTheory.Measure.IsChangeOfVariables.comp.{0, 0, 0}
  have _ := @MeasureTheory.Measure.isChangeOfVariables_prodMk.{0, 0, 0}
  have _ := @DensityTerm.ComponentForm.ComponentIntegral.isChangeOfVariables_iff
  -- The fields of a stage are Haar distributed under the measure of the component, independently
  -- of its other fields: the steps carry the Haar measure of `V^{out}_j` into the component.
  have _ := S.exists_haarBlock_stageFineBonds_historyDensity 𝔇 β x hn i
  have _ := @DensityTerm.ComponentForm.ROperationData.ofSmallOld
  -- The state of the term is local component by component, so that the data which it reads at the
  -- base values of the first class are those of the old fields.
  have _ := S.componentLocal_historyForm 𝔇 β x n (Nat.le_of_succ_le hn)
  have _ := @Density.componentLocal_stepOptComponentForm
  sorry

/-- **No term of the densities of a history is dropped** by the operation (Core,
`thm:r-operation`(i); `RunData.next`, `RunData.HasROperationData`). -/
theorem hasROperationData_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    𝔇.HasROperationData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le hn)) (historyCoeff β x n) :=
  S.exists_isConstruction_rOperationData_historyDensity 𝔇 β x hR hop hx hreg hn hnum

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
