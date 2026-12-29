module

public import CoreLean.WilsonLoop.Core.ComponentIntegralChangeOfVariables
public import CoreLean.WilsonLoop.Core.ComponentIntegralConstruction
public import CoreLean.WilsonLoop.Core.ComponentNearData
public import CoreLean.WilsonLoop.Core.RLabelFirstClassTest
public import CoreLean.WilsonLoop.Core.StageChainEnds
public import CoreLean.WilsonLoop.Core.StageChainImage
public import CoreLean.WilsonLoop.Core.StageChainContinuity
public import CoreLean.WilsonLoop.Core.StageChainLocalData
public import CoreLean.WilsonLoop.Core.StageChainOpenPos
public import CoreLean.WilsonLoop.Core.StageComponentIntegral
public import CoreLean.WilsonLoop.Core.StageComponentIntegralMass
public import CoreLean.WilsonLoop.Core.StageComponentIntegralSlab
public import CoreLean.WilsonLoop.Core.StageReadLayerBonds
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdNull
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun
public import CoreLean.WilsonLoop.Proof.OperationNumbers
public import CoreLean.WilsonLoop.Proof.RunRestFiniteHaarBlocks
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
  `F_{n+1} T ϱ^h_n` have integrals over the old fields with the properties of the construction, for
  the component forms which the run carries: the integrals in the coordinates of the stages
  (`MinimiserConstants.IsStageNumbers.componentIntegral`), on a block whose rests are bounded on
  the support of the integrand (`exists_haarBlock_isRestFiniteOn_historyDensity`), the data of the
  stages lying in the image of the chain of the stages (`mem_image_stageChain_historyDensity`), the
  old fields lying over the field on the slab (`isOverSlab_componentIntegral_historyDensity`), the
  masses bounded (`MinimiserConstants.IsStageNumbers.exists_mass_componentIntegral_le`), and the
  clause `mass_ne_zero_componentIntegral_historyDensity`, equivalent to
  `exists_measure_stageChainDomain_ne_zero_historyDensity` that the coordinates reach the domain
  of the composite of the stages on a set of positive measure, which is reduced to
  `exists_nonempty_interior_stageChainDomain_historyDensity`: at almost every field at which the
  test function of the component does not vanish, the rests at which the domain has interior
  points are not null.  That is reduced, through the points at which every stage holds with room
  (`MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`, whose analytic inputs are
  open in `Core/StageChainInterior.lean`), to the debt (`sorry`)
  `exists_isStageChainRoom_historyDensity`: such points exist at a non-null set of rests.  This
  is the only open leaf of the file: the bound
  `ROperationData.lintegral_relicDensity_relicBlock_le_one` behind the rests of the block is
  proved;
  `ParameterConstants.TubeSetting.hasROperationData_historyDensity`: so the step
  `RunData.next` drops no term of the densities of a history.

## References

* Core, `thm:r-operation`, `lem:stage-coordinates`, `def:r-operation`, `def:step-operation`,
  `def:component-measure`, `prop:box-denominator`.
-/

@[expose] public section

open MeasureTheory

open scoped NNReal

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
  exact ⟨_, hB.comap _ (hXo.stageHaarComponentBond_injective hℓ) fun _ ↦ rfl⟩

/-- **The data of the stages are Haar distributed in a treated component, in a block whose rests
are bounded on the support of the integrand** (Core, `def:step-operation`, `thm:r-operation`(v),
`lem:stage-coordinates`(iii)): `exists_haarBlock_stageFineBonds_historyDensity`, with a block
whose rests at the fields where the integrand does not vanish lie in a measurable set of finite
measure (`HaarBlock.IsRestFiniteOn`).

The rest of the block holds Haar distributed fields, of finite measure, and the outer variables
`A'_j` of the steps, with the Lebesgue measure; the steps of the run put the latter into the
components which their bonds meet with their own measure, and the operations of the run keep the
measures of the untreated components and of those of the second class up to densities with
respect to Haar measures.  The integrand of a term of a step vanishes unless the outer variable is
in the balls `g_j ‖A'(b)‖ < 1/64` (`outerPreDomain`), and the later terms read the old integrands
at fixed outer variables, so that on the support of the integrand every `A'_j` of the rest lies in
a ball.  The statement asks this of a block of the run, not of every block: the rest of an
arbitrary block may shear `A'_j` by an unbounded function of the data of the stages.

The other coordinates of the rest have finite measure: the fields of the components of the second
class carry the normalised measures `w^r_Y dU / 𝒩^r_Y` of `def:component-measure` (mass at most `1`
in each fibre, `ROperationData.lintegral_fieldDensity_le_one`), the Haar fields carry probability
measures, the variables on `G_r` carry finite sums of Dirac masses, and the balls
`‖A'_j(b)‖ ≤ 1/(64 g_j)` of the outer variables are bounded, since the couplings `(√x_j)⁻¹` of a
history are positive (`Tube.coupling_pos`): at `x_j ≤ 0` the coupling is `0` and the balls of the
outer variables are all of `LieSpace`.  The blocks of the run are followed along the run, with
their rests (`RunData.hasRestFiniteComponentHaarBlocks_freshForm`,
`RunData.hasRestFiniteComponentHaarBlocks_runForm`). -/
theorem exists_haarBlock_isRestFiniteOn_historyDensity (hx : S.tube.IsHistory S.K S.k x) {n : ℕ}
    (hn : n + 1 ≤ S.k)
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
        (historyCoeff β x n)).term i).label.componentLayerBonds X.1) ∧
      B.IsRestFiniteOn {y | ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).integrand y ≠ 0} := by
  have hg : ∀ j ≤ n, 0 < (S.parameterSystem x).coupling j := fun _ hj ↦
    hx.coupling_pos (hj.trans (Nat.le_of_succ_le hn))
  obtain ⟨B, hBl, hBr⟩ := 𝔇.hasRestFiniteComponentHaarBlocks_freshForm
    (S.stateLocal_historyForm 𝔇 β x n _) (S.componentLocal_historyForm 𝔇 β x n _)
    ((S.coupling_historyDensity 𝔇 β x n _).symm ▸ hg n le_rfl)
    (𝔇.hasRestFiniteComponentHaarBlocks_runForm (Density.stateLocal_initialForm _)
      (Density.componentLocal_initialForm _) _ n _ fun j hj ↦ hg j hj.le) hn _ i X
  have hXo := (Label.mem_markedOldComponents.1 hX).1
  have hℓ := (Density.isSpaced_label_stepOpt (S.isSpaced_label_historyDensity 𝔇 β x n _) _
    i).isolatedRelics
  exact ⟨_, hBl.comap _ (hXo.stageHaarComponentBond_injective hℓ) fun _ ↦ rfl,
    hBr.comap _ _ _⟩

/-- **The data of the stages lie in the image of the composite of the stages where `Π^Θ_X` does
not vanish** (Core, `lem:stage-coordinates`(ii) at the stages `h, …, n`, chained as in
`lem:stage-coordinates`(iii)): at a field of a term of `F_{n+1} T ϱ^h_n` at which `Π^Θ_X` does not
vanish, the data of the label on the bonds of the data of the stages are the image, under the
composite of the stages at the data of the label, of a point of its domain.  At every stage the
data `V^{(m)}` pass the tests `φ_m χ'_j` of `Π^Θ_X`, so the field of the stage is the image of its
averages and coordinates (`IsStageNumbers.stageMap_stageCoordinatePoint`); going up the stages
gives the point (`IsStageNumbers.mem_image_stageChain`). -/
theorem mem_image_stageChain_historyDensity (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hXo : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld
      (𝔇.op (n + 1)).toOperationParams X)
    {y : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).Field} {Rb : SignedPerm (Fin 4)}
    (hRb : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).operationGaugeFactor (𝔇.op (n + 1)) 𝔇.hL
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling) X Rb 𝔇.s y ≠ 0) :
    (hXo.stageOldEquiv (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG).symm
        (fun k ↦ (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
          (historyCoeff β x n)).term i).data y).toBond
            (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
              (historyCoeff β x n)).term i).label.stageHaarBond
                (𝔇.op (n + 1)).toOperationParams X k)) ∈
      hXo.stageChain 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
          (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
            (historyCoeff β x n)).term i).data y) 0 ''
        hXo.stageChainDomain 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
          (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
            (historyCoeff β x n)).term i).data y) := by
  obtain ⟨c, hc, hstage⟩ := hop.exists_isStageConstant
  have hprod := CoreTerm.operationGaugeProduct_ne_zero_of_operationGaugeFactor_ne_zero hXo hRb
  exact (hstage x hx (n + 1) hn).mem_image_stageChain hc hXo 𝔇.hL _ fun _ hm ↦
    ⟨Label.IsSmallOld.stageFactor_ne_zero_of_operationProduct_ne_zero hprod hm,
      Label.IsSmallOld.stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero hprod hm⟩

/-- **At almost every field off the box at which the test function of the component does not
vanish, the rests at which every stage holds with room at some point of the level `n + 1` are not
null** (Core, `lem:old-tests`, `prop:preparatory`, `lem:stage-coordinates`, `def:step-operation`):
for some measurable set `R₀` of rests of finite measure, at almost every field `W` on the bonds of
`X` off its box which some field `V_{n+1}` of the torus at which the test function `χ_{n+1}(X)` of
`X` does not vanish extends, the rests `r ∈ R₀` such that, at an old field `y` with the Haar field
`W_near` near `X` and the rest `r`, there are variables `o` of the level `n + 1` other than the
field on the slab at which (with `W_slab` on the slab) every stage of the operation holds with room
along the chain at the data of the label (`Label.IsSmallOld.IsStageChainRoom`: the data `V^{(m+1)}`
regular on `X` with a constant below `2 a_⋆` and `a^v_1`, `χ^{(m+1)}_X ≠ 0`,
`g_j ‖B_j‖_∞ < a_8`), are not null.

The expected proof: `V_{n+1}` is regular on `X` (`HistoryTests.plaqDev_le_of_regionTest_ne_zero`),
and `X` is a union of cubes of `𝗌_{n+1}` (the relic regions of the labels of a run are confined,
`Label.ConfinedRelics`, and `(C.s _).side ∣ (C.r _).side`, `CubeSystem.s_side_dvd_r`), so that
the test of `X` bounds the plaquettes of `V_{n+1}` near the boundary of `X` too.  Take for `o` the
averages of the minimiser of the data with `V_{n+1}` on the slab and the coordinates `B_j = 0`:
then the data `V^{(m)}` are averages of `U^{(m+1)}` and every test of the stages is satisfied with
room (`lem:old-tests`, `prop:preparatory`; the thresholds `(1 + κ_c)^{N-m}` of the cascade and the
regularity `2 (1 + κ_s) ε_{n+1} < 2 a_⋆`), for the rests near the trivial ones in the balls
`g_j ‖A'(b)‖ ≤ a_8/2` of the outer variables (`def:step-operation`), the expected `R₀`.  The step
which uses `lem:old-tests` (Core, `sec:step`) is cited, not proved here.

Tentative: the clause `mass_ne_zero` which this serves is not stated in the Core
(`Core/ComponentIntegral.lean`, implementation notes); the reduction to the stages with room and to
the test function of `X` is ours.  `sorry`, a debt. -/
theorem exists_isStageChainRoom_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hS : X.1 ∈ S.historyOldComponents 𝔇 β x n hn i)
    (hXo : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld
      (𝔇.op (n + 1)).toOperationParams X)
    (B : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) i).HaarBlock X
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X)
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarBond (𝔇.op (n + 1)).toOperationParams X))
    (hB : B.IsLocalOn (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.componentLayerBonds X)) {c : ℝ}
    (hc : 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c)
    (hN : 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op (n + 1)) (n + 1))
    (hℓ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsolatedRelics) :
    ∃ R₀ : Set B.factor.Rest, MeasurableSet R₀ ∧ B.factor.restMeasure R₀ < ⊤ ∧
      ∀ᵐ W ∂(Measure.pi fun _ : ((𝔇.fresh (S.historyForm 𝔇 β x n
          (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxBonds
            (𝔇.op (n + 1)) X ↦ haar G),
        ∀ V : GField G (S.cubeSystem.cellNum (n + 1)),
          GField.restrict (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
            (historyCoeff β x n)).term i).label.offBoxBonds (𝔇.op (n + 1)) X) V = W →
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toHistoryTests.regionTest (n + 1)
              (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                (historyCoeff β x n)).term i).label.ord_le)
              ((S.cubeSystem.pi (n + 1) ((𝔇.fresh (S.historyForm 𝔇 β x n
                (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.ord_le).unionSites
                  X) V ≠ 0 →
            B.factor.restMeasure {r | r ∈ R₀ ∧
              ∃ y : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                  (historyCoeff β x n)).term i).Field,
                B.localParam (𝔇.op (n + 1)) y = ((((𝔇.fresh (S.historyForm 𝔇 β x n
                  (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxEquiv
                    (𝔇.op (n + 1)) X G W).2, r) ∧
                ∃ o, hXo.IsStageChainRoom 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
                  (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                    (historyCoeff β x n)).term i).data y)
                  ((hXo.stageSlabEquiv
                    (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG hℓ).symm
                    ((((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                      (historyCoeff β x n)).term i).label.offBoxEquiv (𝔇.op (n + 1)) X G W).1,
                      o))} ≠ 0 := by
  sorry

/-- **At almost every field off the box at which the test function of the component does not
vanish, the rests at which the domain of the composite of the stages has interior points are not
null** (Core, `lem:stage-coordinates`, `prop:preparatory`, `lem:old-tests`; the analytic content of
`def:density`(iv) for the operation, `exists_measure_stageChainDomain_ne_zero_historyDensity`): for
some measurable set `R₀` of rests of finite measure, at almost every field `W` on the bonds of `X`
off its box which some field `V_{n+1}` of the torus at which the test function `χ_{n+1}(X)` of `X`
does not vanish extends, the rests `r ∈ R₀` such that, at an old field `y` with the Haar field
`W_near` near `X` and the rest `r`, the variables `o` of the level `n + 1` other than the field on
the slab at which the composite of the stages at the data of the label is defined (with `W_slab` on
the slab) have interior points, are not null.

Proof: by `exists_isStageChainRoom_historyDensity`, the rests at which every stage holds with room
at some point `o` are not null; such a point is an interior point of the domain of the composite
(`MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`: the domains of the stages are
neighbourhoods and their maps continuous there), and the variables of the level `n + 1` are
continuous in `o` (`Label.IsSmallOld.continuous_stageSlabEquiv_symm`).  `X` is a union of cubes of
`𝗌_{n+1}` (the relic regions of the labels of a run are confined, `Label.ConfinedRelics`, and
`CubeSystem.s_side_dvd_r`), so that the test function of `X` controls the field near its boundary.

The statement does not read the field of the term off `X` nor the values of the data of the stages
at which the local data of the composite are taken (`HaarBlock.localData`): it is stated at the
data of the label at an old field `y` with the given parameters, and the domain there is the domain
at the local data of these parameters, whatever these values
(`HaarBlock.IsLocalOn.stageChainDomain_data_eq`).

Tentative: the clause `mass_ne_zero` which this serves is not stated in the Core
(`Core/ComponentIntegral.lean`, implementation notes); the reduction to interior points and to the
test function of `X` (in place of that of the new label,
`exists_measure_stageChainDomain_ne_zero_historyDensity`) is ours. -/
theorem exists_nonempty_interior_stageChainDomain_historyDensity [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hS : X.1 ∈ S.historyOldComponents 𝔇 β x n hn i)
    (hXo : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld
      (𝔇.op (n + 1)).toOperationParams X)
    (B : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) i).HaarBlock X
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X)
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarBond (𝔇.op (n + 1)).toOperationParams X))
    (hB : B.IsLocalOn (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.componentLayerBonds X)) {c : ℝ}
    (hc : 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c)
    (hN : 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op (n + 1)) (n + 1))
    (hℓ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsolatedRelics) :
    ∃ R₀ : Set B.factor.Rest, MeasurableSet R₀ ∧ B.factor.restMeasure R₀ < ⊤ ∧
      ∀ᵐ W ∂(Measure.pi fun _ : ((𝔇.fresh (S.historyForm 𝔇 β x n
          (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxBonds
            (𝔇.op (n + 1)) X ↦ haar G),
        ∀ V : GField G (S.cubeSystem.cellNum (n + 1)),
          GField.restrict (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
            (historyCoeff β x n)).term i).label.offBoxBonds (𝔇.op (n + 1)) X) V = W →
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toHistoryTests.regionTest (n + 1)
              (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                (historyCoeff β x n)).term i).label.ord_le)
              ((S.cubeSystem.pi (n + 1) ((𝔇.fresh (S.historyForm 𝔇 β x n
                (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.ord_le).unionSites
                  X) V ≠ 0 →
            B.factor.restMeasure {r | r ∈ R₀ ∧
              ∃ y : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                  (historyCoeff β x n)).term i).Field,
                B.localParam (𝔇.op (n + 1)) y = ((((𝔇.fresh (S.historyForm 𝔇 β x n
                  (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxEquiv
                    (𝔇.op (n + 1)) X G W).2, r) ∧
                (interior {o | (hXo.stageSlabEquiv
                    (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG hℓ).symm
                    ((((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                      (historyCoeff β x n)).term i).label.offBoxEquiv (𝔇.op (n + 1)) X G W).1,
                      o) ∈
                  hXo.stageChainDomain 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
                    (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                      (historyCoeff β x n)).term i).data y)}).Nonempty} ≠ 0 := by
  obtain ⟨R₀, hR₀, hfin, h⟩ := S.exists_isStageChainRoom_historyDensity 𝔇 β x hR hop hx hreg hn
    hnum i X hS hXo B hB hc hN hℓ
  refine ⟨R₀, hR₀, hfin, ?_⟩
  filter_upwards [h] with W hW V hVW hV h0
  refine hW V hVW hV (measure_mono_null ?_ h0)
  rintro r ⟨hr, y, hy, o, ho⟩
  refine ⟨hr, y, hy, o, ?_⟩
  -- a point at which every stage holds with room is an interior point of the domain
  exact preimage_interior_subset_interior_preimage
    ((hXo.continuous_stageSlabEquiv_symm _ hℓ).comp (Continuous.prodMk_right _))
    (hN.mem_interior_stageChainDomain hc (hop.two_mul_aStar_le_a₁v (n + 1) hn) hXo 𝔇.hL _
      (fun j _ ↦ (hR.ε_eq j).trans_ne (ENNReal.ofReal_pos.2
        (S.couplingThreshold_ref_pos PC.A₀_pos PC.p₀ j)).ne') ho)

/-- **The coordinates of the stages reach the domain of their composite on a set of positive
measure where the new test function does not vanish** (`def:density`(iv), `lem:stage-coordinates`;
equivalent to `mass_ne_zero_componentIntegral_historyDensity`, since the density of the composite is
positive on its domain, `IsStageNumbers.mass_componentIntegral_ne_zero_iff`): with the parameters
cut off to `univ ×ˢ R₀` for some measurable set `R₀` of rests of finite measure, at almost every
field `W` off the box of `X` with an extension at which the test function of the new label does not
vanish, the coordinates `β` whose parameters lie in the cut-off and whose variables of the level `n`
lie in the domain of the composite of the stages, at the local data of the parameters, have
positive measure.

The statement holds for all values `x₀` and `c₀` of the local data (`HaarBlock.localData`): for a
block in local form, the domain of the composite reads them nowhere
(`HaarBlock.IsLocalOn.stageChainDomain_data_eq`: the stages read the data on bonds of `𝖣_X` off the
bonds of the block, `Label.IsSmallOld.stageDataReadBonds_subset`).

Proof: the new test function does not vanish on `X`, a component of the first class
(`HistoryTests.regionTest_unionSites_ne_zero_of_labelTest_rLabel_ne_zero`); by
`exists_nonempty_interior_stageChainDomain_historyDensity` the rests whose sections of the domain
have interior points are not null, and these sections have positive measure
(`isOpenPosMeasure_fieldOrCoordMeasure`); so has the set, by Tonelli
(`MeasureTheory.Measure.measure_prod_ne_zero_iff_right`).

Tentative: the clause `mass_ne_zero` is not stated in the Core (`Core/ComponentIntegral.lean`,
implementation notes). -/
theorem exists_measure_stageChainDomain_ne_zero_historyDensity [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hS : X.1 ∈ S.historyOldComponents 𝔇 β x n hn i)
    (hXo : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld
      (𝔇.op (n + 1)).toOperationParams X)
    (B : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) i).HaarBlock X
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X)
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarBond (𝔇.op (n + 1)).toOperationParams X))
    (hB : B.IsLocalOn (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.componentLayerBonds X)) {c : ℝ}
    (hc : 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c)
    (hN : 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op (n + 1)) (n + 1))
    (hℓ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsolatedRelics)
    (x₀ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).Field)
    (c₀ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X →
      G.carrier) :
    ∃ R₀ : Set B.factor.Rest, MeasurableSet R₀ ∧ B.factor.restMeasure R₀ < ⊤ ∧
      ∀ ρ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
          (historyCoeff β x n)).term i).label.RChoice,
        ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams →
          ρ.treated ⊆ S.historyOldComponents 𝔇 β x n hn i → X.1 ∈ ρ.first →
            ∀ᵐ W ∂(Measure.pi fun _ : ((𝔇.fresh (S.historyForm 𝔇 β x n
                (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxBonds
                  (𝔇.op (n + 1)) X ↦ haar G),
              ∀ V : GField G (S.cubeSystem.cellNum (n + 1)),
                GField.restrict (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                  (historyCoeff β x n)).term i).label.offBoxBonds (𝔇.op (n + 1)) X) V = W →
                (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toHistoryTests.labelTest
                    (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                      (historyCoeff β x n)).term i).label.rLabel ρ
                        (S.cubeSystem.lt_L_mul_R_of_le_L 𝔇.hL (n + 1))) V ≠ 0 →
                  ((((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                    (historyCoeff β x n)).term i).label.stageOtherMeasure (𝔇.op (n + 1)) X
                      (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG).prod
                        B.factor.restMeasure)
                    {β | (B.stageVarEquiv hXo hℓ
                        (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG (W, β)).1 ∈
                          Set.univ ×ˢ R₀ ∧
                      (B.stageVarEquiv hXo hℓ
                        (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG (W, β)).2 ∈
                          hXo.stageChainDomain 𝔇.hL
                            (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
                            (B.localData (𝔇.op (n + 1)) x₀ c₀ (B.stageVarEquiv hXo hℓ
                              (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG
                                (W, β)).1)} ≠ 0 := by
  obtain ⟨R₀, hR₀, hfin, h⟩ := S.exists_nonempty_interior_stageChainDomain_historyDensity 𝔇 β x hR
    hop hx hreg hn hnum i X hS hXo B hB hc hN hℓ
  have hs := 𝔇.stateLocal_freshForm (S.stateLocal_historyForm 𝔇 β x n _) hn
    (historyCoeff β x n) i
  have hcl := 𝔇.componentLocal_freshForm (S.componentLocal_historyForm 𝔇 β x n _) hn
    (historyCoeff β x n) i
  refine ⟨R₀, hR₀, hfin, fun ρ hρ _ hXf ↦ h.mono fun W hW V hV hT ↦ ?_⟩
  have hpos := hW V hV (HistoryTests.regionTest_unionSites_ne_zero_of_labelTest_rLabel_ne_zero _ hρ
    _ hXf hT)
  refine (Measure.measure_prod_ne_zero_iff_right ?_).2 fun h0 ↦ hpos (measure_mono_null ?_ h0)
  · exact ((B.stageVarEquiv hXo hℓ _).measurable.comp measurable_prodMk_left)
      ((measurable_fst (MeasurableSet.univ.prod hR₀)).inter
        (MeasurableSet.setOf_mem_prod_comp (hN.measurableSet_stageChainDomain_uncurry hc hXo 𝔇.hL)
          (B.measurable_localData _ x₀ c₀)))
  -- at the rests of `hpos` the section of the set has interior points, hence positive measure
  rintro r ⟨hr, y, hy, hint⟩
  refine (Measure.measure_pos_of_nonempty_interior _ (hint.mono (interior_mono fun o ho ↦ ?_))).ne'
  refine ⟨⟨Set.mem_univ _, hr⟩, ?_⟩
  rw [B.stageVarEquiv_apply, ← hy, ← hB.stageChainDomain_data_eq hXo x₀ c₀ hs hcl]
  exact ho

/-- **The masses of the integral of a component in the coordinates of the stages do not vanish
where the new test function does not** (`def:density`(iv); `ROperationData.IsConstruction`, clause
`mass_ne_zero`), with the parameters cut off to `univ ×ˢ R₀` for some measurable set `R₀` of rests
of finite measure.  The masses are monotone in the cut-off
(`IsStageNumbers.mass_componentIntegral_mono`), so the clause then holds for every larger cut-off.
The cut-off is part of the conclusion: for a cut-off given in advance, such as one which contains
only the rests of the support of the integrand, the clause fails when that support is null.  The
expected `R₀` is the set of the rests whose outer variables lie in the Core's balls
`g_j ‖A'(b)‖ ≤ a_8/2` (`def:step-operation`), where the density of the coordinates of the stages
has positive mass at the fields `W` whose new test function does not vanish.

The density of the composite of the stages is positive on its domain, so the mass does not vanish
iff the coordinates reaching the domain have positive measure
(`IsStageNumbers.mass_componentIntegral_ne_zero_iff`):
`exists_measure_stageChainDomain_ne_zero_historyDensity`, which rests on the debt (`sorry`)
`exists_isStageChainRoom_historyDensity` and the two analytic inputs of
`MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`.  Tentative: the clause is not
stated in the Core (`Core/ComponentIntegral.lean`, implementation notes). -/
theorem mass_ne_zero_componentIntegral_historyDensity [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hS : X.1 ∈ S.historyOldComponents 𝔇 β x n hn i)
    (hXo : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld
      (𝔇.op (n + 1)).toOperationParams X)
    (B : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) i).HaarBlock X
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X)
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarBond (𝔇.op (n + 1)).toOperationParams X))
    (hB : B.IsLocalOn (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.componentLayerBonds X)) {c : ℝ}
    (hc : 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c)
    (hN : 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op (n + 1)) (n + 1))
    (hℓ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsolatedRelics)
    (x₀ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).Field)
    (c₀ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X →
      G.carrier) :
    ∃ R₀ : Set B.factor.Rest, ∃ hR₀ : MeasurableSet R₀, B.factor.restMeasure R₀ < ⊤ ∧
      ∀ ρ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
          (historyCoeff β x n)).term i).label.RChoice,
        ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams →
          ρ.treated ⊆ S.historyOldComponents 𝔇 β x n hn i → X.1 ∈ ρ.first →
            ∀ᵐ W ∂(Measure.pi fun _ : ((𝔇.fresh (S.historyForm 𝔇 β x n
                (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxBonds
                  (𝔇.op (n + 1)) X ↦ haar G),
              ∀ V : GField G (S.cubeSystem.cellNum (n + 1)),
                GField.restrict (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                  (historyCoeff β x n)).term i).label.offBoxBonds (𝔇.op (n + 1)) X) V = W →
                (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toHistoryTests.labelTest
                    (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                      (historyCoeff β x n)).term i).label.rLabel ρ
                        (S.cubeSystem.lt_L_mul_R_of_le_L 𝔇.hL (n + 1))) V ≠ 0 →
                  (hN.componentIntegral hc B hXo hℓ 𝔇.hL x₀ c₀
                    (MeasurableSet.univ.prod hR₀)).mass W ≠ 0 := by
  obtain ⟨R₀, hR₀, hfin, h⟩ := S.exists_measure_stageChainDomain_ne_zero_historyDensity 𝔇 β x hR
    hop hx hreg hn hnum i X hS hXo B hB hc hN hℓ x₀ c₀
  exact ⟨R₀, hR₀, hfin, fun ρ hρ hρS hXf ↦ (h ρ hρ hρS hXf).mono fun W hW V hV hT ↦
    (hN.mass_componentIntegral_ne_zero_iff hc B hXo hℓ 𝔇.hL x₀ c₀ _ W).2 (hW V hV hT)⟩

/-- **The old fields which the integral of a component in the coordinates of the stages gives lie
over the field `V_{n+1}` on the slab** (Core, `eq:preparatory-field`, `lem:stage-coordinates`):
where the density does not vanish, the variables of the level `n + 1` are in the domain of the
composite of the stages, and the averages of the last stage on the slab, the field `V_{n+1}` there,
are the field `W` on the slab from which the composite starts
(`MinimiserConstants.IsStageNumbers.isOverSlab_componentIntegral`).  The terms of `F_{n+1} T ϱ^h_n`
have averaged data and states local component by component, which it needs. -/
theorem isOverSlab_componentIntegral_historyDensity {n : ℕ} (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hXo : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld
      (𝔇.op (n + 1)).toOperationParams X)
    (B : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) i).HaarBlock X
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X)
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarBond (𝔇.op (n + 1)).toOperationParams X))
    (hB : B.IsLocalOn (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.componentLayerBonds X)) {c : ℝ}
    (hc : 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c)
    (hN : 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op (n + 1)) (n + 1))
    (hℓ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsolatedRelics)
    (x₀ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).Field)
    (c₀ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X →
      G.carrier)
    {R : Set (((((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.nearHaarBonds (𝔇.op (n + 1)) X) → G.carrier) ×
        B.factor.Rest)}
    (hRm : MeasurableSet R) :
    (hN.componentIntegral hc B hXo hℓ 𝔇.hL x₀ c₀ hRm).IsOverSlab :=
  hN.isOverSlab_componentIntegral hc hXo hℓ 𝔇.hL x₀ c₀ hRm
    (𝔇.stateLocal_freshForm (S.stateLocal_historyForm 𝔇 β x n _) hn (historyCoeff β x n) i)
    (𝔇.componentLocal_freshForm (S.componentLocal_historyForm 𝔇 β x n _) hn
      (historyCoeff β x n) i) hB
    (Density.hasAveragedData_term_mulFactor_stepOpt
      (S.hasAveragedData_historyDensity 𝔇 β x n _) _ _ i)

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

The integrals are asked in the components on which the operation acts (`historyOldComponents`),
one component at a time (`HasROperationData.of_forall_exists`).

The component form is the one which the run carries (`historyForm`): its splitting sends each
variable of an earlier step, the outer variable `A'^out` among them, to the component which its bond
meets, with its own measure.  So the change of variables of a component concerns the fields of this
component alone.

The integral of a component is the one of the Core, in the coordinates of the stages
(`MinimiserConstants.IsStageNumbers.componentIntegral`), on a Haar block of the data of the stages
whose rests are bounded on the support of the integrand
(`exists_haarBlock_isRestFiniteOn_historyDensity`), with the parameters cut off to these rests and
to a set of rests of finite measure on which the masses do not vanish (the Core's balls of the outer
variables; `mass_ne_zero_componentIntegral_historyDensity`, and the masses are monotone in the
cut-off).  It is a change of variables
(`IsStageNumbers.isChangeOfVariables_componentIntegral`) onto a set which carries the integrand
times `Π^Θ_X` (`HaarBlock.IsLocalOn.nearFields_mem_stageCarrier`), by
`mem_image_stageChain_historyDensity`.  The old fields lie over the field on the slab
(`isOverSlab_componentIntegral_historyDensity`).  The masses are bounded, since the cut-off has
finite measure (`IsStageNumbers.exists_mass_componentIntegral_le`).  The last clause is
`mass_ne_zero_componentIntegral_historyDensity`, which rests on the debt (`sorry`)
`exists_isStageChainRoom_historyDensity`, the only open leaf of this file, and on the analytic
inputs of `MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`:
the bound `ROperationData.lintegral_relicDensity_relicBlock_le_one` on which the rests of the block
rest (`exists_haarBlock_isRestFiniteOn_historyDensity`) is proved.  Tentative: the clause
`mass_ne_zero` of `IsConstruction` is not stated in the Core (`Core/ComponentIntegral.lean`,
implementation notes). -/
theorem exists_isConstruction_rOperationData_historyDensity [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇)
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
  -- The numbers of the stages at the order `n + 1`.
  obtain ⟨c, hc, hstage⟩ := hop.exists_isStageConstant
  have hN := hstage x hx (n + 1) hn
  rw [coupling_historyDensity]
  -- Component by component: the integral in the coordinates of the stages, on a Haar block of the
  -- data of the stages in local form on the layers which meet the component.
  refine DensityTerm.ComponentForm.HasROperationData.of_forall_exists fun X hS hXo ↦ ?_
  obtain ⟨B, hB, R', hR'm, hR'fin, hR'sup⟩ :=
    S.exists_haarBlock_isRestFiniteOn_historyDensity 𝔇 β x hx hn i X hS
  have hℓ := (Density.isSpaced_label_stepOpt (S.isSpaced_label_historyDensity 𝔇 β x n _) _
    i).isolatedRelics
  have hs := 𝔇.stateLocal_freshForm (S.stateLocal_historyForm 𝔇 β x n _) hn
    (historyCoeff β x n) i
  have hcl := 𝔇.componentLocal_freshForm (S.componentLocal_historyForm 𝔇 β x n _) hn
    (historyCoeff β x n) i
  -- The parameters are cut off to the rests of the support of the integrand and to a set of rests
  -- of finite measure on which the masses do not vanish.
  obtain ⟨R₀, hR₀m, hR₀fin, hmass⟩ := S.mass_ne_zero_componentIntegral_historyDensity 𝔇 β x hR
    hop hx hreg hn hnum i X hS hXo B hB hc hN hℓ (Classical.arbitrary _) 1
  refine ⟨hN.componentIntegral hc B hXo hℓ 𝔇.hL (Classical.arbitrary _) 1
      (MeasurableSet.univ.prod (hR'm.union hR₀m)),
    ⟨⟨_, hN.isChangeOfVariables_componentIntegral hc B hXo hℓ 𝔇.hL _ 1
        (MeasurableSet.univ.prod (hR'm.union hR₀m)),
      fun y hy Rb hRb ↦ hB.nearFields_mem_stageCarrier hXo _ 1 _ hs hcl
        ⟨Set.mem_univ _, Or.inl (hR'sup _ ⟨y, hy, rfl⟩)⟩
        (S.mem_image_stageChain_historyDensity 𝔇 β x hop hx hn i X hXo hRb)⟩,
      S.isOverSlab_componentIntegral_historyDensity 𝔇 β x hn i X hXo B hB
        hc hN hℓ _ 1 (MeasurableSet.univ.prod (hR'm.union hR₀m)),
      hN.exists_mass_componentIntegral_le hc B hXo hℓ 𝔇.hL _ 1 (hR'm.union hR₀m)
        (measure_union_lt_top hR'fin hR₀fin),
      fun ρ hρ hρS hρX ↦ (hmass ρ hρ hρS hρX).mono fun W hW V hV hT ↦
        (pos_iff_ne_zero.2 (hW V hV hT) |>.trans_le <| hN.mass_componentIntegral_mono hc B hXo hℓ
          𝔇.hL _ 1 _ _ (Set.prod_mono subset_rfl Set.subset_union_right) W).ne'⟩⟩

/-- **No term of the densities of a history is dropped** by the operation (Core,
`thm:r-operation`(i); `RunData.next`, `RunData.HasROperationData`). -/
theorem hasROperationData_historyDensity [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    𝔇.HasROperationData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le hn)) (historyCoeff β x n) :=
  S.exists_isConstruction_rOperationData_historyDensity 𝔇 β x hR hop hx hreg hn hnum

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
