module

public import CoreLean.WilsonLoop.Core.StageCascadeContinuity
public import CoreLean.WilsonLoop.ForMathlib.Topology.ChainContinuousOn

/-!
# The composite of the stages is continuous in the fixed fields

The old fields of a component are the composite of the stages of the operation, applied to the
variables of the integral, at the data which the stages do not integrate (Core,
`thm:r-operation`(v), `lem:stage-coordinates`(iii); `Core/StageChainStep.lean`).  This file proves
that the composite and its density are continuous in the data and the variables jointly, on the
domain of the composite.

**This is `lem:stage-coordinates`(iii) with the data as a parameter, which the Core does not state**
(see `Core/StageReferenceContinuity.lean`); the Supplement's `S-prop:flat-values` needs it.

## Main statements

* `MinimiserConstants.IsStageNumbers.continuousOn_stageChain_uncurry`,
  `MinimiserConstants.IsStageNumbers.continuousOn_stageChainWeight_uncurry`.
* `MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`: a point at which every stage
  holds with room is an interior point of the domain of the chain.

## References

* Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii), `eq:stage-jacobian`.
-/

@[expose] public section

open Finset Function MeasurableEquiv

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open GaugeGroup

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
  {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

section Step

variable (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
  (ha : 2 * P.aStar ≤ K.a₁v) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
include hN hc ha

/-- **The map of a stage is continuous in the data, the kept and the taken variables jointly** on
its domain. -/
theorem IsStageNumbers.continuousOn_stageStepMap_uncurry (hm : P.oldOrder n + m < n) :
    ContinuousOn (uncurry fun V₀ ↦ uncurry (hX.stageStepMap hL 𝔫 hm V₀))
      {q | q.2 ∈ hX.stageStepDomain hL 𝔫 hm q.1} := by
  have hq : Continuous fun q : Data G C.toScales ×
      ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm ↦
        (q.1.overwrite _ q.2.1, stageInEquiv 𝔫 hm q.2.2) :=
    ((Data.continuous_overwrite_uncurry _).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_stageInEquiv 𝔫 hm).comp (continuous_snd.comp continuous_snd))
  have h := (continuous_stageOutEquiv_symm hX 𝔫 hm).comp_continuousOn
    ((hN.continuousOn_stageMap hc ha hX hL hm).comp
      (s := {q | q.2 ∈ hX.stageStepDomain hL 𝔫 hm q.1}) hq.continuousOn
        fun q hq ↦ by simpa only [Set.mem_ofPred_eq, stageStepDomain] using hq)
  exact h.congr fun q hq ↦ hX.eqOn_stageStepMap hL 𝔫 hm q.1 q.2.1 hq

/-- **The density of a stage is continuous in the data, the kept and the taken variables jointly**
on its domain. -/
theorem IsStageNumbers.continuousOn_stageStepDensity_uncurry (hm : P.oldOrder n + m < n) :
    ContinuousOn (uncurry fun V₀ ↦ uncurry (hX.stageStepDensity hL 𝔫 hm V₀))
      {q | q.2 ∈ hX.stageStepDomain hL 𝔫 hm q.1} := by
  have hq : Continuous fun q : Data G C.toScales ×
      ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm ↦
        (q.1.overwrite _ q.2.1, stageInEquiv 𝔫 hm q.2.2) :=
    ((Data.continuous_overwrite_uncurry _).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_stageInEquiv 𝔫 hm).comp (continuous_snd.comp continuous_snd))
  have h := ENNReal.continuous_ofReal.comp_continuousOn
    ((hN.continuousOn_stageDensity hc ha hX hL hm).comp
      (s := {q | q.2 ∈ hX.stageStepDomain hL 𝔫 hm q.1}) hq.continuousOn
        fun q hq ↦ by simpa only [Set.mem_ofPred_eq, stageStepDomain] using hq)
  exact h.congr fun q hq ↦ hX.eqOn_stageStepDensity hL 𝔫 hm q.1 q.2.1 hq

/-- **A stage on the variables of the chain is continuous in the data and the variables jointly** on
its domain. -/
theorem IsStageNumbers.continuousOn_stageStep_uncurry (hm : P.oldOrder n + m < n) :
    ContinuousOn (uncurry fun V₀ ↦ hX.stageStep hL 𝔫 V₀ m)
      {q | q.2 ∈ hX.stageStepSet hL 𝔫 q.1 m} := by
  simp only [hX.stageStep_of_lt hL 𝔫 _ hm, hX.stageStepSet_of_lt hL 𝔫 _ hm]
  refine (continuousOn_piFinsetUnionSkew_uncurry
    (hN.continuousOn_stageStepMap_uncurry hc ha hX hL hm)).mono fun q hq ↦ ?_
  exact hq

/-- **The density of a stage on the variables of the chain is continuous in the data and the
variables jointly** on its domain. -/
theorem IsStageNumbers.continuousOn_stageStepWeight_uncurry (hm : P.oldOrder n + m < n) :
    ContinuousOn (uncurry fun V₀ ↦ hX.stageStepWeight hL 𝔫 V₀ m)
      {q | q.2 ∈ hX.stageStepSet hL 𝔫 q.1 m} := by
  simp only [hX.stageStepWeight_of_lt hL 𝔫 _ hm, hX.stageStepSet_of_lt hL 𝔫 _ hm]
  have he := (MeasurableEquiv.continuous_piFinsetUnionSplit
    (α := FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond)
    (ℓ.stageChainIndex_succ_eq (P := P.toOperationParams) (X := X) (Nat.le_add_right _ _) hm)
    (ℓ.disjoint_stageKeptIndex_stageInIndex hm)).comp (continuous_snd (X := Data G C.toScales))
  refine ((hN.continuousOn_stageStepDensity_uncurry hc ha hX hL hm).comp
    (continuous_fst.prodMk he).continuousOn (Set.mapsTo_preimage _ _)).mono fun q hq ↦ ?_
  exact hq

/-- **The map of a stage is continuous at a stage with room**, for `2 a_⋆ ≤ a^v_1` and thresholds
`ε_i ≠ 0` (Core, `lem:stage-coordinates`(i)): the conclusion of
`IsStageNumbers.continuousAt_stageMap` from the continuity on the domain of the coordinates, which
is a neighbourhood of the point (`IsStageNumbers.eventually_mem_stageCoordinateDomain`). -/
theorem IsStageNumbers.continuousAt_stageMap_of_le (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales}
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
        G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)}
    (hε : ∀ i ≤ n, 𝔫.ε i ≠ 0) (h : hX.StageRoom hL 𝔫 hm V p) :
    ContinuousAt (fun q ↦ hX.stageMap hL 𝔫 m hm q.1 q.2) (V, p) :=
  (hN.continuousOn_stageMap hc ha hX hL hm).continuousAt
    (hN.eventually_mem_stageCoordinateDomain hX hL hm hε h)

/-- **A point at which every stage holds with room is an interior point of the domain of the
chain of the stages** (Core, `lem:stage-coordinates`): at each stage the domain of the step is a
neighbourhood of the image of the point (`IsStageNumbers.eventually_mem_stageCoordinateDomain`)
and the step is continuous there (`IsStageNumbers.continuousAt_stageMap_of_le`), so that the point
is an interior point of the domain of the chain (`Function.mem_interior_chainDomain`). -/
theorem IsStageNumbers.mem_interior_stageChainDomain (V₀ : Data G C.toScales)
    {x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))}
    (hε : ∀ i ≤ n, 𝔫.ε i ≠ 0) (h : hX.IsStageChainRoom hL 𝔫 V₀ x) :
    x ∈ interior (hX.stageChainDomain hL 𝔫 V₀) := by
  have hlt : ∀ k ∈ Finset.Ico 0 (n - P.oldOrder n), P.oldOrder n + k < n := fun k hk ↦ by
    have := (Finset.mem_Ico.1 hk).2; omega
  exact Function.mem_interior_chainDomain (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X
      𝔫.cubeTest.hG (P.oldOrder n + m)) (hX.stageChain_self hL 𝔫 V₀)
    (fun m hm ↦ hX.stageChain_of_lt hL 𝔫 V₀ hm)
    (fun k hk ↦ stageStepSet_mem_nhds
      (hN.eventually_mem_stageCoordinateDomain hX hL (hlt k hk) hε (h k (hlt k hk))))
    fun k hk ↦ continuousAt_stageStep
      (hN.eventually_mem_stageCoordinateDomain hX hL (hlt k hk) hε (h k (hlt k hk)))
      (hN.continuousAt_stageMap_of_le hc ha hX hL (hlt k hk) hε (h k (hlt k hk)))

/-- **The composite of the stages is continuous in the data and the variables jointly** on its
domain (Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii)). -/
theorem IsStageNumbers.continuousOn_stageChain_uncurry (hm : m ≤ n - P.oldOrder n) :
    ContinuousOn (uncurry fun V₀ ↦ hX.stageChain hL 𝔫 V₀ m)
      {q | q.2 ∈ hX.stageChainDomain hL 𝔫 q.1} :=
  (continuousOn_chain_uncurry
    (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
    (E := hX.stageStepSet hL 𝔫) (hX.stageChain_self hL 𝔫)
    (fun V₀ _ hk ↦ hX.stageChain_of_lt hL 𝔫 V₀ hk)
    (fun _ hk ↦ hN.continuousOn_stageStep_uncurry hc ha hX hL (by omega)) hm).mono
      fun _ hq k hk ↦ hq k (by simp only [Finset.mem_Ico] at hk ⊢; omega)

/-- **The density of the composite of the stages is continuous in the data and the variables
jointly** on the domain of the composite (Core, `eq:stage-jacobian`). -/
theorem IsStageNumbers.continuousOn_stageChainWeight_uncurry :
    ContinuousOn (uncurry fun V₀ ↦ hX.stageChainWeight hL 𝔫 V₀)
      {q | q.2 ∈ hX.stageChainDomain hL 𝔫 q.1} := by
  intro q hq
  unfold ContinuousWithinAt
  simp only [uncurry, stageChainWeight]
  refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun k hk ↦ ?_)
    fun k _ ↦ hX.stageStepWeight_ne_top hL 𝔫 _ _ _
  have hk' := Finset.mem_range.1 hk
  exact ((hN.continuousOn_stageStepWeight_uncurry hc ha hX hL (m := k) (by omega)).comp
    (continuousOn_fst.prodMk
      (hN.continuousOn_stageChain_uncurry hc ha hX hL (m := k + 1) (by omega)))
    fun q hq ↦ hq k (by simpa using hk')) q hq

end Step

end MinimiserConstants

end WilsonLoop

end CoreLean
