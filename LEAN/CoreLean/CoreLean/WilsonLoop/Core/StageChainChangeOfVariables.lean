module

public import CoreLean.WilsonLoop.Core.StageChainStep

/-!
# The composite of the stages of the operation on a component is a change of variables

The stages `j = h, …, n - 1` of the operation `𝐑` on a small and old component `X` are the steps of
a chain (`Core/StageChainStep.lean`): the stage `j = h + m` keeps some variables, which it reads as
fixed fields, and replaces the averages `W` on `𝖼(D_j)` and the coordinates `B_j` on `D*_j` by the
field `Ψ(W, g_j B_j)` on `𝖻(D_j)` (`eq:preparatory-field`).  This file proves that their composite
carries the measure of the variables of the integral of the component, with the product of the
densities of the stages, to the product Haar measure of the old fields (`thm:r-operation`(v),
`lem:stage-coordinates`(iii)).

Each stage is a change of variables at every value of the kept variables: the change of variables of
the coordinates of the stage (`IsStageNumbers.isChangeOfVariables`, `lem:stage-coordinates`(iii))
transported through the reindexings of its variables (`IsChangeOfVariables.transport`).  It is
injective there: `W` is recovered as the average of the field and `B_j` from the field
(`thm:fluctuation-coordinates`(i), (ii)), `g_j > 0`.  The map and the density of the stage are Borel
in the kept variables and the taken ones jointly (`Core/StageMapMeasurability.lean`).  The chain
lemma `isChangeOfVariables_chain_of_standardBorel` composes the stages.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.image_stageMap`: the image of the domain of the coordinates
  of a stage under `(W, B) ↦ Ψ(W, g_j B)` is the image of the coordinates (`stageImage`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.injOn_stageMap`: the map of the coordinates
  of a stage is injective on its domain (`thm:fluctuation-coordinates`(ii)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageStep`: a stage on
  the variables of the chain is a change of variables (`lem:stage-coordinates`(iii)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageChain`: the
  composite of the stages (`thm:r-operation`(v), `lem:stage-coordinates`(iii)).

## References

* Core, `lem:stage-coordinates`, `thm:fluctuation-coordinates`, `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory Function

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ}

/-! ### The map of the coordinates of a stage -/

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ}
  (hm : P.oldOrder n + m < n)

/-- **The image of the domain of the coordinates of a stage** under `(W, B) ↦ Ψ(W, g_j B)`,
`j = h + m`, is the image of the coordinates (`stageImage`), for `g_j ≠ 0`: `B ↦ g_j B` maps the
ball `g_j ‖B‖_∞ ≤ a_8` onto `‖B̃‖_∞ ≤ a_8`. -/
theorem image_stageMap (hg : 𝔫.g (P.oldOrder n + m) ≠ 0) (V : Data G C.toScales) :
    hX.stageMap hL 𝔫 m hm V '' hX.stageCoordinateDomain hL 𝔫 m hm V =
      hX.stageImage hL 𝔫 m hm V := by
  have h : hX.stageMap hL 𝔫 m hm V = (fun p ↦ fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
      (hX.stageReference hL 𝔫 m hm V p.1) p.2) ∘ fun q ↦ (q.1, 𝔫.g (P.oldOrder n + m) • q.2) :=
    rfl
  rw [h, Set.image_comp, stageImage]
  congr 1
  ext ⟨W, B⟩
  simp only [stageCoordinateDomain, stageCoordinateBall, Set.mem_image, Set.mem_prod,
    Set.mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
  refine ⟨?_, fun ⟨hW, hB⟩ ↦ ⟨W, (𝔫.g (P.oldOrder n + m))⁻¹ • B, ⟨hW, ?_⟩, rfl, ?_⟩⟩
  · rintro ⟨W, B, ⟨hW, hB⟩, rfl, rfl⟩
    exact ⟨hW, hB⟩
  · rwa [smul_inv_smul₀ hg]
  · exact smul_inv_smul₀ hg B

variable (V₀ : Data G C.toScales)

/-- The section of the domain of a stage at the kept variables `p`: the taken variables which lie,
as averages and coordinates, in the domain of the coordinates at the data overwritten by `p`. -/
theorem preimage_prodMk_stageStepDomain
    (p : (i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) :
    Prod.mk p ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀ =
      stageInEquiv 𝔫 hm ⁻¹' hX.stageCoordinateDomain hL 𝔫 m hm (V₀.overwrite _ p) :=
  rfl

/-- The domain of a stage as a step of the chain is the preimage of the uncurried domain of the
coordinates under `(p, q) ↦ (V₀ overwritten by p, q reindexed)`. -/
theorem stageStepDomain_eq_preimage :
    hX.stageStepDomain hL 𝔫 hm V₀ =
      (fun q ↦ (V₀.overwrite _ q.1, stageInEquiv 𝔫 hm q.2)) ⁻¹'
        {q | q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1} :=
  rfl

/-- **The domain of a stage as a step of the chain is Borel.** -/
theorem measurableSet_stageStepDomain : MeasurableSet (hX.stageStepDomain hL 𝔫 hm V₀) := by
  rw [stageStepDomain_eq_preimage]
  exact (hX.measurableSet_stageCoordinateDomain_uncurry hL 𝔫).preimage
    (((V₀.measurable_overwrite _).comp measurable_fst).prodMk
      ((stageInEquiv 𝔫 hm).measurable.comp measurable_snd))

include hm in
/-- **The domain of a stage on the variables of the chain is Borel.** -/
theorem measurableSet_stageStepSet : MeasurableSet (hX.stageStepSet hL 𝔫 V₀ m) := by
  rw [hX.stageStepSet_of_lt hL 𝔫 V₀ hm, ← MeasurableEquiv.coe_piFinsetUnionSplit]
  exact (hX.measurableSet_stageStepDomain hL 𝔫 hm V₀).preimage (MeasurableEquiv.measurable _)

end Label.IsSmallOld

namespace MinimiserConstants

open Label Label.IsSmallOld Measure

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

/-- **The map of the coordinates of a stage is injective on its domain** (Core,
`thm:fluctuation-coordinates`(ii) in the setting of `lem:stage-coordinates`(i)): `W` is the average
of `Ψ(W, g_j B)`, and `Ψ(W, ·)` is injective on the ball, with `g_j > 0`. -/
theorem IsStageNumbers.injOn_stageMap (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    Set.InjOn (hX.stageMap hL 𝔫 m hm V) (hX.stageCoordinateDomain hL 𝔫 m hm V) := by
  have h := injOn_fluctCoord (hG := 𝔫.cubeTest.hG) C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)) (hN.isReferenceFamily hc hX hL hm V)
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)
  intro p hp q hq he
  have he' := h (x₁ := (p.1, 𝔫.g (P.oldOrder n + m) • p.2))
    (x₂ := (q.1, 𝔫.g (P.oldOrder n + m) • q.2)) ⟨hp.1, hp.2⟩ ⟨hq.1, hq.2⟩ he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he'
  exact Prod.ext h₁ (smul_right_injective _ (hN.g_pos hm).ne' h₂)

/-! ### A stage on the variables which it takes -/

/-- **The map of a stage is Borel in the kept and the taken variables jointly**: on its domain it is
`Ψ(W, g_j B)` at the data overwritten by the kept variables (`measurable_stageMap_comp`). -/
theorem IsStageNumbers.measurable_stageStepMap (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (uncurry (hX.stageStepMap hL 𝔫 hm V₀)) := by
  classical
  rw [stageStepMap, uncurry_curry]
  refine Measurable.piecewise_of_restrict (hX.measurableSet_stageStepDomain hL 𝔫 hm V₀) ?_
    measurable_const
  exact (hX.stageOutEquiv 𝔫 hm).symm.measurable.comp (hN.measurable_stageMap_comp hc hX hL hm
    ((V₀.measurable_overwrite _).comp (measurable_fst.comp measurable_subtype_coe))
    ((stageInEquiv 𝔫 hm).measurable.comp (measurable_snd.comp measurable_subtype_coe))
    fun q ↦ q.2)

/-- **The density of a stage is Borel in the kept and the taken variables jointly**
(`measurable_stageDensity_comp`). -/
theorem IsStageNumbers.measurable_stageStepDensity (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (uncurry (hX.stageStepDensity hL 𝔫 hm V₀)) := by
  classical
  rw [stageStepDensity, uncurry_curry]
  refine Measurable.piecewise_of_restrict (hX.measurableSet_stageStepDomain hL 𝔫 hm V₀) ?_
    measurable_const
  exact ENNReal.measurable_ofReal.comp (hN.measurable_stageDensity_comp hc hX hL hm
    ((V₀.measurable_overwrite _).comp (measurable_fst.comp measurable_subtype_coe))
    ((stageInEquiv 𝔫 hm).measurable.comp (measurable_snd.comp measurable_subtype_coe))
    fun q ↦ q.2)

/-- **A stage is injective in the taken variables**, at every value `p` of the kept ones
(`injOn_stageMap`). -/
theorem IsStageNumbers.injOn_stageStepMap (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales)
    (p : (i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) :
    Set.InjOn (hX.stageStepMap hL 𝔫 hm V₀ p) (Prod.mk p ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀) :=
  ((hX.stageOutEquiv 𝔫 hm).symm.injective.injOn.comp
    ((hN.injOn_stageMap hc hX hL hm _).comp (stageInEquiv 𝔫 hm).injective.injOn fun _ hw ↦ hw)
    (Set.mapsTo_univ _ _)).congr (hX.eqOn_stageStepMap hL 𝔫 hm V₀ p).symm

/-- **A stage is a change of variables of the taken variables** (Core,
`lem:stage-coordinates`(iii)), at every value `p` of the kept ones:
`IsStageNumbers.isChangeOfVariables` at the data `V₀` overwritten by `p`, through the reindexings
`stageInEquiv` and `stageOutEquiv`, which preserve the measures. -/
theorem IsStageNumbers.isChangeOfVariables_stageStepMap (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales)
    (p : (i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) :
    IsChangeOfVariables (hX.stageStepMap hL 𝔫 hm V₀ p)
      ((Measure.pi fun i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm ↦
        fieldOrCoordMeasure G 𝔫.cubeTest.hG C.toScales.Bond i.1).restrict
          (Prod.mk p ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀))
      (hX.stageStepDensity hL 𝔫 hm V₀ p)
      ((Measure.pi fun i : ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm ↦
        fieldOrCoordMeasure G 𝔫.cubeTest.hG C.toScales.Bond i.1).restrict
          (hX.stageStepMap hL 𝔫 hm V₀ p '' (Prod.mk p ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀))) := by
  have hD := measurable_prodMk_left (x := p) (hX.measurableSet_stageStepDomain hL 𝔫 hm V₀)
  have h := (hN.isChangeOfVariables hc hX hL hm (V₀.overwrite _ p)).transport
    (stageInEquiv 𝔫 hm).measurableEmbedding (measurePreserving_stageInEquiv 𝔫 hm)
    (hX.stageOutEquiv 𝔫 hm).symm.measurableEmbedding
    ((hX.measurePreserving_stageOutEquiv 𝔫 hm).symm _)
  have himg : hX.stageStepMap hL 𝔫 hm V₀ p '' (Prod.mk p ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀) =
      (hX.stageOutEquiv 𝔫 hm).symm '' hX.stageImage hL 𝔫 m hm (V₀.overwrite _ p) := by
    rw [(hX.eqOn_stageStepMap hL 𝔫 hm V₀ p).image_eq, Set.image_comp, Set.image_comp,
      hX.preimage_prodMk_stageStepDomain, Set.image_preimage_eq _ (stageInEquiv 𝔫 hm).surjective]
    rw [hX.image_stageMap hL 𝔫 hm (hN.g_pos hm).ne']
  rw [himg]
  exact (h.congr_map_restrict hD (hX.eqOn_stageStepMap hL 𝔫 hm V₀ p).symm).congr_density_restrict
    hD (hX.eqOn_stageStepDensity hL 𝔫 hm V₀ p).symm

/-! ### A stage on the variables of the chain -/

/-- **A stage on the variables of the chain is Borel.** -/
theorem IsStageNumbers.measurable_stageStep (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (hX.stageStep hL 𝔫 V₀ m) := by
  rw [hX.stageStep_of_lt hL 𝔫 V₀ hm]
  exact measurable_piFinsetUnionSkew (hN.measurable_stageStepMap hc hX hL hm V₀)

/-- **The density of a stage on the variables of the chain is Borel.** -/
theorem IsStageNumbers.measurable_stageStepWeight (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (hX.stageStepWeight hL 𝔫 V₀ m) := by
  rw [hX.stageStepWeight_of_lt hL 𝔫 V₀ hm, ← MeasurableEquiv.coe_piFinsetUnionSplit]
  exact (hN.measurable_stageStepDensity hc hX hL hm V₀).comp (MeasurableEquiv.measurable _)

/-- **A stage on the variables of the chain is injective on its domain.** -/
theorem IsStageNumbers.injOn_stageStep (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Set.InjOn (hX.stageStep hL 𝔫 V₀ m) (hX.stageStepSet hL 𝔫 V₀ m) := by
  rw [hX.stageStep_of_lt hL 𝔫 V₀ hm, hX.stageStepSet_of_lt hL 𝔫 V₀ hm]
  exact injOn_piFinsetUnionSkew (hN.injOn_stageStepMap hc hX hL hm V₀)

/-- **A stage on the variables of the chain is a change of variables** (Core,
`lem:stage-coordinates`(iii)): it carries the measure of the variables of the level `h + m + 1` on
its domain, with its density, to the measure of the variables of the level `h + m` on the image.  It
changes the taken variables at every value of the kept ones
(`isChangeOfVariables_piFinsetUnionSkew_of_standardBorel`). -/
theorem IsStageNumbers.isChangeOfVariables_stageStep (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    IsChangeOfVariables (hX.stageStep hL 𝔫 V₀ m)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + (m + 1))).restrict (hX.stageStepSet hL 𝔫 V₀ m))
      (hX.stageStepWeight hL 𝔫 V₀ m)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m)).restrict
        (hX.stageStep hL 𝔫 V₀ m '' hX.stageStepSet hL 𝔫 V₀ m)) := by
  rw [hX.stageStep_of_lt hL 𝔫 V₀ hm, hX.stageStepSet_of_lt hL 𝔫 V₀ hm,
    hX.stageStepWeight_of_lt hL 𝔫 V₀ hm]
  exact isChangeOfVariables_piFinsetUnionSkew_of_standardBorel _
    (hN.measurable_stageStepMap hc hX hL hm V₀) (hN.measurable_stageStepDensity hc hX hL hm V₀)
    (hX.measurableSet_stageStepDomain hL 𝔫 hm V₀) (hN.injOn_stageStepMap hc hX hL hm V₀)
    (ae_of_all _ (hN.isChangeOfVariables_stageStepMap hc hX hL hm V₀))

/-! ### The composite of the stages -/

/-- **The composite of the stages carries the measure of the variables of the integral of the
component with the product of the densities of the stages to the product Haar measure of the old
fields** (Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii) at the stages `h, …, n - 1`):
on the domain of the chain (`chainDomain`), with the density
`∏_{h ≤ j < n} g_j^{𝖽 #D*_j} 𝒥_j`, to the product of the Haar measures of the fields of the level
`h` on the image.  The stage `j` reads the fixed fields from `V₀` overwritten by the variables of
the chain which it keeps.  With `V₀` the data of the label, the stage `j` reads the values of
`def:successive-sequences`(ii); that identification, and that of the levels `n`, `h` with the
variables of the integral and the old fields, is a step of
`ParameterConstants.TubeSetting.exists_isConstruction_rOperationData_historyDensity`.

The stages are changes of variables (`isChangeOfVariables_stageStep`), injective on their domains
(`injOn_stageStep`), and the chain lemma composes them
(`isChangeOfVariables_chain_of_standardBorel`). -/
theorem IsStageNumbers.isChangeOfVariables_stageChain (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (V₀ : Data G C.toScales) :
    IsChangeOfVariables (hX.stageChain hL 𝔫 V₀ 0)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + (n - P.oldOrder n))).restrict
          (chainDomain (X := fun m ↦
            ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
            (hX.stageChain hL 𝔫 V₀) (hX.stageStepSet hL 𝔫 V₀) 0))
      (fun x ↦ ∏ k ∈ range (n - P.oldOrder n),
        hX.stageStepWeight hL 𝔫 V₀ k (hX.stageChain hL 𝔫 V₀ (k + 1) x))
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + 0)).restrict
        (hX.stageChain hL 𝔫 V₀ 0 ''
          chainDomain (X := fun m ↦
            ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
            (hX.stageChain hL 𝔫 V₀) (hX.stageStepSet hL 𝔫 V₀) 0)) := by
  rw [range_eq_Ico]
  exact isChangeOfVariables_chain_of_standardBorel
    (π := fun m ↦ ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
    (hX.stageChain_self hL 𝔫 V₀) (fun _ hm ↦ hX.stageChain_of_lt hL 𝔫 V₀ hm)
    (fun _ hm ↦ hN.measurable_stageStep hc hX hL (by omega) V₀)
    (fun _ hm ↦ hN.measurable_stageStepWeight hc hX hL (by omega) V₀)
    (fun _ hm ↦ hX.measurableSet_stageStepSet hL 𝔫 (by omega) V₀)
    (fun _ hm ↦ hN.isChangeOfVariables_stageStep hc hX hL (by omega) V₀)
    (fun _ hm ↦ hN.injOn_stageStep hc hX hL (by omega) V₀) (Nat.zero_le _)

end MinimiserConstants

end WilsonLoop

end CoreLean
