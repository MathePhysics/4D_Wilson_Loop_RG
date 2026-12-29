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
* `MinimiserConstants.IsStageNumbers.measurable_stageChain_uncurry`,
  `measurableSet_stageChainDomain_uncurry`, `measurableSet_stageChainImage_uncurry`,
  `measurable_stageChainWeight_uncurry`, and the `_uncurry` forms of the lemmas on a stage: the
  composite, its domain, the image of the domain and its density are Borel in the data `V₀` and the
  variables jointly, so that the changes of variables at the data of the fields which the stages
  do not integrate can be integrated over these fields.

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

/-- **The domains of a stage as a step of the chain are Borel in the data and the variables
jointly.** -/
theorem measurableSet_stageStepDomain_uncurry :
    MeasurableSet {q : Data G C.toScales ×
        ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm |
      q.2 ∈ hX.stageStepDomain hL 𝔫 hm q.1} := by
  have hV : Measurable fun q : Data G C.toScales ×
      ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm ↦
        (q.1.overwrite _ q.2.1, stageInEquiv 𝔫 hm q.2.2) :=
    ((Data.measurable_overwrite_uncurry _).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        ((stageInEquiv 𝔫 hm).measurable.comp (measurable_snd.comp measurable_snd))
  refine ((hX.measurableSet_stageCoordinateDomain_uncurry hL 𝔫 (m := m) (hm := hm)).preimage
    hV).congr ?_
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, stageStepDomain]

/-- **The domain of a stage as a step of the chain is Borel.** -/
theorem measurableSet_stageStepDomain : MeasurableSet (hX.stageStepDomain hL 𝔫 hm V₀) :=
  (hX.measurableSet_stageStepDomain_uncurry hL 𝔫 hm).of_setOf_mem_prod V₀

include hm in
/-- **The domains of a stage on the variables of the chain are Borel in the data and the
variables jointly.** -/
theorem measurableSet_stageStepSet_uncurry :
    MeasurableSet {q : Data G C.toScales ×
        ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1)) |
      q.2 ∈ hX.stageStepSet hL 𝔫 q.1 m} := by
  refine ((hX.measurableSet_stageStepDomain_uncurry hL 𝔫 hm).preimage
    (measurable_fst.prodMk ((MeasurableEquiv.piFinsetUnionSplit
      (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
      (ℓ.disjoint_stageKeptIndex_stageInIndex hm)).measurable.comp measurable_snd))).congr ?_
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hX.stageStepSet_of_lt hL 𝔫 _ hm,
    MeasurableEquiv.coe_piFinsetUnionSplit, Function.comp_apply]
  exact Iff.rfl

include hm in
/-- **The domain of a stage on the variables of the chain is Borel.** -/
theorem measurableSet_stageStepSet : MeasurableSet (hX.stageStepSet hL 𝔫 V₀ m) :=
  MeasurableSet.of_setOf_mem_prod (s := fun V ↦ hX.stageStepSet hL 𝔫 V m)
    (hX.measurableSet_stageStepSet_uncurry hL 𝔫 hm) V₀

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

/-- **The map of a stage is Borel in the data, the kept and the taken variables jointly**: on its
domain it is `Ψ(W, g_j B)` at the data overwritten by the kept variables
(`measurable_stageMap_comp`). -/
theorem IsStageNumbers.measurable_stageStepMap_uncurry (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) :
    Measurable (uncurry fun V₀ ↦ uncurry (hX.stageStepMap hL 𝔫 hm V₀)) := by
  classical
  rw [show (uncurry fun V₀ ↦ uncurry (hX.stageStepMap hL 𝔫 hm V₀)) =
      {q : Data G C.toScales ×
        ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm |
          q.2 ∈ hX.stageStepDomain hL 𝔫 hm q.1}.piecewise
        (fun q ↦ (hX.stageOutEquiv 𝔫 hm).symm
          (hX.stageMap hL 𝔫 m hm (q.1.overwrite _ q.2.1) (stageInEquiv 𝔫 hm q.2.2)))
        fun _ ↦ default from rfl]
  refine Measurable.piecewise_of_restrict (hX.measurableSet_stageStepDomain_uncurry hL 𝔫 hm) ?_
    measurable_const
  exact (hX.stageOutEquiv 𝔫 hm).symm.measurable.comp (hN.measurable_stageMap_comp hc hX hL hm
    ((Data.measurable_overwrite_uncurry _).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp measurable_subtype_coe))
    ((stageInEquiv 𝔫 hm).measurable.comp
      ((measurable_snd.comp measurable_snd).comp measurable_subtype_coe))
    fun q ↦ q.2)

/-- **The map of a stage is Borel in the kept and the taken variables jointly**
(`measurable_stageStepMap_uncurry`). -/
theorem IsStageNumbers.measurable_stageStepMap (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (uncurry (hX.stageStepMap hL 𝔫 hm V₀)) :=
  (hN.measurable_stageStepMap_uncurry hc hX hL hm).of_uncurry_left

/-- **The density of a stage is Borel in the data, the kept and the taken variables jointly**
(`measurable_stageDensity_comp`). -/
theorem IsStageNumbers.measurable_stageStepDensity_uncurry
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) :
    Measurable (uncurry fun V₀ ↦ uncurry (hX.stageStepDensity hL 𝔫 hm V₀)) := by
  classical
  rw [show (uncurry fun V₀ ↦ uncurry (hX.stageStepDensity hL 𝔫 hm V₀)) =
      {q : Data G C.toScales ×
        ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm |
          q.2 ∈ hX.stageStepDomain hL 𝔫 hm q.1}.piecewise
        (fun q ↦ ENNReal.ofReal
          (hX.stageDensity hL 𝔫 m hm (q.1.overwrite _ q.2.1) (stageInEquiv 𝔫 hm q.2.2)))
        0 from rfl]
  refine Measurable.piecewise_of_restrict (hX.measurableSet_stageStepDomain_uncurry hL 𝔫 hm) ?_
    measurable_const
  exact ENNReal.measurable_ofReal.comp (hN.measurable_stageDensity_comp hc hX hL hm
    ((Data.measurable_overwrite_uncurry _).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp measurable_subtype_coe))
    ((stageInEquiv 𝔫 hm).measurable.comp
      ((measurable_snd.comp measurable_snd).comp measurable_subtype_coe))
    fun q ↦ q.2)

/-- **The density of a stage is Borel in the kept and the taken variables jointly**
(`measurable_stageStepDensity_uncurry`). -/
theorem IsStageNumbers.measurable_stageStepDensity (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (uncurry (hX.stageStepDensity hL 𝔫 hm V₀)) :=
  (hN.measurable_stageStepDensity_uncurry hc hX hL hm).of_uncurry_left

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

/-- **A stage on the variables of the chain is Borel in the data and the variables jointly.** -/
theorem IsStageNumbers.measurable_stageStep_uncurry (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) :
    Measurable (uncurry fun V₀ ↦ hX.stageStep hL 𝔫 V₀ m) := by
  simp only [hX.stageStep_of_lt hL 𝔫 _ hm]
  exact measurable_piFinsetUnionSkew_uncurry (hN.measurable_stageStepMap_uncurry hc hX hL hm)

/-- **A stage on the variables of the chain is Borel.** -/
theorem IsStageNumbers.measurable_stageStep (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (hX.stageStep hL 𝔫 V₀ m) :=
  (hN.measurable_stageStep_uncurry hc hX hL hm).of_uncurry_left

/-- **The density of a stage on the variables of the chain is Borel in the data and the variables
jointly.** -/
theorem IsStageNumbers.measurable_stageStepWeight_uncurry
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) :
    Measurable (uncurry fun V₀ ↦ hX.stageStepWeight hL 𝔫 V₀ m) := by
  have h := (hN.measurable_stageStepDensity_uncurry hc hX hL hm).comp
    (measurable_fst.prodMk ((MeasurableEquiv.piFinsetUnionSplit
      (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
      (ℓ.disjoint_stageKeptIndex_stageInIndex hm)).measurable.comp measurable_snd))
  convert h using 1
  ext q
  simp only [uncurry, hX.stageStepWeight_of_lt hL 𝔫 _ hm, Function.comp_apply,
    MeasurableEquiv.coe_piFinsetUnionSplit]

/-- **The density of a stage on the variables of the chain is Borel.** -/
theorem IsStageNumbers.measurable_stageStepWeight (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales) :
    Measurable (hX.stageStepWeight hL 𝔫 V₀ m) :=
  (hN.measurable_stageStepWeight_uncurry hc hX hL hm).of_uncurry_left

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
on the domain of the chain (`stageChainDomain`), with the density
`∏_{h ≤ j < n} g_j^{𝖽 #D*_j} 𝒥_j` (`stageChainWeight`), to the product of the Haar measures of
the fields of the level `h` on the image.  The stage `j` reads the fixed fields from `V₀`
overwritten by the variables of the chain which it keeps.  With `V₀` the data of the label, the
stage `j` reads the values of `def:successive-sequences`(ii); that identification, and that of the
levels `n`, `h` with the variables of the integral and the old fields, is a step of
`ParameterConstants.TubeSetting.exists_isConstruction_rOperationData_historyDensity`.

The stages are changes of variables (`isChangeOfVariables_stageStep`), injective on their domains
(`injOn_stageStep`), and the chain lemma composes them
(`isChangeOfVariables_chain_of_standardBorel`). -/
theorem IsStageNumbers.isChangeOfVariables_stageChain (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (V₀ : Data G C.toScales) :
    IsChangeOfVariables (hX.stageChain hL 𝔫 V₀ 0)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + (n - P.oldOrder n))).restrict (hX.stageChainDomain hL 𝔫 V₀))
      (hX.stageChainWeight hL 𝔫 V₀)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + 0)).restrict
        (hX.stageChain hL 𝔫 V₀ 0 '' hX.stageChainDomain hL 𝔫 V₀)) := by
  unfold stageChainWeight stageChainDomain
  rw [range_eq_Ico]
  exact isChangeOfVariables_chain_of_standardBorel
    (π := fun m ↦ ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
    (hX.stageChain_self hL 𝔫 V₀) (fun _ hm ↦ hX.stageChain_of_lt hL 𝔫 V₀ hm)
    (fun _ hm ↦ hN.measurable_stageStep hc hX hL (by omega) V₀)
    (fun _ hm ↦ hN.measurable_stageStepWeight hc hX hL (by omega) V₀)
    (fun _ hm ↦ hX.measurableSet_stageStepSet hL 𝔫 (by omega) V₀)
    (fun _ hm ↦ hN.isChangeOfVariables_stageStep hc hX hL (by omega) V₀)
    (fun _ hm ↦ hN.injOn_stageStep hc hX hL (by omega) V₀) (Nat.zero_le _)

/-! ### The composite of the stages along the data -/

/-- **The composite of the stages is Borel in the data and the variables jointly.** -/
theorem IsStageNumbers.measurable_stageChain_uncurry (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : m ≤ n - P.oldOrder n) :
    Measurable (uncurry fun V₀ ↦ hX.stageChain hL 𝔫 V₀ m) :=
  measurable_chain_uncurry
    (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
    (hX.stageChain_self hL 𝔫) (fun V₀ _ hk ↦ hX.stageChain_of_lt hL 𝔫 V₀ hk)
    (fun _ hk ↦ hN.measurable_stageStep_uncurry hc hX hL (by omega)) hm

/-- **The domains of the composite of the stages are Borel in the data and the variables
jointly.** -/
theorem IsStageNumbers.measurableSet_stageChainDomain_uncurry
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) :
    MeasurableSet {q : Data G C.toScales ×
        ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (n - P.oldOrder n)) |
      q.2 ∈ hX.stageChainDomain hL 𝔫 q.1} :=
  measurableSet_chainDomain_uncurry
    (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
    (hX.stageChain_self hL 𝔫) (fun V₀ _ hk ↦ hX.stageChain_of_lt hL 𝔫 V₀ hk)
    (fun _ hk ↦ hN.measurable_stageStep_uncurry hc hX hL (by omega))
    (fun _ hk ↦ hX.measurableSet_stageStepSet_uncurry hL 𝔫 (by omega)) 0

/-- **The images of the domains of the composite of the stages are Borel in the data and the old
fields jointly** (Lusin–Souslin): the composite is injective on its domain at every data. -/
theorem IsStageNumbers.measurableSet_stageChainImage_uncurry
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) :
    MeasurableSet {q : Data G C.toScales ×
        ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + 0) |
      q.2 ∈ hX.stageChain hL 𝔫 q.1 0 '' hX.stageChainDomain hL 𝔫 q.1} :=
  -- Instance search for `CountablySeparated` of this product times out; give it directly.
  have : MeasurableSpace.CountablySeparated (Data G C.toScales ×
      ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + 0)) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  measurableSet_image_chainDomain_uncurry
    (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
    (hX.stageChain_self hL 𝔫) (fun V₀ _ hk ↦ hX.stageChain_of_lt hL 𝔫 V₀ hk)
    (fun _ hk ↦ hN.measurable_stageStep_uncurry hc hX hL (by omega))
    (fun _ hk ↦ hX.measurableSet_stageStepSet_uncurry hL 𝔫 (by omega))
    (fun V₀ _ hk ↦ hN.injOn_stageStep hc hX hL (by omega) V₀) (Nat.zero_le _)

/-- **The density of the composite of the stages is Borel in the data and the variables
jointly.** -/
theorem IsStageNumbers.measurable_stageChainWeight_uncurry
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) :
    Measurable (uncurry fun V₀ ↦ hX.stageChainWeight hL 𝔫 V₀) := by
  have h := Finset.measurable_prod (range (n - P.oldOrder n)) fun k hk ↦
    (hN.measurable_stageStepWeight_uncurry hc hX hL (m := k) (by simp at hk; omega)).comp
      (measurable_fst.prodMk (hN.measurable_stageChain_uncurry hc hX hL (m := k + 1)
        (by simp at hk; omega)))
  convert h using 1
  ext q
  simp only [uncurry, stageChainWeight, Function.comp_apply]

/-- **The density of the composite of the stages on its domain is Borel in the data jointly.** -/
theorem IsStageNumbers.measurable_stageChainDensity_uncurry
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) :
    Measurable (uncurry fun V₀ ↦
      (hX.stageChainDomain hL 𝔫 V₀).indicator (hX.stageChainWeight hL 𝔫 V₀)) := by
  convert (hN.measurable_stageChainWeight_uncurry hc hX hL).indicator
    (hN.measurableSet_stageChainDomain_uncurry hc hX hL) using 1
  ext q
  simp only [uncurry, Set.indicator, Set.mem_ofPred_eq]

/-- **The composite of the stages at data depending on a parameter** (Core, `thm:r-operation`(v),
`lem:stage-coordinates`(iii), with the fields which the stages do not integrate as the parameter):
for a measurable family of data `V₀ p`, the map `(p, y) ↦ (p, Φ_{V₀ p}(y))` carries `κ` times the
measure of the variables of the integral, with the density of the composite on its domain, to `κ`
times the product Haar measure of the old fields, restricted to the pairs `(p, v)` with `v` in the
image of the domain at `V₀ p` (`isChangeOfVariables_stageChain` at each `p`, integrated with
`isChangeOfVariables_prodMk`; the measurability in `p` is that of `measurable_stageChain_uncurry`,
`measurableSet_stageChainDomain_uncurry`, `measurableSet_stageChainImage_uncurry`). -/
theorem IsStageNumbers.isChangeOfVariables_stageChain_prodMk
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {α : Type*} [MeasurableSpace α]
    {κ : Measure α} [SFinite κ] {V₀ : α → Data G C.toScales} (hV : Measurable V₀) :
    IsChangeOfVariables (fun q ↦ (q.1, hX.stageChain hL 𝔫 (V₀ q.1) 0 q.2))
      (κ.prod (ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + (n - P.oldOrder n))))
      (uncurry fun p ↦
        (hX.stageChainDomain hL 𝔫 (V₀ p)).indicator (hX.stageChainWeight hL 𝔫 (V₀ p)))
      ((κ.prod (ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + 0))).restrict
        {q | q.2 ∈ hX.stageChain hL 𝔫 (V₀ q.1) 0 '' hX.stageChainDomain hL 𝔫 (V₀ q.1)}) := by
  refine isChangeOfVariables_prodMk (κ := κ)
    (d := fun p ↦ (hX.stageChainDomain hL 𝔫 (V₀ p)).indicator (hX.stageChainWeight hL 𝔫 (V₀ p)))
    (μ := ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n)))
    (ν := ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + 0))
    ((hN.measurable_stageChain_uncurry hc hX hL (m := 0)
      (Nat.zero_le _)).uncurry_comp_left hV) ?_
    (MeasurableSet.setOf_mem_prod_comp
      (s := fun V ↦ hX.stageChain hL 𝔫 V 0 '' hX.stageChainDomain hL 𝔫 V)
      (hN.measurableSet_stageChainImage_uncurry hc hX hL) hV)
    (ae_of_all _ fun p ↦ ?_)
  · exact (hN.measurable_stageChainDensity_uncurry hc hX hL).uncurry_comp_left hV
  · rw [← isChangeOfVariables_restrict_iff_indicator
      (hN.measurableSet_stageChainDomain_uncurry hc hX hL |>.of_setOf_mem_prod (V₀ p))]
    exact hN.isChangeOfVariables_stageChain hc hX hL (V₀ p)

end MinimiserConstants

end WilsonLoop

end CoreLean
