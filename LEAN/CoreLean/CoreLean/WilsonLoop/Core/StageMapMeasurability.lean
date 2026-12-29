module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianMeasurability
public import CoreLean.WilsonLoop.Core.StageChangeOfVariables

/-!
# The coordinates of a stage are Borel in the fixed fields

The change of variables of a stage of the operation `𝐑` (Core, `lem:stage-coordinates`(iii),
`IsStageNumbers.isChangeOfVariables`) is stated at fixed data `V`: the map `(W, B) ↦ Ψ(W, g_j B)`
(`stageMap`), its domain `𝒲 × {g_j ‖B‖_∞ ≤ a_8}` and its density depend on the fields of `V` other
than the variables of the stage.  When the stages are composed, the variables of one stage are
the fixed fields of the next ones, so these objects have to be Borel in the fixed fields and the
coordinates jointly.  This file proves it.

## Main statements

* `measurable_fluctCoord_comp`: `Ψ` is Borel along Borel families of points of its domain.
* `Label.measurableSet_stageCoordinateBall`: the ball of the coordinates of a stage is Borel.
* `Label.IsSmallOld.measurable_stageReference_uncurry`: `(V, W) ↦ V^ref_W` is Borel.
* `Label.IsSmallOld.measurableSet_stageFactorSet_uncurry`,
  `Label.IsSmallOld.measurableSet_stageCoordinateDomain_uncurry`: the pairs `(V, W)` with
  `W ∈ 𝒲(V)`, and the triples `(V, W, B)` with `(W, B)` in the domain of the coordinates, are Borel
  sets.
* `MinimiserConstants.IsStageNumbers.isReferenceFamily`: the reference fields of a stage are a
  reference family on `𝒲` (`lem:stage-coordinates`(i)).
* `MinimiserConstants.IsStageNumbers.measurable_stageMap_comp`,
  `MinimiserConstants.IsStageNumbers.measurable_stageDensity_comp`: the map of the coordinates and
  its density are Borel along a Borel family of fixed fields and points of the domain.

## Implementation notes

The map `Ψ` and its Jacobian are continuous on the domain of the coordinates
(`continuousOn_fluctCoord_prod`, `continuousOn_fluctJacobian`) and read classical choices off it;
so their measurability is stated along families of points of the domain, as
`measurable_glue_fluctCoord_comp` and `measurable_fluctJacobian_comp` are.  A family indexed by the
points of a Borel set gives the measurability of the restriction to that set.  The Core leaves this
measurability implicit.

## References

* Core, `lem:stage-coordinates`, `thm:fluctuation-coordinates`(iii), `def:preparatory-tests`.
-/

@[expose] public section

open MeasureTheory Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open GaugeGroup

section FluctCoord

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m} {a₈ : ℝ} {α : Type*} [MeasurableSpace α] {V : α → GField G (L * m)}
  {B : α → S.starBonds → LieSpace hG}

/-- **`Ψ(V, B̃)` is Borel along a Borel family of points of the domain of the coordinates** (Core,
`thm:fluctuation-coordinates`(iii)): `Ψ` is continuous on the domain
(`continuousOn_fluctCoord_prod`). -/
-- A sibling of `measurable_glue_fluctCoord_comp` and `measurable_fluctJacobian_comp`, next to which
-- it belongs (`Core/FluctuationJacobianMeasurability.lean`); it is here because that file has many
-- modules downstream.
theorem measurable_fluctCoord_comp (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) (hV : Measurable V)
    (hB : Measurable B) (hVB : ∀ x, (V x, B x) ∈ fluctChartDomain hG r S a₈) :
    Measurable fun x ↦ fluctCoord hG r L S (V x) (B x) := by
  -- the composition is unfolded by `dsimp` before it meets the goal, as in
  -- `measurable_fluctJacobian_comp`
  have h := (continuousOn_fluctCoord_prod (hG := hG) (S := S) hr hL hm
    ha₈').domRestrict.measurable.comp ((hV.prodMk hB).subtype_mk (h := hVB))
  dsimp only [Function.comp_def, Set.domRestrict_apply] at h
  exact h

end FluctCoord

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-- The data `stageNewData` depend continuously on the data and `W` jointly. -/
theorem continuous_stageNewData_uncurry {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {j : ℕ} {hj : j < n} :
    Continuous fun p : Data G C.toScales × ((ℓ.stageCoordinateSets P X j hj).coarse → G.carrier) ↦
      ℓ.stageNewData P X j hj p.1 p.2 := by
  have h : Continuous fun p : Data G C.toScales ×
      ((ℓ.stageCoordinateSets P X j hj).coarse → G.carrier) ↦
        GField.glue (ℓ.stageCoordinateSets P X j hj).coarse p.2 (p.1 (j + 1)) :=
    (GField.continuous_glue (ℓ.stageCoordinateSets P X j hj).coarse).comp
      (continuous_snd.prodMk ((continuous_apply (j + 1)).comp continuous_fst))
  exact continuous_fst.update _ h

/-- **The ball of the coordinates of a stage is closed**, hence Borel. -/
theorem measurableSet_stageCoordinateBall [CompactSpace G.carrier] (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (m : ℕ)
    (hm : P.oldOrder n + m < n) : MeasurableSet (ℓ.stageCoordinateBall P X 𝔫 m hm) :=
  (isClosed_le ((lieForm 𝔫.cubeTest.hG _).continuous_of_finiteDimensional.comp
    (continuous_const_smul _)).norm continuous_const).measurableSet

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {m : ℕ} {hm : P.oldOrder n + m < n}

/-- **`V^{(j)}_X` is a Borel function of the data `W = V^{(m+1)}`.** -/
theorem measurable_stageEvaluationField : Measurable (hX.stageEvaluationField hL 𝔫 m hm) :=
  hX.measurable_fieldAverage_extend_stageMinimiser hL 𝔫 (m + 1) _ _

/-- **The reference field `V^ref_W` of a stage is Borel in the data `V` and `W` jointly** (Core,
`lem:stage-coordinates`(i)). -/
theorem measurable_stageReference_uncurry :
    Measurable fun p : Data G C.toScales ×
        ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ↦
      hX.stageReference hL 𝔫 m hm p.1 p.2 := by
  have hE : Measurable fun p : Data G C.toScales ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ↦
        (hX.stageEvaluationField hL 𝔫 m hm (ℓ.stageNewData P.toOperationParams X
          (P.oldOrder n + m) hm p.1 p.2)).cast (ℓ.cellNum_eq_of_lt hm) :=
    (GField.continuous_cast _).measurable.comp
      ((hX.measurable_stageEvaluationField hL 𝔫).comp continuous_stageNewData_uncurry.measurable)
  exact (GField.measurable_glue _).comp (((GField.continuous_restrict _).measurable.comp hE).prodMk
    ((GField.continuous_cast _).measurable.comp
      (measurable_fst.eval (a := P.oldOrder n + m))))

/-- **The pairs `(V, W)` with `W ∈ 𝒲(V)` are a Borel set** (Core, `lem:stage-coordinates`(i)). -/
theorem measurableSet_stageFactorSet_uncurry :
    MeasurableSet {p : Data G C.toScales ×
        ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) |
      p.2 ∈ hX.stageFactorSet hL 𝔫 m hm p.1} := by
  have hnew := continuous_stageNewData_uncurry (ℓ := ℓ) (P := P.toOperationParams) (X := X)
    (j := P.oldOrder n + m) (hj := hm) (G := G)
  exact (((hX.measurable_cascadeFunction hL 𝔫 (m + 1)).comp hnew.measurable)
      (measurableSet_singleton 0).compl).inter
    (measurableSet_isRegularData 𝔫.cubeTest.hr _ _
      (fun i ↦ (hX.measurable_stageLocalData hL 𝔫 (m + 1) i).comp hnew.measurable) _)

/-- **The triples `(V, W, B)` with `(W, B)` in the domain of the coordinates are a Borel set**
(Core, `lem:stage-coordinates`(iii)). -/
theorem measurableSet_stageCoordinateDomain_uncurry :
    MeasurableSet {q : Data G C.toScales ×
        (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
          G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
            hm).starBonds → LieSpace 𝔫.cubeTest.hG)) |
      q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1} := by
  have h₁ := (hX.measurableSet_stageFactorSet_uncurry hL 𝔫 (m := m) (hm := hm)).preimage
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable fun q : Data G C.toScales ×
        (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
          G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
            hm).starBonds → LieSpace 𝔫.cubeTest.hG)) ↦ (q.1, q.2.1))
  exact h₁.inter ((ℓ.measurableSet_stageCoordinateBall P X 𝔫 m hm).preimage
    (measurable_snd.comp measurable_snd))

end IsSmallOld

end Label

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

/-- **The reference fields of a stage are a reference family on `𝒲`** (Core,
`lem:stage-coordinates`(i)), for numbers which satisfy the hypotheses of the lemma at all the
stages. -/
theorem IsStageNumbers.isReferenceFamily (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    IsReferenceFamily 𝔫.cubeTest.hr
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))
      (hX.stageFactorSet hL 𝔫 m hm V) (hX.stageReference hL 𝔫 m hm V) :=
  IsStageReferenceConstant.isReferenceFamily hc.isStageReferenceConstant hN.minimiserSetting
    hN.usesMeanTransports hN.two_mul_aStar_le hX hL hm V

variable {α : Type*} [MeasurableSpace α] {V : α → Data G C.toScales}

/-- **A point of the domain of the coordinates of a stage gives a point of the domain of `Ψ`**:
`(V^ref_W, g_j B)` (Core, `lem:stage-coordinates`(i), `thm:fluctuation-coordinates`). -/
theorem IsStageNumbers.mem_fluctChartDomain (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) {V : Data G C.toScales}
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
        hm).starBonds → LieSpace 𝔫.cubeTest.hG)}
    (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V) :
    (hX.stageReference hL 𝔫 m hm V p.1, 𝔫.g (P.oldOrder n + m) • p.2) ∈
      fluctChartDomain 𝔫.cubeTest.hG 𝔫.cubeTest.r _ (fluctCoordRadius 𝔫.cubeTest.r C.L) :=
  ((hN.isReferenceFamily hc hX hL hm V).isCoordinateSetting p.1 hp.1).mk_mem_fluctChartDomain hp.2

/-- **The map of the coordinates of a stage is Borel along a Borel family of fixed fields and
points of the domain** (Core, `lem:stage-coordinates`(iii), `thm:fluctuation-coordinates`(iii)):
`Ψ` is continuous on its domain (`continuousOn_fluctCoord_prod`), into which
`(V, W, B) ↦ (V^ref_W, g_j B)` maps the family. -/
theorem IsStageNumbers.measurable_stageMap_comp (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {p : α → ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
        hm).starBonds → LieSpace 𝔫.cubeTest.hG)}
    (hV : Measurable V) (hp : Measurable p)
    (hVp : ∀ x, p x ∈ hX.stageCoordinateDomain hL 𝔫 m hm (V x)) :
    Measurable fun x ↦ hX.stageMap hL 𝔫 m hm (V x) (p x) := by
  have h := measurable_fluctCoord_comp 𝔫.cubeTest.hr C.odd_L
    (by have := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le); omega)
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)
    ((hX.measurable_stageReference_uncurry hL 𝔫).comp (hV.prodMk (measurable_fst.comp hp)))
    ((measurable_const_smul (𝔫.g (P.oldOrder n + m))).comp (measurable_snd.comp hp))
    fun x ↦ hN.mem_fluctChartDomain hc hX hL hm (hVp x)
  unfold Label.IsSmallOld.stageMap
  exact h

/-- **The density of the coordinates of a stage is Borel along a Borel family of fixed fields and
points of the domain** (Core, `eq:stage-jacobian`; `measurable_fluctJacobian_comp`). -/
theorem IsStageNumbers.measurable_stageDensity_comp (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {p : α → ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
        hm).starBonds → LieSpace 𝔫.cubeTest.hG)}
    (hV : Measurable V) (hp : Measurable p)
    (hVp : ∀ x, p x ∈ hX.stageCoordinateDomain hL 𝔫 m hm (V x)) :
    Measurable fun x ↦ hX.stageDensity hL 𝔫 m hm (V x) (p x) := by
  have h := measurable_fluctJacobian_comp 𝔫.cubeTest.hr C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)
    ((hX.measurable_stageReference_uncurry hL 𝔫).comp (hV.prodMk (measurable_fst.comp hp)))
    ((measurable_const_smul (𝔫.g (P.oldOrder n + m))).comp (measurable_snd.comp hp))
    fun x ↦ hN.mem_fluctChartDomain hc hX hL hm (hVp x)
  unfold Label.IsSmallOld.stageDensity
  exact measurable_const.mul h

end MinimiserConstants

end WilsonLoop

end CoreLean
