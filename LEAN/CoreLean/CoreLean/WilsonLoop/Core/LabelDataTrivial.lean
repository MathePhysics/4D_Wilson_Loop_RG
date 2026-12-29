module

public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.LabelDataLastStage
public import CoreLean.WilsonLoop.Core.StageInvariance

/-!
# The data of the label at the trivial pair

The data `𝖵^{(m)}_X[𝐔]` of the label in a component (Core `def:label-data`) at the trivial pair, for
trivial fields of the term: the field `F = 1` of the label, the field `B' = 0` of the box, and the
coordinates `B_j = 0` of the stages.  All of them are trivial.

## Main statements

* `isCoordinateSetting_one`: the trivial field is a setting of the coordinates.
* `Label.IsSmallOld.realLabelData_one`: the recursion with values in `G` keeps the data `1`.
* `Label.IsSmallOld.pairLabelData_one`: the recursion at a pair keeps the data `1`, about a centre
  with trivial data and trivial fields.
* `Label.IsSmallOld.lastStageData_one`: the data of the last stage are `1`.

## References

* Core `def:label-data`, `eq:label-data`, `def:coordinate-setting`, `thm:minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The coordinates at the trivial field -/

/-- **The trivial field is a setting of the coordinates** (Core `def:coordinate-setting`), for the
trivial fixed field. -/
theorem isCoordinateSetting_one {L m : ℕ} [NeZero (L * m)] {r : ℝ} (hL : 0 < L)
    (S : CoordinateSets L m) : IsCoordinateSetting G r S 1 1 where
  fixed_mem _ _ := G.carrier.one_mem
  eq_fixed _ _ := rfl
  near c _ := ⟨1, 0, {
    mem := fun _ _ ↦ G.carrier.one_mem
    apply_minus := rfl
    blockNorm_le := (blockNorm_zero c).trans_le (by
      unfold unitNearRadius; positivity)
    gauge_eq := fun _ _ _ _ ↦ by simp [Config.gauge] }⟩

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

section Stage

variable {r : ℝ} (hr : G.IsLogRadius r) {j : ℕ} (hj : j < n) (hG : G.LieInput)

include hr hG

/-- **The coordinates `0` of a stage give the trivial field** over the trivial reference field (Core
`eq:label-data`, `thm:fluctuation-coordinates`), and the data `1` stay `1`. -/
theorem stageFieldData_fluctCoord_one : ℓ.stageFieldData P X j hj (1 : Data G C.toScales)
    (fluctCoord hG r C.L (ℓ.stageCoordinateSets P X j hj)
      ((1 : GField G (C.cellNum j)).cast (ℓ.cellNum_eq_of_lt hj)) 0) = 1 := by
  have h3 := C.three_le_cellNum_succ (hj.trans_le ℓ.ord_le)
  have hS : IsCoordinateSetting G r (ℓ.stageCoordinateSets P X j hj)
      (1 : GField G (C.L * C.cellNum (j + 1))).toConfig (1 : GField G _).toConfig :=
    isCoordinateSetting_one C.L_pos _
  rw [GField.cast_one, hS.fluctCoord_zero hr C.odd_L (by omega)]
  exact (congrArg (ℓ.stageFieldData P X j hj 1) (by rw [Pi.one_apply, GField.cast_one])).trans
    (stageFieldData_restrict (V := (1 : Data G C.toScales)))

/-- **The data `1` of a stage at a pair stay `1`** (Core `eq:label-data`), for the reference field
`1` and the coordinates `0`. -/
theorem IsSmallOld.complexStageData_one [CompactSpace G.carrier] (hX : ℓ.IsSmallOld P X) :
    ℓ.complexStageData P X r j hj (1 : Config N (C.cellNum j)) 0 1 = 1 := by
  have hS : IsCoordinateSetting G r (ℓ.stageCoordinateSets P X j hj)
      1 ((1 : GField G (C.cellNum j)).cast (ℓ.cellNum_eq_of_lt hj)).toConfig := by
    rw [GField.cast_one]
    exact isCoordinateSetting_one C.L_pos _
  have h := hX.toComplex_stageFieldData (hG := hG) (V := 1) hr hS (B := 0) (by
    rw [map_zero, map_zero, norm_zero]
    exact (unitFixedRadius_pos hr.pos C.L_pos).le)
  rw [stageFieldData_fluctCoord_one hr hj hG, map_zero] at h
  exact h.symm

end Stage

namespace IsSmallOld

variable [CompactSpace G.carrier] (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

omit [CompactSpace G.carrier] in
/-- **The data of the last stage are trivial** (Core `def:label-data`(i)) at the averages `1`, the
reference data `1` of the box, `B' = 0` and `F = 1`. -/
theorem lastStageData_one : hX.lastStageData hL 𝔫 1 1 0 1 = 1 := by
  have h : (fun i μ y ↦ expU (Complex.I • (0 : ∀ i, Fin 4 × Site (C.cellNum i) →
      Matrix (Fin N) (Fin N) ℂ) i (μ, y)) * (1 : ComplexData N C.toScales) i μ y) = 1 := by
    funext i μ y
    exact Units.ext (by simp)
  rw [lastStageData, h, Scales.complexStraightData_one, ComplexData.piecewise_self,
    ComplexData.piecewise_self, ComplexData.piecewise_self]

variable [NeZero N]

/-- **The recursion of the data of the label with values in `G` keeps the data `1`** (Core
`def:label-data`), for the coordinates `0`: the minimiser of the data `1` is `1`
(`axialMinimiser_one`), where the minimal fields form one orbit and the transport rule takes `1` to
`1`. -/
theorem realLabelData_one {P : ROperationParams} (hX : ℓ.IsSmallOld P.toOperationParams X)
    {B₃ : ℝ} (H : hX.StagesMinimal hL 𝔫 B₃) (h𝔱 : 𝔫.𝔱.TransportsOne) (m : ℕ) :
    hX.realLabelData hL 𝔫 1 (fun _ _ ↦ 0) m = 1 := by
  by_cases hm : P.oldOrder n + m < n
  · have H' := H (m + 1)
    rw [hX.realLabelData_of_lt hL 𝔫 hm, realLabelData_one hX H h𝔱 (m + 1), realStageStep,
      localReferenceField, localMinimiser, H'.measurableAxialMinimiser_eq,
      axialMinimiser_one H'.two_mul_L_le H'.containsLayerBlocks H'.containsΩOneBonds
        H'.minimalOrbit H'.a₀v_nonneg H'.a₁v_nonneg h𝔱, Data.background_one,
      SupportField.extend_one_one, fieldAverage_one]
    exact stageFieldData_fluctCoord_one 𝔫.cubeTest.hr hm 𝔫.cubeTest.hG
  · exact hX.realLabelData_of_not_lt hL 𝔫 hm
termination_by n - m
decreasing_by omega

variable {hX hL 𝔫} in
/-- **The recursion of the data of the label at a pair keeps the data `1`** (Core `def:label-data`),
for the coordinates `0` and about a centre whose data and fields are `1` at every stage. -/
theorem pairLabelData_one {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
    (hd : ∀ m, hX.realLabelData hL 𝔫 Z.data Z.coord m = 1) (hf : ∀ m, Z.field m = 1) (m : ℕ) :
    hX.pairLabelData hL 𝔫 Z 1 (fun _ _ ↦ 0) m = 1 := by
  by_cases hm : P.oldOrder n + m < n
  · have hc : hX.pairLabelConfig hL 𝔫 Z 1 (fun _ _ ↦ 0) (m + 1) = 1 := by
      rw [pairLabelConfig, pairLabelData_one hd hf (m + 1), pairMinimiser, complexLocalMinimiser]
      simp only [stageCentre, hd, hf]
      exact DomainSeq.complexAxialMinimiser_self _ _ _ 1 1 _ _
    rw [hX.pairLabelData_of_lt hL 𝔫 Z hm, hc, Scales.complexAverage_one,
      pairLabelData_one hd hf (m + 1)]
    exact hX.complexStageData_one 𝔫.cubeTest.hr hm 𝔫.cubeTest.hG
  · exact hX.pairLabelData_of_not_lt hL 𝔫 Z hm
termination_by n - m
decreasing_by omega

end IsSmallOld

end Label

end CoreLean.WilsonLoop
