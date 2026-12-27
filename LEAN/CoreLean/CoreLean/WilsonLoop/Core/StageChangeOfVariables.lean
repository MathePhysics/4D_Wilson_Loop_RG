module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianScaled
public import CoreLean.WilsonLoop.Core.FluctuationLogCoordinate
public import CoreLean.WilsonLoop.Core.StageCoordinates

/-!
# The change of variables of a stage of the operation `𝐑`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) writes the field
`V^{(m)}_j` of the stage `m`, `j = h + m`, on the bonds `𝖻(D_j)` as `Ψ(W, g_j B_j)`, the field of
`thm:fluctuation-coordinates` at its averages `W = M(V^{(m)}_j)` on `𝖼(D_j)` and the coordinates
`B_j` of the stage on `D*_j`, where the function `φ_m χ'_j` does not vanish (part (ii),
`eq:preparatory-field`), and transforms the Haar measure of `V^{(m)}_j` (part (iii),
`eq:stage-jacobian`).  Part (i), the hypotheses of `thm:fluctuation-coordinates`, is in
`Core/StageCoordinates.lean`.

This file proves the parts (ii) and (iii).  In part (ii) the equation `eq:preparatory-field` is the
definition of `B_j` on the bonds of `D*_j`, and on the central bonds it is `lem:central-bond`
(`MinimiserConstants.exists_isStageFieldConstant`, by `exists_fluctCoord_logChartAt_eq`).
Part (iii) follows from it.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageFieldData`: the data `V` with the field `v` on `𝖻(D_j)`, the
  variable of the integral.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageScaledCoordinate`: the coordinates `g_j B_j` on
  `D*_j`, with values in `𝔤`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageImage`: the fields on `𝖻(D_j)` in the image of the
  coordinates of the stage.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageMap`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateDomain`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageDensity`: the map `(W, B) ↦ Ψ(W, g_j B)`, its domain
  `𝒲 × {g_j ‖B‖_∞ ≤ a_8}` (`Label.stageCoordinateBall`) and its density `g_j^{𝖽 #D*_j} 𝒥(W, g_j B)`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant`: `c` is a number for which
  `eq:preparatory-field` holds if `2 a_⋆ ≤ c` and `δ'_j ≤ c`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageConstant`: `c` is a number for (i) and (ii).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageSetting`: the hypotheses of (i) and of
  `eq:preparatory-field` on the numbers of the operation, at all its stages.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageSettingAt`: the same hypotheses at one stage.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageSettingBase`: those which do not name a stage.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers`: those of the whole lemma.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_lieForm_stageScaledCoordinate_le_δ'`,
  `.norm_lieForm_stageScaledCoordinate_le`: `g_j ‖B_j‖_∞ ≤ (5π/4) δ'_j`,
  `g_j ‖B_j‖_∞ ≤ a_8/4` (`lem:stage-coordinates`(ii)).
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isStageFieldConstant`: `eq:preparatory-field`
  (`lem:stage-coordinates`(ii)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageConstant.integral_smul_eq`:
  `lem:stage-coordinates`(iii), `eq:stage-jacobian`, at one stage;
  `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.integral_smul_eq`: at every stage of the
  operation.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.mem_stageImage`: where `φ_m χ'_j`
  does not vanish the field of the stage lies in `stageImage` (`lem:stage-coordinates`(ii)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageReferenceConstant.isChangeOfVariables`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.isChangeOfVariables`:
  `lem:stage-coordinates`(iii) as a change of variables of measures
  (`MeasureTheory.Measure.IsChangeOfVariables`), the form which composes over the stages.

## Implementation notes

* **The lattice.**  The variable `v` is a field on `𝖻(D_j)` read on the unit lattice of `T^{(j+1)}`,
  as in `Core/StageCoordinates.lean`, where the coordinates of the fluctuation live.
* **The number `c_sc`** of the lemma is `min {a_8/(5π), c}`.  The first number, which gives the
  bound of the coordinates, bounds `δ'_j` only, so that it is a hypothesis on the stage.  The number
  `c` (`IsStageConstant`), the least of those of (i) and (ii) (`exists_isStageConstant`), of which
  the second depends on `c_9` of `lem:central-bond`, bounds `2 a_⋆` as well.

## References

* Core, `lem:stage-coordinates`, `eq:preparatory-field`, `eq:stage-jacobian`,
  `def:preparatory-tests`, `thm:fluctuation-coordinates`, `lem:central-bond`, `lem:logarithm`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The data with a field on `𝖻(D_j)` -/

section FieldData

variable (ℓ) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The data `V` with the field `v` on the bonds of `𝖻(D_j)`** (Core, `lem:stage-coordinates`):
`v`, read on the unit lattice of `T^{(j+1)}`, is the variable of the integral of a stage, and the
other data are fixed. -/
def stageFieldData (j : ℕ) (hj : j < n) (V : Data G C.toScales)
    (v : (ℓ.stageCoordinateSets P X j hj).fine → G.carrier) : Data G C.toScales :=
  Function.update V j ((GField.glue (ℓ.stageCoordinateSets P X j hj).fine v
    ((V j).cast (ℓ.cellNum_eq_of_lt hj))).cast (ℓ.cellNum_eq_of_lt hj).symm)

variable {ℓ P X} {j : ℕ} {hj : j < n} {V : Data G C.toScales}
  {v : (ℓ.stageCoordinateSets P X j hj).fine → G.carrier}

/-- The field of the scale `j` of `stageFieldData`, on the unit lattice of `T^{(j+1)}`. -/
@[simp]
theorem cast_stageFieldData_self :
    (ℓ.stageFieldData P X j hj V v j).cast (ℓ.cellNum_eq_of_lt hj) =
      GField.glue (ℓ.stageCoordinateSets P X j hj).fine v
        ((V j).cast (ℓ.cellNum_eq_of_lt hj)) := by
  rw [stageFieldData, Function.update_self, GField.cast_cast, GField.cast_rfl]

theorem stageFieldData_of_ne {i : ℕ} (hi : i ≠ j) : ℓ.stageFieldData P X j hj V v i = V i :=
  Function.update_of_ne hi _ _

/-- The data with their own field on `𝖻(D_j)`. -/
@[simp]
theorem stageFieldData_restrict :
    ℓ.stageFieldData P X j hj V (GField.restrict _ ((V j).cast (ℓ.cellNum_eq_of_lt hj))) = V := by
  rw [stageFieldData, GField.glue_restrict, GField.cast_cast, GField.cast_rfl,
    Function.update_eq_self]

end FieldData

/-- `#𝖻'^* = #D*_j` (`starBonds_stageCoordinateSets`). -/
theorem card_starBonds_stageCoordinateSets {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (j : ℕ) (hj : j < n) :
    #(ℓ.stageCoordinateSets P X j hj).starBonds = #(ℓ.stageStarBonds P X j hj) := by
  rw [starBonds_stageCoordinateSets, card_map]

section Ball

variable [CompactSpace G.carrier] (ℓ) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G)

/-- **The ball of the coordinates of a stage** (Core, `lem:stage-coordinates`(iii)): the functions
`B` on `D*_j = 𝖻'^*`, `j = h + m`, with values in `𝔤`, with `g_j ‖B‖_∞ ≤ a_8`. -/
def stageCoordinateBall (m : ℕ) (hm : P.oldOrder n + m < n) :
    Set ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      LieSpace 𝔫.cubeTest.hG) :=
  {B | ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • B)‖ ≤
    fluctCoordRadius 𝔫.cubeTest.r C.L}

end Ball

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {m : ℕ} {hm : P.oldOrder n + m < n} {V : Data G C.toScales}
  {v : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier}

include hX in
omit [CompactSpace G.carrier] in
/-- The data `stageFieldData` agree with `V` off the bonds of `𝖻(D_j)`. -/
theorem eqOn_stageFieldData :
    Set.EqOn (ℓ.stageFieldData P.toOperationParams X (P.oldOrder n + m) hm V v).toBond V.toBond
      (ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm)ᶜ := by
  rintro ⟨i, μ, y⟩ hb
  rcases eq_or_ne i (P.oldOrder n + m) with rfl | hi
  · have hb' : (μ, y.cast (ℓ.cellNum_eq_of_lt hm)) ∉
        (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine := fun h ↦ by
      rw [hX.fine_stageCoordinateSets] at h
      exact hb (mk_mem_stageVariableBonds.2 ((mem_map' _).1 h))
    change ℓ.stageFieldData _ X _ hm V v _ μ y = V _ μ y
    rw [stageFieldData, Function.update_self, GField.cast_apply_eq]
    exact (GField.glue_of_notMem hb').trans (GField.cast_apply_cast ..)
  · exact congrFun₂ (stageFieldData_of_ne hi) μ y

/-- `𝒲` is a set of the fixed fields. -/
@[simp]
theorem stageFactorSet_stageFieldData :
    hX.stageFactorSet hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) =
      hX.stageFactorSet hL 𝔫 m hm V :=
  hX.dependsOnBonds_stageFactorSet hL 𝔫 hX.eqOn_stageFieldData

/-- The reference fields `V^ref_W` are functions of `W` and of the fixed fields. -/
@[simp]
theorem stageReference_stageFieldData :
    hX.stageReference hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) =
      hX.stageReference hL 𝔫 m hm V :=
  hX.dependsOnBonds_stageReference hL 𝔫 hX.eqOn_stageFieldData

/-! ### The coordinates `g_j B_j` -/

/-- **The coordinates `g_j B_j` of a stage** (Core, `def:preparatory-tests`(v)), with values in
`𝔤`: `(1/i) log(V^{(m)}_j(b) V^{(j)}_X(b)⁻¹)` at the bonds `b` of `D*_j = 𝖻'^*`, on the unit lattice
of `T^{(j+1)}`; `V^{(j)}_X` is `V^ref_W` at the averages `W = M(V^{(m)}_j)`.  Where `χ'_j ≠ 0` it is
`g_j B_j` of `stageCoordinate` (`val_stageScaledCoordinate`). -/
def stageScaledCoordinate (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      LieSpace 𝔫.cubeTest.hG :=
  logChartAt 𝔫.cubeTest.hG
    (GField.restrict _ (hX.stageReference hL 𝔫 m hm V (coarseAverage 𝔫.cubeTest.hr _
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))))
    (GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))

/-- **The fields of a stage in the image of its coordinates** (Core, `lem:stage-coordinates`): the
fields `Ψ(W, B̃)` on `𝖻(D_j)`, `j = h + m`, with `W ∈ 𝒲` (`stageFactorSet`) and `‖B̃‖_∞ ≤ a_8`, the
coordinates `Ψ` of `thm:fluctuation-coordinates` about the reference fields `V^ref_W`
(`stageReference`).  Where `φ_m χ'_j` does not vanish the field of the stage lies in it
(`MinimiserConstants.IsStageFieldConstant.mem_stageImage`). -/
def stageImage (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    Set ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier) :=
  (fun p ↦ fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _ (hX.stageReference hL 𝔫 m hm V p.1) p.2) ''
    hX.stageFactorSet hL 𝔫 m hm V ×ˢ
      {B | ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤ fluctCoordRadius 𝔫.cubeTest.r C.L}

/-- **The map of the coordinates of a stage** (Core, `eq:preparatory-field`):
`(W, B) ↦ Ψ(W, g_j B)`, `j = h + m`, the coordinates `Ψ` of `thm:fluctuation-coordinates` about the
reference fields `V^ref_W` (`stageReference`). -/
def stageMap (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    (p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)) :
    (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier :=
  fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _ (hX.stageReference hL 𝔫 m hm V p.1)
    (𝔫.g (P.oldOrder n + m) • p.2)

/-- **The domain of the coordinates of a stage** (Core, `lem:stage-coordinates`(iii)): `𝒲 × {B |
g_j ‖B‖_∞ ≤ a_8}`, with the set `𝒲` of the `W` with `φ_m ≠ 0` (`stageFactorSet`). -/
def stageCoordinateDomain (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    Set (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)) :=
  hX.stageFactorSet hL 𝔫 m hm V ×ˢ ℓ.stageCoordinateBall P X 𝔫 m hm

/-- **The density of the coordinates of a stage** (Core, `eq:stage-jacobian`):
`g_j^{𝖽 #D*_j} 𝒥(W, g_j B)`, `𝖽 = dim 𝔤`, with the Jacobian `𝒥` of `thm:fluctuation-coordinates`
(`fluctJacobian`). -/
def stageDensity (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    (p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)) : ℝ :=
  𝔫.g (P.oldOrder n + m) ^ (#(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) *
      Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
    fluctJacobian 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _ (hX.stageReference hL 𝔫 m hm V p.1).toConfig
      (𝔫.g (P.oldOrder n + m) • p.2)

section Bounds

variable {hX hL 𝔫}

/-- **The deviation on `D*_j` where `χ'_j ≠ 0`** (Core, the remark after `def:preparatory-tests`):
`‖V^{(m)}_j(b) V^{(j)}_X(b)⁻¹ - 1‖ ≤ 2 (1 + κ_s) δ'_j`. -/
theorem bondDeviation_le_of_stageDeviationTest_ne_zero (hκ : 0 < 𝔫.κs)
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    bondDeviation (V (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm V) b ≤
      (1 + ENNReal.ofReal 𝔫.κs) * ENNReal.ofReal (2 * P.δ' (P.oldOrder n + m)) := by
  classical
  rw [stageDeviationTest, ne_eq, ite_eq_right_iff, not_forall] at h
  have ht : ENNReal.ofReal (2 * P.δ' (P.oldOrder n + m)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos two_pos (P.δ'_pos _))).ne'
  exact (bondDeviation_le_bondsDeviation hb).trans ((softChi_div_pos_iff hκ ht
    ENNReal.ofReal_ne_top).1 ((softChi_nonneg _ _).lt_of_ne' h.2)).le

/-- The coordinate `g_j B_j(b)` at a bond `b` of `D*_j` is the logarithm of
`V^{(m)}_j(b) V^{(j)}_X(b)⁻¹`. -/
theorem stageScaledCoordinate_apply {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
    (hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    hX.stageScaledCoordinate hL 𝔫 m hm V ⟨_, hb'⟩ = logChart 𝔫.cubeTest.hG
      (V (P.oldOrder n + m) b.1 b.2 * (hX.stageReferenceField hL 𝔫 m hm V b.1 b.2)⁻¹) := by
  simp only [stageScaledCoordinate, logChartAt_apply, GField.restrict_apply, GField.cast_apply_cast,
    hX.stageReference_coarseAverage_apply_of_mem hL 𝔫 (stageStarBonds_subset _ _ hb)]

/-- Every bond of `𝖻'^*` is a bond of `D*_j` read on the unit lattice of `T^{(j+1)}`. -/
theorem exists_mem_stageStarBonds
    (b : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    ∃ b₀ ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm,
      (b₀.1, b₀.2.cast (ℓ.cellNum_eq_of_lt hm)) = b.1 :=
  mem_map.1 ((Finset.ext_iff.1 (starBonds_stageCoordinateSets _ hm) _).1 b.2)

/-- **The deviation on `D*_j` where `χ'_j ≠ 0`** in the operator norm, for `κ_s ≤ 1/4` (Core, the
remark after `def:preparatory-tests`): `‖V^{(m)}_j(b) V^{(j)}_X(b)⁻¹ - 1‖ ≤ (5/2) δ'_j`. -/
theorem norm_sub_one_le_of_stageDeviationTest_ne_zero (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    ‖(((V (P.oldOrder n + m) b.1 b.2 *
        (hX.stageReferenceField hL 𝔫 m hm V b.1 b.2)⁻¹ : G.carrier) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      5 / 2 * P.δ' (P.oldOrder n + m) := by
  have hδ₀ := P.δ'_pos (P.oldOrder n + m)
  have h₁ := (bondDeviation_le_of_stageDeviationTest_ne_zero hκ h hb).trans <|
    mul_le_mul_left (add_le_add_right (ENNReal.ofReal_le_ofReal hκ') 1) _
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), bondDeviation_le_ofReal_iff (by positivity)] at h₁
  exact h₁.trans_eq (by ring)

/-- The deviation on `D*_j` is in the domain of the logarithm if `δ'_j ≤ a_8/(5π)`:
`(5/2) δ'_j ≤ a_8/(2π)`. -/
private theorem norm_sub_one_le (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    ‖(((V (P.oldOrder n + m) b.1 b.2 *
        (hX.stageReferenceField hL 𝔫 m hm V b.1 b.2)⁻¹ : G.carrier) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      fluctCoordRadius 𝔫.cubeTest.r C.L / (2 * Real.pi) := by
  refine (norm_sub_one_le_of_stageDeviationTest_ne_zero hκ hκ' h hb).trans
    ((mul_le_mul_of_nonneg_left hδ (by norm_num)).trans_eq ?_)
  field_simp

/-- **`g_j ‖B_j‖_∞ ≤ (5π/4) δ'_j`** (Core, the proof of `lem:stage-coordinates`(ii)): where
`χ'_j ≠ 0`, for `δ'_j ≤ a_8/(5π)`, `g_j ‖B_j‖_∞ ≤ (π/2) (5/2) δ'_j`, with the radius `a_8`
(`fluctCoordRadius`) of the coordinates of the fluctuation. -/
theorem norm_lieForm_stageScaledCoordinate_le_δ' (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    ‖lieForm 𝔫.cubeTest.hG _ (hX.stageScaledCoordinate hL 𝔫 m hm V)‖ ≤
      5 * Real.pi / 4 * P.δ' (P.oldOrder n + m) := by
  have hδ₀ := P.δ'_pos (P.oldOrder n + m)
  refine (norm_lieForm_le_iff (by positivity)).2 fun ⟨b, hb'⟩ ↦ ?_
  obtain ⟨b, hb, rfl⟩ := exists_mem_stageStarBonds ⟨b, hb'⟩
  rw [stageScaledCoordinate_apply hb]
  refine (norm_val_logChart_le _ 𝔫.cubeTest.hr ((norm_sub_one_le hκ hκ' hδ h hb).trans
    (fluctCoordRadius_div_two_pi_le 𝔫.cubeTest.hr.pos C.L_pos))).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_sub_one_le_of_stageDeviationTest_ne_zero hκ hκ' h hb)
    (by positivity)).trans_eq (by ring)

@[deprecated norm_lieForm_stageScaledCoordinate_le_δ' (since := "2026-12-26")]
alias norm_lieForm_stageScaledCoordinate_le_mul := norm_lieForm_stageScaledCoordinate_le_δ'

/-- **`g_j ‖B_j‖_∞ ≤ a_8/4`** (Core, the proof of `lem:stage-coordinates`(ii)), where
`χ'_j ≠ 0`, for `δ'_j ≤ a_8/(5π)` (`norm_lieForm_stageScaledCoordinate_le_δ'`). -/
theorem norm_lieForm_stageScaledCoordinate_le (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    ‖lieForm 𝔫.cubeTest.hG _ (hX.stageScaledCoordinate hL 𝔫 m hm V)‖ ≤
      fluctCoordRadius 𝔫.cubeTest.r C.L / 4 :=
  (norm_lieForm_stageScaledCoordinate_le_δ' hκ hκ' hδ h).trans
    ((mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq (by field_simp))

/-- **`stageScaledCoordinate` is `g_j B_j`** (Core, `def:preparatory-tests`(v)), with the
coordinates `B_j` of `stageCoordinate`, where `χ'_j ≠ 0`, for `δ'_j ≤ a_8/(5π)`. -/
theorem val_stageScaledCoordinate (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (hg : 𝔫.g (P.oldOrder n + m) ≠ 0) (h : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
    (hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    val (hX.stageScaledCoordinate hL 𝔫 m hm V ⟨_, hb'⟩) =
      (𝔫.g (P.oldOrder n + m) : ℂ) • hX.stageCoordinate hL 𝔫 m hm V b := by
  classical
  have hreg := (ite_ne_right_iff.1 h).1
  rw [stageScaledCoordinate_apply hb, stageCoordinate, ite_eq_left hreg,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hg), val_logChart_eq_smul_logM 𝔫.cubeTest.hr
      ((norm_sub_one_le hκ hκ' hδ h hb).trans
        (fluctCoordRadius_div_two_pi_le 𝔫.cubeTest.hr.pos C.L_pos)), bondLog, one_div,
    Complex.inv_I]
  rfl

end Bounds

end IsSmallOld

end Label

/-! ### Parts (ii) and (iii) of the lemma -/

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c c' : ℝ}

variable (K hr hG) in
/-- **`c` is a number of `eq:preparatory-field`** for the numbers `K` of `thm:minimiser` (Core,
`lem:stage-coordinates`(ii)): in the setting of `thm:minimiser` (`HistoryTests.MinimiserSetting`)
with the mean transports and `0 < κ_s ≤ 1/4`, if `2 a_⋆ ≤ c` and `δ'_j ≤ c`, then at the data `V`
at which `φ_m χ'_j` does not vanish the field of the stage is, on `𝖻(D_j)`,

`V^{(m)}_j = Ψ(W, g_j B_j)`, `W = M(V^{(m)}_j)`,

with the coordinates `Ψ` of `thm:fluctuation-coordinates` about `V^ref_W = V^{(j)}_X`
(`fluctCoord`).  Numbers `c > 0` with this property exist (`exists_isStageFieldConstant`). -/
def IsStageFieldConstant (c : ℝ) : Prop :=
  ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ}
      (hm : P.oldOrder n + m < n) (V : Data G C.toScales),
      2 * P.aStar ≤ c → P.δ' (P.oldOrder n + m) ≤ c →
      hX.stageFactor hL 𝔫 m hm V ≠ 0 → hX.stageDeviationTest hL 𝔫 m hm V ≠ 0 →
        fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L
            (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
            (hX.stageReference hL 𝔫 m hm V (coarseAverage 𝔫.cubeTest.hr _
              ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))))
            (hX.stageScaledCoordinate hL 𝔫 m hm V) =
          GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))

/-- A smaller number is a number of `eq:preparatory-field` as well. -/
theorem IsStageFieldConstant.mono (h : K.IsStageFieldConstant hr hG c) (hc : c' ≤ c) :
    K.IsStageFieldConstant hr hG c' :=
  fun 𝔫 hS h𝔱 hκ hκ' _ _ _ _ hX hL _ hm V hP hδ ↦
    h 𝔫 hS h𝔱 hκ hκ' hX hL hm V (hP.trans hc) (hδ.trans hc)

variable (K hr hG) in
/-- **`eq:preparatory-field` holds for small `a_⋆` and `δ'_j`** (Core,
`lem:stage-coordinates`(ii)): for a connected `G`, at numbers `K` of `thm:minimiser`, there is a
number `c > 0`, depending on `K` only, with the property `IsStageFieldConstant`.

The proof is that of the Core, with `lem:central-bond` used about the reference field.  By (i) the
fields `V^{(m)}_j` and `V^ref_W` are equal on the bonds of `𝖿'` and have the same averages `W` on
`𝖼(D_j)`, and on `D*_j` they are within `(5/2) δ'_j` of each other, since `χ'_j ≠ 0`
(`norm_sub_one_le_of_stageDeviationTest_ne_zero`).  The loops of the bonds of `𝖼(D_j)` in `V^ref_W`
are small for small `a_⋆`, since the plaquettes of the minimiser `U^{(m+1)}_{n,X}` are
(`exists_avgLoopsAt_stageReference`).  So `V^{(m)}_j = Ψ(W, B̃)` with `B̃` the logarithm of the
deviation on `D*_j` (`exists_fluctCoord_logChartAt_eq`), and `B̃ = g_j B_j`.

The Core compares `V^{(m)}_j` with `Ũ = Ψ(W, g_j B_j)`, which agrees with it off the central bonds,
and bounds the loops of `Ũ`.  Here `V^{(m)}_j` is near `V^ref_W` at the central bonds too, so that
it is in the image of `Ψ` (`thm:fluctuation-coordinates`(ii)), and no bound of `Ũ` is needed. -/
theorem exists_isStageFieldConstant [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), K.IsStageFieldConstant hr hG c := by
  by_cases hLo : Odd L
  swap
  · exact ⟨1, one_pos, fun {_ C} _ hS ↦ absurd (hS.L_eq ▸ C.odd_L) hLo⟩
  obtain ⟨c₁, hc₁, href⟩ := K.exists_isStageReferenceConstant hr hG
  obtain ⟨c₂, hc₂, hcoord⟩ := exists_fluctCoord_logChartAt_eq hr hG hLo
  obtain ⟨c₃, hc₃, hloop⟩ := K.exists_avgLoopsAt_stageReference hr hG hc₂
  refine ⟨min (min c₁ c₃) (2 / 5 * c₂), by positivity,
    fun {eMc C} 𝔫 hS h𝔱 hκ hκ' {n ℓ P X} hX hL {m} hm V hP hδ h₁ h₂ ↦ ?_⟩
  have hw := (hX.stageFactor_ne_zero_iff hL 𝔫).1 h₁
  have hfam := href.isReferenceFamily hS h𝔱
    (hP.trans ((min_le_left _ _).trans (min_le_left _ _))) hX hL hm V
  have hl := hloop 𝔫 hS hX hL hm V _ (IsRegularData.mono (hX.stageFactorSet_subset hL 𝔫 hw)
    (hP.trans ((min_le_left _ _).trans (min_le_right _ _))))
  -- the deviation on `D*_j`
  have hstar : ∀ b ∈ (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds,
      ‖((((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm) b.1 b.2 *
        (hX.stageReference hL 𝔫 m hm V (coarseAverage 𝔫.cubeTest.hr _
          ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))) b.1 b.2)⁻¹ : G.carrier) :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ c₂ := fun b hb' ↦ by
    obtain ⟨b, hb, rfl⟩ := exists_mem_stageStarBonds ⟨b, hb'⟩
    rw [GField.cast_apply_cast,
      hX.stageReference_coarseAverage_apply_of_mem hL 𝔫 (stageStarBonds_subset _ _ hb)]
    refine (norm_sub_one_le_of_stageDeviationTest_ne_zero hκ hκ' h₂ hb).trans ?_
    linarith [hδ.trans (min_le_right _ _)]
  -- the scale factor and the radius of the tests are those of `K`
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  exact hcoord (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
    (hfam.isCoordinateSetting _ hw) hl (hfam.coarseAverage_eq _ hw).symm hstar

/-! ### The numbers -/

variable (K hr hG) in
/-- **`c` is a number for (i) and (ii) of `lem:stage-coordinates`** for the numbers `K` of
`thm:minimiser` (Core; `IsStageReferenceConstant`, `IsStageFieldConstant`).  The number `c_sc` of
the lemma is the least of `c` and `a_8/(5π)`.  Such numbers `c > 0` exist
(`exists_isStageConstant`). -/
structure IsStageConstant (c : ℝ) : Prop where
  /-- `c` is a number of (i). -/
  isStageReferenceConstant : K.IsStageReferenceConstant hr hG c
  /-- `c` is a number of (ii). -/
  isStageFieldConstant : K.IsStageFieldConstant hr hG c

variable (K hr hG) in
/-- **A number for (i) and (ii) of `lem:stage-coordinates` exists** (Core), for a connected `G`: the
least of the two numbers. -/
theorem exists_isStageConstant [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), K.IsStageConstant hr hG c := by
  obtain ⟨c₁, h₁, hc₁⟩ := K.exists_isStageReferenceConstant hr hG
  obtain ⟨c₂, h₂, hc₂⟩ := K.exists_isStageFieldConstant hr hG
  exact ⟨min c₁ c₂, lt_min h₁ h₂, hc₁.mono (min_le_left _ _), hc₂.mono (min_le_right _ _)⟩

variable (K hr hG) in
/-- **The hypotheses of `lem:stage-coordinates`(i) and of `eq:preparatory-field` which do not name a
stage** (Core), for a number `c` (`IsStageConstant`): the setting of `thm:minimiser` with the mean
transports, `0 < κ_s ≤ 1/4` and `2 a_⋆ ≤ c`. The thresholds are added in `IsStageSetting`, at all
stages, and in `IsStageSettingAt`, at one scale. -/
structure IsStageSettingBase (eMc : ℕ) (c : ℝ) {C : CubeSystem} (𝔫 : StageNumbers C G)
    (P : ROperationParams) : Prop where
  /-- The setting of `thm:minimiser`. -/
  minimiserSetting : 𝔫.MinimiserSetting K hr hG eMc
  /-- The tests use the mean transports. -/
  usesMeanTransports : 𝔫.UsesMeanTransports
  /-- `κ_s > 0`. -/
  κs_pos : 0 < 𝔫.κs
  /-- `κ_s ≤ 1/4`. -/
  κs_le : 𝔫.κs ≤ 1 / 4
  /-- `2 a_⋆ ≤ c`. -/
  two_mul_aStar_le : 2 * P.aStar ≤ c

variable (K hr hG) in
/-- **The hypotheses of `lem:stage-coordinates`(i) and of `eq:preparatory-field` on the numbers** of
the operation `𝐑` of the order `n` (Core), at all its stages `j = h + m < n`, for a number `c`
(`IsStageConstant`): the setting of `thm:minimiser` with the mean transports, `0 < κ_s ≤ 1/4`,
`2 a_⋆ ≤ c`, and `δ'_j ≤ c` at the stages.  `lem:label-data-background` and the chain at the new
background (`prop:chain-real`) use the numbers in this form. -/
structure IsStageSetting (eMc : ℕ) (c : ℝ) {C : CubeSystem} (𝔫 : StageNumbers C G)
    (P : ROperationParams) (n : ℕ) : Prop extends K.IsStageSettingBase hr hG eMc c 𝔫 P where
  /-- `δ'_j ≤ c` at every stage. -/
  δ'_le : ∀ {m : ℕ}, P.oldOrder n + m < n → P.δ' (P.oldOrder n + m) ≤ c

variable (K hr hG) in
/-- The hypotheses of `MinimiserConstants.IsStageSetting` at the single scale `j = h + m`
(Core, proof of `prop:preparatory-tests`, `eq:preparatory-b`). Only the threshold at this
scale is used to construct the new background. -/
structure IsStageSettingAt (eMc : ℕ) (c : ℝ) {C : CubeSystem} (𝔫 : StageNumbers C G)
    (P : ROperationParams) (j : ℕ) : Prop extends K.IsStageSettingBase hr hG eMc c 𝔫 P where
  /-- The threshold of this stage is small. -/
  δ'_le : P.δ' j ≤ c

/-- Restrict the hypotheses of `lem:stage-coordinates` to stage `m`, of scale `j = h + m`. -/
theorem IsStageSetting.isStageSettingAt {eMc n m : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
    {P : ROperationParams} (h : K.IsStageSetting hr hG eMc c 𝔫 P n)
    (hm : P.oldOrder n + m < n) : K.IsStageSettingAt hr hG eMc c 𝔫 P (P.oldOrder n + m) :=
  ⟨h.toIsStageSettingBase, h.δ'_le hm⟩

variable (K hr hG) in
/-- **The hypotheses of `lem:stage-coordinates` on the numbers** of the operation `𝐑` of the order
`n` (Core), at all its stages `j = h + m < n`, for a number `c` (`IsStageConstant`): those of
`IsStageSetting`, and `δ'_j ≤ a_8/(5π)`, `g_j > 0` at the stages. -/
structure IsStageNumbers (eMc : ℕ) (c : ℝ) {C : CubeSystem} (𝔫 : StageNumbers C G)
    (P : ROperationParams) (n : ℕ) : Prop extends K.IsStageSetting hr hG eMc c 𝔫 P n where
  /-- `δ'_j ≤ a_8/(5π)` at every stage, with the radius `a_8` of the tests. -/
  δ'_le_radius : ∀ {m : ℕ}, P.oldOrder n + m < n →
    P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi)
  /-- `g_j > 0` at every stage. -/
  g_pos : ∀ {m : ℕ}, P.oldOrder n + m < n → 0 < 𝔫.g (P.oldOrder n + m)

section ChangeOfVariables

variable {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The field of a stage lies in the image of its coordinates** where `φ_m χ'_j` does not vanish,
for `2 a_⋆ ≤ c`, `δ'_j ≤ c` and `δ'_j ≤ a_8/(5π)`: a consequence of Core
`lem:stage-coordinates`(ii).  The statement gives only `v ∈ Ψ(𝒲 × {‖B̃‖_∞ ≤ a_8})`; the witness
comes from the proof: `v` is `Ψ(W, g_j B_j)` with `W = M(v) ∈ 𝒲` (`IsStageFieldConstant`) and
`g_j ‖B_j‖_∞ ≤ a_8/4` (`norm_lieForm_stageScaledCoordinate_le`), which together are the full
part (ii). -/
theorem IsStageFieldConstant.mem_stageImage (hc : K.IsStageFieldConstant hr hG c)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
    (hκ' : 𝔫.κs ≤ 1 / 4) (hP : 2 * P.aStar ≤ c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (hδ : P.δ' (P.oldOrder n + m) ≤ c)
    (hδ' : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (V : Data G C.toScales)
    {v : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier}
    (hv : hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
      hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) ≠ 0) :
    v ∈ hX.stageImage hL 𝔫 m hm V := by
  have ha := fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hv
  have hw := (hX.stageFactor_ne_zero_iff hL 𝔫).1 h₁
  have he := hc 𝔫 hS h𝔱 hκ hκ' hX hL hm _ hP hδ h₁ h₂
  simp only [stageFactorSet_stageFieldData, stageReference_stageFieldData,
    cast_stageFieldData_self, GField.restrict_glue] at hw he
  exact ⟨(_, _), ⟨hw, (norm_lieForm_stageScaledCoordinate_le hκ hκ' hδ' h₂).trans (by linarith)⟩,
    he⟩

/-- **`lem:stage-coordinates`(iii), `eq:stage-jacobian`** (Core): the change of variables of the
stage `m`, `j = h + m`, of the operation `𝐑` on a small and old component `X`, for `δ'_j ≤ c_sc`
and `g_j > 0` at this stage.  The data `V` other than `V^{(m)}_j` on `𝖻(D_j)` are fixed, and `V[v]`
are the data with the field `v` there (`stageFieldData`).  For an integrable function `Φ` of `v`,
with values in a real normed space, which vanishes where `(φ_m χ'_j)(V[v]) = 0`, and a bounded Borel
function `f` of the fields on `𝖼(D_j)`,

`∫ f(M(v)) Φ(v) dv = ∫_𝒲 f(W) ∫_{g_j ‖B‖_∞ ≤ a_8} g_j^{𝖽 #D*_j} 𝒥(W, g_j B) Φ(Ψ(W, g_j B)) dB dW`,

with the product Haar measures on `𝖻(D_j)` and `𝖼(D_j)`, the product Lebesgue measure on the
functions `B` on `D*_j` with values in `𝔤`, `𝖽 = dim 𝔤`, the set `𝒲` of the `W` with `φ_m ≠ 0`
(`stageFactorSet`) and the Jacobian `𝒥` of `thm:fluctuation-coordinates` (`fluctJacobian`).  The
Core has `Φ = φ_m χ'_j F` with a bounded Borel function `F`.

By `lem:stage-coordinates`(ii) (`IsStageFieldConstant`) the function `Φ` vanishes outside the image
of `Ψ`, so that `thm:fluctuation-coordinates`(iii) applies with `B̃ = g_j B`
(`integral_smul_eq_integral_fluctCoord_smul`), in the setting of (i)
(`IsStageReferenceConstant`). -/
theorem IsStageConstant.integral_smul_eq (hc : K.IsStageConstant hr hG c)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
    (hκ' : 𝔫.κs ≤ 1 / 4) (hP : 2 * P.aStar ≤ c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (hδ : P.δ' (P.oldOrder n + m) ≤ c)
    (hδ' : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (hg : 0 < 𝔫.g (P.oldOrder n + m)) (V : Data G C.toScales)
    {Φ : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine →
      G.carrier) → E} (hΦ : Integrable Φ (Measure.pi fun _ ↦ haar G))
    (hΦ0 : ∀ v, Φ v ≠ 0 →
      hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
        hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) ≠ 0)
    {f : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ v, f (coarseAverage 𝔫.cubeTest.hr _ (GField.glue _ v
          ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))) • Φ v
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫ w in hX.stageFactorSet hL 𝔫 m hm V, f w •
        ∫ B in ℓ.stageCoordinateBall P X 𝔫 m hm,
          hX.stageDensity hL 𝔫 m hm V (w, B) • Φ (hX.stageMap hL 𝔫 m hm V (w, B))
            ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  have hfam := IsStageReferenceConstant.isReferenceFamily hc.isStageReferenceConstant hS
    h𝔱 hP hX hL hm V
  unfold Label.IsSmallOld.stageMap Label.IsSmallOld.stageDensity Label.stageCoordinateBall
  rw [← card_starBonds_stageCoordinateSets]
  refine integral_smul_eq_integral_fluctCoord_smul hg C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)) hfam
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos) hΦ (fun v hv ↦ ?_) hf hfb
  -- `Φ` vanishes outside the image of `Ψ`
  by_contra hne
  obtain ⟨⟨W, B⟩, ⟨hW, hB⟩, he⟩ := IsStageFieldConstant.mem_stageImage hc.isStageFieldConstant hS
    h𝔱 hκ hκ' hP hX hL hm hδ hδ' V (hΦ0 v hne)
  exact hv W hW B hB he

/-- **`lem:stage-coordinates`(iii), `eq:stage-jacobian`, at every stage of the operation** (Core):
`IsStageConstant.integral_smul_eq` for numbers which satisfy its hypotheses at all the stages, the
form used when the stages are composed. -/
theorem IsStageNumbers.integral_smul_eq (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    {Φ : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine →
      G.carrier) → E} (hΦ : Integrable Φ (Measure.pi fun _ ↦ haar G))
    (hΦ0 : ∀ v, Φ v ≠ 0 →
      hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
        hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) ≠ 0)
    {f : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ v, f (coarseAverage 𝔫.cubeTest.hr _ (GField.glue _ v
          ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))) • Φ v
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫ w in hX.stageFactorSet hL 𝔫 m hm V, f w •
        ∫ B in ℓ.stageCoordinateBall P X 𝔫 m hm,
          hX.stageDensity hL 𝔫 m hm V (w, B) • Φ (hX.stageMap hL 𝔫 m hm V (w, B))
            ∂volume ∂(Measure.pi fun _ ↦ haar G) :=
  hc.integral_smul_eq hN.minimiserSetting hN.usesMeanTransports hN.κs_pos hN.κs_le
    hN.two_mul_aStar_le hX hL hm (hN.δ'_le hm) (hN.δ'_le_radius hm) (hN.g_pos hm) V hΦ hΦ0 hf hfb

/-- **`lem:stage-coordinates`(iii), `eq:stage-jacobian`, as a change of variables** (Core): for
`2 a_⋆ ≤ c` and `g_j > 0`, `(W, B) ↦ Ψ(W, g_j B)` carries `g_j^{𝖽 #D*_j} 𝒥(W, g_j B) dB dW` on
`𝒲 × {g_j ‖B‖_∞ ≤ a_8}` to the product Haar measure of the fields `v` on `𝖻(D_j)` restricted to
the image of the coordinates (`stageImage`); `𝖽 = dim 𝔤`.  It is the measure form of
`IsStageConstant.integral_smul_eq`: where `φ_m χ'_j ≠ 0` the field lies in the image
(`IsStageFieldConstant.mem_stageImage`).  It is `isChangeOfVariables_fluctCoord_smul` in the
setting of `lem:stage-coordinates`(i) (`IsStageReferenceConstant.isReferenceFamily`). -/
theorem IsStageReferenceConstant.isChangeOfVariables (hc : K.IsStageReferenceConstant hr hG c)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hP : 2 * P.aStar ≤ c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    (hg : 0 < 𝔫.g (P.oldOrder n + m)) (V : Data G C.toScales) :
    Measure.IsChangeOfVariables (hX.stageMap hL 𝔫 m hm V)
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (hX.stageCoordinateDomain hL 𝔫 m hm V))
      (fun p ↦ ENNReal.ofReal (hX.stageDensity hL 𝔫 m hm V p))
      ((Measure.pi fun _ ↦ haar G).restrict (hX.stageImage hL 𝔫 m hm V)) := by
  unfold Label.IsSmallOld.stageMap Label.IsSmallOld.stageCoordinateDomain
    Label.IsSmallOld.stageDensity Label.stageCoordinateBall
  rw [← card_starBonds_stageCoordinateSets]
  exact isChangeOfVariables_fluctCoord_smul hg C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
    (hc.isReferenceFamily hS h𝔱 hP hX hL hm V) (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)

/-- **`lem:stage-coordinates`(ii), at every stage of the operation** (Core):
`IsStageFieldConstant.mem_stageImage` for numbers which satisfy its hypotheses at all the
stages. -/
theorem IsStageNumbers.mem_stageImage (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    {v : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier}
    (hv : hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
      hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) ≠ 0) :
    v ∈ hX.stageImage hL 𝔫 m hm V :=
  IsStageFieldConstant.mem_stageImage hc.isStageFieldConstant hN.minimiserSetting
    hN.usesMeanTransports hN.κs_pos hN.κs_le hN.two_mul_aStar_le hX hL hm (hN.δ'_le hm)
    (hN.δ'_le_radius hm) V hv

/-- **`lem:stage-coordinates`(iii), `eq:stage-jacobian`, as a change of variables, at every stage
of the operation** (Core): `IsStageReferenceConstant.isChangeOfVariables` for numbers which
satisfy its hypotheses at all the stages, the form used when the stages are composed. -/
theorem IsStageNumbers.isChangeOfVariables (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    Measure.IsChangeOfVariables (hX.stageMap hL 𝔫 m hm V)
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (hX.stageCoordinateDomain hL 𝔫 m hm V))
      (fun p ↦ ENNReal.ofReal (hX.stageDensity hL 𝔫 m hm V p))
      ((Measure.pi fun _ ↦ haar G).restrict (hX.stageImage hL 𝔫 m hm V)) :=
  IsStageReferenceConstant.isChangeOfVariables hc.isStageReferenceConstant hN.minimiserSetting
    hN.usesMeanTransports hN.two_mul_aStar_le hX hL hm (hN.g_pos hm) V

end ChangeOfVariables

end MinimiserConstants

end WilsonLoop

end CoreLean
