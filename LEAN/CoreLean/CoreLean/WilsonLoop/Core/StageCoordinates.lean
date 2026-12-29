module

public import CoreLean.WilsonLoop.Core.StageCoordinateSets
public import CoreLean.WilsonLoop.Core.StageInvariance

/-!
# The coordinates of a stage of the operation `𝐑`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) disintegrates, at the
stage `m` of the operation `𝐑` of a small and old component `X`, the Haar measure of the field
`V^{(m)}_j` on the bonds `𝖻(D_j)`, `j = h + m`, over its averages `W = M(V^{(m)}_j)` on the bonds
`𝖼(D_j)`, with the fluctuation about the field `V^{(j)}_X = M^j(U^{(m+1)}_{n,X})` as the variable of
the fibres.  The fields other than `V^{(m)}_j` on `𝖻(D_j)` are fixed.  This file has the objects of
the lemma as functions of `W`, and its part (i): the hypotheses of `thm:fluctuation-coordinates`
hold, with the fixed field `V^{(m)}_j`, the set `𝒲 = {W | φ_m ≠ 0}` and the reference fields
`V^ref_W = V^{(j)}_X`.  With it the results of `Core/FluctuationCoordinates.lean` and
`Core/FluctuationJacobian.lean` apply to a stage; `integral_smul_eq_integral_fluctCoord` is part
(iii) for functions which vanish outside the image of the coordinates.

The proof of (i) is the general statement for the minimisers on a support
(`Core/SupportReferenceFamily.lean`): a stage is a part of a step of the `(m+1)`-th sequence
localised to `X` (`Core/StageCoordinateSets.lean`).

The user of this file is to be the redefined operation `𝐑` on the bonds of a treated component,
where the field of the scale `n` is a function of the old fields: the disintegration of the measure
of the old fields over it is `lem:stage-coordinates`(iii), one stage at a time.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageNewData`: the data `V^{(m)}` with a field `W` on `𝖼(D_j)`; at the
  averages of `V^{(m)}_j` they are the data `V^{(m+1)}` (`Label.stageNext_eq_stageNewData`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageEvaluationField`: the field `V^{(j)}_X` as a function
  of the data `V^{(m+1)}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageRegularSet`: the set of the `W` for which these data
  are regular with a constant `ε₁`, `CoreLean.WilsonLoop.Label.IsSmallOld.stageFactorSet`: the set
  `𝒲`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageReference`: the reference field `V^ref_W`, `V^{(j)}_X`
  on `𝖻(D_j)` completed by `V^{(m)}_j`; `CoreLean.WilsonLoop.Label.stageVariableBonds`: the bonds
  of `𝖻(D_j)` as bonds of the data, the variables of the integral.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageReferenceConstant`: `c` is a number for which
  `lem:stage-coordinates`(i) holds if `2 a_⋆ ≤ c`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageFactor_ne_zero_iff`: `φ_m ≠ 0` iff the averages of
  `V^{(m)}_j` lie in `𝒲`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.dependsOnBonds_stageLocalData_stageNewData`,
  `.dependsOnBonds_stageFactorSet`, `.dependsOnBonds_stageReference`: `𝒲` and `V^ref_W` do not
  read the values of `V^{(m)}_j` on `𝖻(D_j)`, the variables of the integral.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageReference_eq_evaluationReference`: `V^ref_W` is the
  reference field `evaluationReference` of the sequence of `U^{(m+1)}_{n,X}`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isStageReferenceConstant`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsStageReferenceConstant.isReferenceFamily`:
  `lem:stage-coordinates`(i).
* `CoreLean.WilsonLoop.MinimiserConstants.exists_avgLoopsAt_stageReference`: the loops of the bonds
  of `𝖼(D_j)` for `V^ref_W` are small for small `a_⋆`, the condition of `lem:central-bond` in the
  proof of (ii).

## Implementation notes

* **The numbers.**  The Core assumes the hypotheses of `prop:preparatory-tests` on the constants,
  among them `2 a_⋆ ≤ a^v_1` and the condition of `thm:background-field`.  Here (i) needs one
  condition, `2 a_⋆ ≤ c` for a number `c > 0` which depends on the numbers `K` of `thm:minimiser`
  only, as in the case of a step (`MinimiserConstants.IsStepReferenceConstant`).  The number `c_sc`
  of the lemma enters in (ii) only.
* **The set `𝒲`.**  The reference family is proved on the Borel set where the data are regular with
  the constant `2 a_⋆`, which contains `𝒲` (`IsReferenceFamily.mono`).
* **The rule.**  The continuity of the minimiser is stated for the mean transports
  (`HistoryTests.UsesMeanTransports`), as in the case of a step.

## References

* Core, `lem:stage-coordinates`, `eq:preparatory-field`, `eq:stage-factors`,
  `def:preparatory-tests`, `def:successive-sequences`, `thm:fluctuation-coordinates`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The data with a field on `𝖼(D_j)` -/

section NewData

variable (ℓ) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The data `V` with the field `W` on the bonds of `𝖼(D_j)`** (Core, `lem:stage-coordinates`(i)):
on the scale `j + 1` they are `W` on `𝖼(D_j)`, and all the other data are those of `V`.  For
`V = V^{(m)}`, `j = h + m`, and the averages `W = M(V^{(m)}_j)` they are the data `V^{(m+1)}`
(`stageNext_eq_stageNewData`). -/
def stageNewData (j : ℕ) (hj : j < n) (V : Data G C.toScales)
    (w : (ℓ.stageCoordinateSets P X j hj).coarse → G.carrier) : Data G C.toScales :=
  Function.update V (j + 1) (GField.glue (ℓ.stageCoordinateSets P X j hj).coarse w (V (j + 1)))

variable {ℓ P X} {j : ℕ} {hj : j < n} {V V' : Data G C.toScales}
  {w : (ℓ.stageCoordinateSets P X j hj).coarse → G.carrier}

theorem stageNewData_of_ne {i : ℕ} (hi : i ≠ j + 1) : ℓ.stageNewData P X j hj V w i = V i :=
  Function.update_of_ne hi _ _

@[simp]
theorem stageNewData_succ : ℓ.stageNewData P X j hj V w (j + 1) =
    GField.glue (ℓ.stageCoordinateSets P X j hj).coarse w (V (j + 1)) :=
  Function.update_self ..

/-- **The passage from `V^{(m)}` to `V^{(m+1)}` writes the averages of `V^{(m)}_j` on `𝖼(D_j)`**
(Core, `def:successive-sequences`(ii)). -/
theorem stageNext_eq_stageNewData [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (V : Data G C.toScales) :
    ℓ.stageNext P X hr j hj V = ℓ.stageNewData P X j hj V
      (coarseAverage hr (ℓ.stageCoordinateSets P X j hj)
        ((V j).cast (ℓ.cellNum_eq_of_lt hj))) := by
  refine congrArg (Function.update V (j + 1)) (funext fun μ ↦ funext fun y ↦ ?_)
  by_cases h : (μ, y) ∈ ℓ.stageCoarseBonds P X j hj
  · refine (ite_eq_left h).trans (Eq.trans ?_
      (GField.glue_of_mem (B := (ℓ.stageCoordinateSets P X j hj).coarse) h).symm)
    rfl
  · exact (ite_eq_right h).trans (GField.glue_of_notMem h).symm

/-- The data `stageNewData` depend continuously on `W`. -/
theorem continuous_stageNewData (V : Data G C.toScales) :
    Continuous (ℓ.stageNewData P X j hj V) :=
  continuous_const.update _ (GField.continuous_glue_left _ _)

end NewData

/-! ### The variables of the integral -/

section VariableBonds

variable (ℓ) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The bonds of `𝖻(D_j)` as bonds of the data** (Core, `lem:stage-coordinates`): the bonds of the
scale `j` at which the data are the variables of the integral of the stage. -/
def stageVariableBonds (j : ℕ) (hj : j < n) : Set C.toScales.Bond :=
  Sigma.mk j '' (ℓ.stageFineBonds P X j hj : Set (Fin 4 × Site (C.cellNum j)))

variable {ℓ P X} {j : ℕ} {hj : j < n}

@[simp]
theorem mk_mem_stageVariableBonds {b : Fin 4 × Site (C.cellNum j)} :
    (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.stageVariableBonds P X j hj ↔ b ∈ ℓ.stageFineBonds P X j hj :=
  sigma_mk_injective.mem_set_image.trans mem_coe

theorem mk_notMem_stageVariableBonds {i : ℕ} (hi : i ≠ j) (b : Fin 4 × Site (C.cellNum i)) :
    (⟨i, b⟩ : C.toScales.Bond) ∉ ℓ.stageVariableBonds P X j hj := by
  rintro ⟨_, _, h⟩
  exact hi (congrArg Sigma.fst h).symm

/-- Data which agree off the bonds of `𝖻(D_j)` agree on the scales other than `j`. -/
theorem apply_eq_of_eqOn_compl_stageVariableBonds {V V' : Data G C.toScales}
    (h : Set.EqOn V.toBond V'.toBond (ℓ.stageVariableBonds P X j hj)ᶜ) {i : ℕ} (hi : i ≠ j) :
    V i = V' i :=
  funext fun μ ↦ funext fun y ↦ h (mk_notMem_stageVariableBonds hi (μ, y))

end VariableBonds

/-! ### The objects of the lemma -/

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The field `V^{(j)}_X = M^j(U^{(m+1)}_{n,X})` as a function of the data `W = V^{(m+1)}`**
(Core, `def:preparatory-tests`(iii)): at the data `V^{(m+1)}` of `V^{(m)}` it is
`stageReferenceField` (`stageReferenceField_eq_stageEvaluationField`). -/
def stageEvaluationField (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) :
    GField G (C.cellNum (P.oldOrder n + m)) :=
  fieldAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
    ((hX.stageMinimiser hL 𝔫 (m + 1) W).extend (hX.stageLocalData hL 𝔫 (m + 1) W).background)

theorem stageReferenceField_eq_stageEvaluationField (m : ℕ) (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) :
    hX.stageReferenceField hL 𝔫 m hm W = hX.stageEvaluationField hL 𝔫 m hm
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) :=
  rfl

/-- **The fields `W` on `𝖼(D_j)` for which the data of `U^{(m+1)}_{n,X}` are regular on `X` with the
constant `ε₁`** (Core, `def:preparatory-tests`(i), `lem:stage-coordinates`(i)); the Core has
`ε₁ = 2 a_⋆`. -/
def stageRegularSet (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) (ε₁ : ℝ) :
    Set ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) :=
  {w | IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
    ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 (m + 1)
      (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w)) ε₁}

/-- **The set `𝒲`** of the gauge fields `W` on `𝖼(D_j)` for which `φ_m ≠ 0` (Core,
`lem:stage-coordinates`): `φ_m = χ^{(m+1)}_X 𝟏^{(m+1)}_X` is a function of the data `V^{(m+1)}`,
here the data `V` with `W` on `𝖼(D_j)`.  See `stageFactor_ne_zero_iff`. -/
def stageFactorSet (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    Set ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) :=
  {w | hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w) ≠ 0} ∩
    hX.stageRegularSet hL 𝔫 m hm V (2 * P.aStar)

/-- **The reference field `V^ref_W` of a stage** (Core, `lem:stage-coordinates`(i)): the field
`V^{(j)}_X` at the data `V` with `W` on `𝖼(D_j)`, on the bonds of `𝖻(D_j)`, completed by the fixed
field `V_j` on the other bonds; on the unit lattice of `T^{(j+1)}`. -/
def stageReference (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    (w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) :
    GField G (C.L * C.cellNum (P.oldOrder n + m + 1)) :=
  GField.glue (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine
    (GField.restrict _ ((hX.stageEvaluationField hL 𝔫 m hm
      (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w)).cast
        (ℓ.cellNum_eq_of_lt hm)))
    ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))

variable {m : ℕ} {hm : P.oldOrder n + m < n} {V V' : Data G C.toScales}

/-- **`φ_m ≠ 0` iff the averages of `V^{(m)}_j` on `𝖼(D_j)` lie in `𝒲`** (Core,
`lem:stage-coordinates`). -/
theorem stageFactor_ne_zero_iff :
    hX.stageFactor hL 𝔫 m hm V ≠ 0 ↔
      coarseAverage 𝔫.cubeTest.hr (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
        hm) ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) ∈
          hX.stageFactorSet hL 𝔫 m hm V := by
  classical
  rw [stageFactor, stageRegularIndicator, mul_ne_zero_iff, stageNext_eq_stageNewData]
  exact and_congr Iff.rfl (ite_ne_right_iff.trans (and_iff_left one_ne_zero))

/-- **`V^ref_W` at the averages `W` of `V^{(m)}_j` is the field `V^{(j)}_X` of the stage** on the
bonds of `𝖻(D_j)`, the field from which the coordinates `B_j` are formed (`stageCoordinate`). -/
theorem stageReference_coarseAverage_apply_of_mem
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    hX.stageReference hL 𝔫 m hm V (coarseAverage 𝔫.cubeTest.hr _
        ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))) b.1
        (b.2.cast (ℓ.cellNum_eq_of_lt hm)) =
      hX.stageReferenceField hL 𝔫 m hm V b.1 b.2 := by
  have hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine := by
    rw [hX.fine_stageCoordinateSets]
    exact mem_map_of_mem _ hb
  rw [stageReference, GField.glue_of_mem hb', stageReferenceField_eq_stageEvaluationField,
    stageNext_eq_stageNewData, GField.restrict_apply, GField.cast_apply_eq, Site.cast_cast_symm]

/-! ### The variables of the integral are not read -/

/-- **The data of `U^{(m+1)}_{n,X}` with `W` on `𝖼(D_j)` do not read `V_j` on `𝖻(D_j)`** (Core,
`lem:stage-coordinates`: "the fields other than `V^{(m)}_j` on `𝖻(D_j)` are fixed"): the bonds of
`𝖻(D_j)` are not bonds of `𝐁^{(m+1)}` (`stageFineBonds_eq`). -/
theorem dependsOnBonds_stageLocalData_stageNewData
    (w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) :
    Data.DependsOnBonds (fun V ↦ hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w))
      (ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm)ᶜ := by
  intro V V' h
  have key : ∀ i, i ≠ P.oldOrder n + m →
      ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w i =
        ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V' w i := fun i hi ↦ by
    rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hi'
    · rw [stageNewData_succ, stageNewData_succ, apply_eq_of_eqOn_compl_stageVariableBonds h hi]
    · rw [stageNewData_of_ne hi', stageNewData_of_ne hi',
        apply_eq_of_eqOn_compl_stageVariableBonds h hi]
  funext i μ y
  dsimp only
  by_cases hi : i ≤ C.k
  swap
  · rw [stageLocalData_of_not_le _ _ _ hi, stageLocalData_of_not_le _ _ _ hi]
  by_cases hb : (μ, y) ∈ (hX.stageSeq hL (m + 1)).layerBonds i hi
  · rw [stageLocalData_of_mem _ _ _ hi hb, stageLocalData_of_mem _ _ _ hi hb]
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hij
    · rw [stageNewData_of_ne (Nat.lt_succ_self _).ne, stageNewData_of_ne (Nat.lt_succ_self _).ne]
      refine h (x := ⟨_, μ, y⟩) (mk_mem_stageVariableBonds.not.2 fun hb' ↦ ?_)
      rw [hX.stageFineBonds_eq hL] at hb'
      exact (mem_sdiff.1 hb').2 hb
    · rw [key i hij]
  · rw [stageLocalData_of_notMem _ _ _ hi hb, stageLocalData_of_notMem _ _ _ hi hb, key n hm.ne']

/-- **`𝒲` does not read `V_j` on `𝖻(D_j)`** (Core, `lem:stage-coordinates`). -/
theorem dependsOnBonds_stageFactorSet :
    Data.DependsOnBonds (hX.stageFactorSet hL 𝔫 m hm)
      (ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm)ᶜ := fun V V' h ↦ by
  ext w
  have e := hX.dependsOnBonds_stageLocalData_stageNewData hL 𝔫 w h
  simp only [stageFactorSet, stageRegularSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
    hX.cascadeFunction_congr hL 𝔫 e, e]

/-- **`V^ref_W` does not read `V_j` on `𝖻(D_j)`** (Core, `lem:stage-coordinates`). -/
theorem dependsOnBonds_stageReference :
    Data.DependsOnBonds (hX.stageReference hL 𝔫 m hm)
      (ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm)ᶜ := fun V V' h ↦ by
  funext w μ y
  have e := hX.dependsOnBonds_stageLocalData_stageNewData hL 𝔫 w h
  by_cases hb : (μ, y) ∈ (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine
  · simp only [stageReference, GField.glue_of_mem hb, stageEvaluationField, stageMinimiser, e]
  · rw [stageReference, stageReference, GField.glue_of_notMem hb, GField.glue_of_notMem hb,
      GField.cast_apply_eq, GField.cast_apply_eq]
    refine h (x := ⟨_, μ, y.cast _⟩) (mk_mem_stageVariableBonds.not.2 fun hb' ↦ hb ?_)
    rw [hX.fine_stageCoordinateSets, mem_map_equiv]
    exact hb'

/-! ### Measurability -/

/-- The set of the `W` with regular data is a Borel set. -/
theorem measurableSet_stageRegularSet (ε₁ : ℝ) :
    MeasurableSet (hX.stageRegularSet hL 𝔫 m hm V ε₁) :=
  measurableSet_isRegularData 𝔫.cubeTest.hr _ _ (fun i ↦
    (hX.measurable_stageLocalData hL 𝔫 (m + 1) i).comp
      (measurable_pi_iff.2 fun i ↦ ((continuous_apply i).comp
        (continuous_stageNewData V)).measurable)) ε₁

/-- **`𝒲` is a Borel set** (Core, `lem:stage-coordinates`(i)). -/
theorem measurableSet_stageFactorSet : MeasurableSet (hX.stageFactorSet hL 𝔫 m hm V) :=
  (((hX.measurable_cascadeFunction hL 𝔫 (m + 1)).comp
      (measurable_pi_iff.2 fun i ↦ ((continuous_apply i).comp
        (continuous_stageNewData V)).measurable)) (measurableSet_singleton 0).compl).inter
    (hX.measurableSet_stageRegularSet hL 𝔫 _)

theorem stageFactorSet_subset :
    hX.stageFactorSet hL 𝔫 m hm V ⊆ hX.stageRegularSet hL 𝔫 m hm V (2 * P.aStar) :=
  Set.inter_subset_right

/-! ### The reference fields and the minimisers -/

/-- **The data of `U^{(m+1)}_{n,X}` with `W` on `𝖼(D_j)` depend continuously on `W` on the scales
`i ≤ n`** (Core, the proof of `lem:stage-coordinates`(i)): on these scales the averages of the
straight extension of the field of the scale `n` are straight extensions
(`continuous_cubeData_of_le`).  The minimiser does not read the data of the scales above `n`. -/
theorem continuous_stageLocalData_stageNewData (V : Data G C.toScales) {i : ℕ} (hin : i ≤ n) :
    Continuous fun w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
        G.carrier ↦ hX.stageLocalData hL 𝔫 (m + 1)
          (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w) i := by
  have hnew (i : ℕ) := (continuous_apply i).comp
    (continuous_stageNewData (ℓ := ℓ) (P := P.toOperationParams) (X := X) (hj := hm) V)
  simp only [stageLocalData_eq_piecewise, Data.piecewise, hin.trans ℓ.ord_le, ↓reduceDIte]
  exact (GField.continuous_glue _).comp (((GField.continuous_restrict _).comp (hnew i)).prodMk
    ((continuous_cubeData_of_le C 𝔫.cubeTest.hr ℓ.ord_le hin).comp (hnew n)))

/-- **The reference field `V^ref_W` of a stage is formed from the axial minimiser**
(`evaluationReference`; Core, `def:preparatory-tests`(iii)) of the sequence of `U^{(m+1)}_{n,X}` for
its data, under `DomainSeq.MinimiserUniquenessHyp` on the localised sequence. -/
theorem stageReference_eq_evaluationReference [NeZero N] {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 (m + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) :
    hX.stageReference hL 𝔫 m hm V w =
      evaluationReference 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.𝔱 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
        ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))
        (hX.stageLocalData hL 𝔫 (m + 1)
          (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w)) := by
  rw [stageReference, stageEvaluationField, hX.stageMinimiser_eq hL 𝔫 H]
  rfl

end IsSmallOld

end Label

/-! ### Part (i) of the lemma -/

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c c' : ℝ}

/-- **The data of `U^{(m+1)}_{n,X}` are the fixed field on the bonds of `𝖿'`** (Core, the proof of
`lem:stage-coordinates`(i), "the sets"), in the setting of `thm:minimiser`: these bonds are bonds of
the layer `j` of `𝐁^{(m+1)}`, where the data are `V_j`. -/
theorem stageLocalData_stageNewData_apply_of_mem_fixedBonds {eMc : ℕ} {C : CubeSystem}
    {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n)
    (V : Data G C.toScales)
    (w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier)
    {b : Fin 4 × Site (C.L * C.cellNum (P.oldOrder n + m + 1))}
    (hb : b ∈ (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fixedBonds) :
    (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w)
        (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm) b.1 b.2 =
      (V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm) b.1 b.2 := by
  have hlayer := (hX.stageSeq hL (m + 1)).mem_layerBonds_of_mem_fixedBonds (hm.trans_le ℓ.ord_le)
    (hS.fits hS.eMc_le_eM (by norm_num) (hX.stageSeq hL (m + 1))).two_mul_L_le
    ((hX.isPartOfStep_stageSeq hL hm).fixedBonds_subset hb)
  rw [GField.cast_apply_eq, GField.cast_apply_eq, stageLocalData_of_mem _ _ _ _ hlayer,
    stageNewData_of_ne (Nat.lt_succ_self _).ne]

variable (K hr hG) in
/-- **`c` is a number of `lem:stage-coordinates`(i)** for the numbers `K` of `thm:minimiser` (Core):
in the setting of `thm:minimiser` (`HistoryTests.MinimiserSetting`) with the mean transports, for
every small and old component `X` of a label, every stage `m` and all data `V`, the reference fields
`V^ref_W` (`IsSmallOld.stageReference`) on the set of the `W` for which the data of
`U^{(m+1)}_{n,X}` are regular with the constant `c` satisfy the hypotheses of
`thm:fluctuation-coordinates` (`IsReferenceFamily`), with the sets `𝖼(D_j)`, `𝖻(D_j)` and the fixed
field `V_j`.  Numbers `c > 0` with this property exist (`exists_isStageReferenceConstant`), and for
`2 a_⋆ ≤ c` the family is a reference family on `𝒲 = {W | φ_m ≠ 0}`
(`IsStageReferenceConstant.isReferenceFamily`). -/
def IsStageReferenceConstant (c : ℝ) : Prop :=
  ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ}
      (hm : P.oldOrder n + m < n) (V : Data G C.toScales),
      IsReferenceFamily 𝔫.cubeTest.hr
        (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
        ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))
        (hX.stageRegularSet hL 𝔫 m hm V c) (hX.stageReference hL 𝔫 m hm V)

/-- A smaller number is a number of `lem:stage-coordinates`(i) as well. -/
theorem IsStageReferenceConstant.mono (h : K.IsStageReferenceConstant hr hG c) (hc : c' ≤ c) :
    K.IsStageReferenceConstant hr hG c' := fun 𝔫 hS h𝔱 _ _ _ _ hX hL _ hm V ↦
  (h 𝔫 hS h𝔱 hX hL hm V).mono (hX.measurableSet_stageRegularSet hL 𝔫 _)
    fun _ hw ↦ IsRegularData.mono hw hc

/-- **`lem:stage-coordinates`(i)** (Core): for `2 a_⋆ ≤ c`, the sets `𝖼(D_j)`, `𝖻(D_j)`, the fixed
field `V_j`, the set `𝒲 = {W | φ_m ≠ 0}` and the reference fields `V^ref_W` satisfy the hypotheses
of `thm:fluctuation-coordinates`; moreover `𝖻'^* = D*_j` (`Label.starBonds_stageCoordinateSets`). -/
theorem IsStageReferenceConstant.isReferenceFamily (hc : K.IsStageReferenceConstant hr hG c)
    {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    (hP : 2 * P.aStar ≤ c) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ}
    (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    IsReferenceFamily 𝔫.cubeTest.hr
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))
      (hX.stageFactorSet hL 𝔫 m hm V) (hX.stageReference hL 𝔫 m hm V) :=
  (hc.mono hP 𝔫 hS h𝔱 hX hL hm V).mono (hX.measurableSet_stageFactorSet hL 𝔫)
    (hX.stageFactorSet_subset hL 𝔫)

variable (K hr hG) in
/-- **The hypotheses of `thm:fluctuation-coordinates` hold at every stage** (Core,
`lem:stage-coordinates`(i)): for a connected `G`, at numbers `K` of `thm:minimiser`, there is a
number `c > 0`, depending on `K` only, with the property `IsStageReferenceConstant`.  The stage is a
part of a step of the order `j` of the `(m+1)`-th sequence localised to `X`
(`IsSmallOld.isPartOfStep_stageLocalSeq`), for which `X` is a support
(`HistoryTests.MinimiserSetting.stageSupport`), and the data of `U^{(m+1)}_{n,X}` depend
continuously on `W` up to the scale `n`, above which they are not read
(`MinimiserConstants.exists_isReferenceFamily_evaluationReference`). -/
theorem exists_isStageReferenceConstant [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), K.IsStageReferenceConstant hr hG c := by
  obtain ⟨c, hc, hfam⟩ := K.exists_isReferenceFamily_evaluationReference hr hG
  refine ⟨c, hc, fun {eMc C} 𝔫 hS h𝔱 {n ℓ P X} hX hL {m} hm V ↦ ?_⟩
  have hpart := hX.isPartOfStep_stageSeq hL hm
  rw [show hX.stageReference hL 𝔫 m hm V = _ from funext fun w ↦
    hX.stageReference_eq_evaluationReference hL 𝔫
      (hS.minimiserHyp_stageLocalSeq hX hL (m + 1)).toMinimiserUniquenessHyp w]
  refine hfam 𝔫.toHistoryTests hS h𝔱 hS.eMc_eq.ge (hX.stageLocalSeq hL 𝔫 (m + 1))
    (hS.stageSupport hX hL (m + 1)) (hm.trans_le ℓ.ord_le) hm
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (hX.isPartOfStep_stageLocalSeq hL 𝔫 hm)
    (hX.measurableSet_stageRegularSet hL 𝔫 c)
    (fun i hi ↦ (hX.continuous_stageLocalData_stageNewData hL 𝔫 V hi).continuousOn)
    (fun _ hw ↦ hw) (fun w _ b hb ↦
      stageLocalData_stageNewData_apply_of_mem_fixedBonds hS hX hL hm V w hb) fun w _ b ↦ ?_
  · rw [stageLocalData_of_mem _ _ _ _ (hpart.coarse_subset b.2), stageNewData_succ,
      GField.glue_of_mem b.2]

variable (K hr hG) in
/-- **The loops of the reference fields of the stages are small for small `a_⋆`** (Core, the proof
of `lem:stage-coordinates`(ii), and the condition of `lem:central-bond`): at numbers `K` of
`thm:minimiser`, for every `ρ > 0` there is a number `c > 0`, depending on `K` and `ρ` only, such
that at every stage, if the data of `U^{(m+1)}_{n,X}` with `W` on `𝖼(D_j)` are regular with the
constant `c`, the loops of the bonds of `𝖼(D_j)` for `V^ref_W` are within `ρ` of `1`
(`exists_avgLoopsAt_evaluationReference`).  The data are regular with the constant `2 a_⋆` where
`φ_m ≠ 0`. -/
theorem exists_avgLoopsAt_stageReference {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ}
        (hm : P.oldOrder n + m < n) (V : Data G C.toScales),
        ∀ w ∈ hX.stageRegularSet hL 𝔫 m hm V c,
          ∀ c' ∈ (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse,
            (hX.stageReference hL 𝔫 m hm V w).toConfig.AvgLoopsAt ρ C.L c'.1 c'.2 := by
  obtain ⟨c, hc, h⟩ := K.exists_avgLoopsAt_evaluationReference hr hG hρ
  refine ⟨c, hc, fun {eMc C} 𝔫 hS {n ℓ P X} hX hL {m} hm V w hw c' hc' ↦ ?_⟩
  rw [hX.stageReference_eq_evaluationReference hL 𝔫
    (hS.minimiserHyp_stageLocalSeq hX hL (m + 1)).toMinimiserUniquenessHyp w]
  exact h 𝔫.toHistoryTests hS hS.eMc_eq.ge (hX.stageLocalSeq hL 𝔫 (m + 1))
    (hS.stageSupport hX hL (m + 1)) (hm.trans_le ℓ.ord_le) (hX.isPartOfStep_stageLocalSeq hL 𝔫 hm)
    hw (fun b hb ↦ stageLocalData_stageNewData_apply_of_mem_fixedBonds hS hX hL hm V w hb) c' hc'

end MinimiserConstants

end WilsonLoop

end CoreLean
