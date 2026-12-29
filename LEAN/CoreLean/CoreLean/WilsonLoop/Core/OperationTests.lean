module

public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.LastTests
public import CoreLean.WilsonLoop.Core.StageCoordinateField

/-!
# The factors of the stages in the coordinates — `lem:operation-tests`

`lem:operation-tests` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) is about the operation of a
small and old component `X`.  At the fields at which the tests `χ_{n,Λ}(V_n)`, `χ_n` on the cubes of
`𝗌_n` in `X ∩ Ω_n^{∼4}`, `χ'(B')`, `χ_{h,1/2}(F)`, `χ'^{(j)}(B_j)` and `χ^{(j)}_cpl(A'_j)` do not
vanish, the configurations of the box and of the stages are defined, and all other functions of the
factor `Π^Θ_X` equal one, so that `Π^Θ_X` is the product `eq:operation-tests`.

This file has the hypotheses and the conclusions of the lemma, and the part of its proof after the
regularity of the data of the stages.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.OperationTestsHold`: the hypotheses on the fields.
* `CoreLean.WilsonLoop.Label.IsSmallOld.OperationFactorsEqOne`: the conclusions.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.OperationTestsHold.operationFactorsEqOne`: the conclusions,
  given the regularity of the data of the stages, `prop:last-tests` and `prop:preparatory-tests`.

## Implementation notes

* **The coordinates.**  The Core substitutes the variables `B'`, `B_j` into the fields.  Here the
  data `V` of the label are given.  `B'` is read off `V^{(N)}` by the function `χ'` of
  `def:box-fluctuation`, which has its own gauge, and `B_j` is any function which is a coordinate of
  `V^{(m)}_j` (`Label.IsSmallOld.IsStageCoordinate`).  This relation assumes no test of a stage, as
  the coordinates `g_jB_j` of `stageScaledCoordinate` would: they are defined at all data, but are
  coordinates of the field only where tests of the stage hold, which the lemma has to prove.
* **`U^r_0`.**  That the configuration of the box is defined is a conclusion.  Where it is not, `χ'`
  and `χ_{h,1/2}` are formed with a default value, so that the hypothesis does not assume it.

## References

* Core, `lem:operation-tests`, `eq:operation-tests`, `def:preparatory-tests`, `def:cascade`,
  `def:box-fluctuation`, `def:operation-coordinates`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The hypotheses of `lem:operation-tests` on the fields** (Core): the data `V` of the label have
the coordinates `B = (g_jB_j)_j` at the stages, and at `V`, `B` and the outer variables
`A = (A'_j)_j` the listed test functions do not vanish.  `R` is the signed permutation of the
coordinates of the box, and `s` the smallness in its background.

The first field contains the tests `χ_{n,Λ}` and `χ_n`. -/
structure OperationTestsHold (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) : Prop where
  /-- `χ_{n,Λ}(V_n) ≠ 0` and `χ_n ≠ 0` on the cubes of `𝗌_n` in `X ∩ Ω_n^{∼4}`, for the field
  `V^{(N)}_n`. -/
  isBoxTested : ℓ.IsBoxTested P X 𝔫
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n)
  /-- `χ'(B') ≠ 0`: `B'` is the logarithm of `V^{(N)}` relative to `V_0`, the averages of
  `(U^r_0)^{u₀}`, on `𝐁_0`, in the gauge of `def:box-fluctuation`(iv). -/
  boxFluctuationTest_ne_zero : hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n))
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) ≠ 0
  /-- `χ_{h,1/2}(F) ≠ 0`. -/
  boxHalfFactor_ne_zero : ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n))
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) ≠ 0
  /-- `B_j` are coordinates of `V^{(m)}_j`. -/
  isStageCoordinate : ∀ m hm, hX.IsStageCoordinate hL 𝔫 m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (B m hm)
  /-- `χ'^{(j)}(B_j) ≠ 0`: `g_j‖B_j‖_∞ < δ'_j`. -/
  norm_coord_lt : ∀ m hm, ‖B.toForms m hm‖ < P.δ' (P.oldOrder n + m)
  /-- `χ^{(j)}_cpl(A'_j) ≠ 0`. -/
  stageOuterTest_ne_zero : ∀ m hm, ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm
    (A (P.oldOrder n + m)) ≠ 0

/-- **The conclusions of `lem:operation-tests`** (Core) at the data `V` of the label and the outer
variables `A'`: the configurations of the box and of all stages are defined, the latter for data
regular with `2a_⋆`, the functions of the stages other than `χ_{n,Λ}`, `χ'`, `χ_{h,1/2}` and
`χ^{(j)}_cpl` equal one, and `Π^Θ_X` is the product `eq:operation-tests`.  `T j` is the number
`δ̄_j` of the cascade. -/
structure OperationFactorsEqOne [NeZero N] (T : ℕ → ℝ) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A' : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) :
    Prop where
  /-- `U^r_0` is defined. -/
  isBoxDefinedAt : ℓ.IsBoxDefinedAt P X 𝔫 R s
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n)
  /-- The data of `U^{(m)}_{n,X}` are regular with the constant `2a_⋆` for `m ≤ N`. -/
  isRegularData : ∀ m ≤ P.depth, IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
    ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) (2 * P.aStar)
  /-- `U^{(m)}_{n,X}` is defined for `m ≤ N`. -/
  isStageRegular : ∀ m ≤ P.depth, hX.IsStageRegular hL 𝔫 m
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)
  /-- `χ^{(m)}_X = 1` for `m ≤ N`. -/
  cascadeFunction_eq_one : ∀ m ≤ P.depth, hX.cascadeFunction hL 𝔫 m
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1
  /-- `𝟏^{(m+1)}_X = 1`. -/
  stageRegularIndicator_eq_one : ∀ m hm, hX.stageRegularIndicator hL 𝔫 m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1
  /-- `χ'_j = 1`. -/
  stageDeviationTest_eq_one : ∀ m hm, hX.stageDeviationTest hL 𝔫 m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1
  /-- `χ'^{(j)} = 1`, where the function of the stage reads its coordinates from `V^{(m)}`.  In
  `def:component-measure` the factor is the indicator of `‖B_j‖ < δ'_j` for the variable `B_j` of
  the integral.  Both readings equal one at the fields of the lemma, where `B_j` are the coordinates
  of `V^{(m)}_j` and satisfy this bound (`OperationTestsHold`). -/
  stageCoordinateTest_eq_one : ∀ m hm, hX.stageCoordinateTest hL 𝔫 m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1
  /-- The characteristic function `χ_Ax(𝖯_j, V^{(m)}_j)` of `𝗀_j` equals one. -/
  axialCutoff_eq_one : ∀ m (hm : P.oldOrder n + m < n),
    𝔫.𝔱.axialCutoff (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal
      (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm)
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)) = 1
  /-- The factors of the label named in `prop:preparatory` equal one. -/
  earlierTestsPass : ∀ m hm, hX.EarlierTestsPass hL 𝔫 (T (P.oldOrder n + m)) m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A' (P.oldOrder n + m))
  /-- `eq:operation-tests`. -/
  operationGaugeProduct_eq : hX.operationGaugeProduct hL 𝔫 R s V (fun j μ y ↦ val (A' j (μ, y))) =
    ℓ.boxTestFactorAt P X 𝔫 (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) *
      hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n))
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) *
      ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n))
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) *
      (∏ m : Fin P.depth, hX.stageCoordinateTest hL 𝔫 m (hX.isActive.oldOrder_add_lt m.2)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) *
        ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)
          fun μ y ↦ val (A' (P.oldOrder n + m) (μ, y))) *
      ∏ m : Fin P.depth, ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m)
          (hX.isActive.oldOrder_add_lt m.2) *
        Real.exp (-(1 / 𝔫.g (P.oldOrder n + m) ^ 2) * 𝔫.𝔱.gaugeFixingFunction (P.oldOrder n + m)
          ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le)
          (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m)
            (hX.isActive.oldOrder_add_lt m.2))
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)))

/-! ### The factors, given the regularity of the data -/

namespace OperationTestsHold

variable {hX hL 𝔫} {R : SignedPerm (Fin 4)} {s : ℝ} {V : Data G C.toScales}
  {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {A : (j : ℕ) → Form1 N (C.cellNum j)}

/-- **The factor `φ_Λ = χ_{n,Λ}χ'χ_{h,1/2}` of the box does not vanish**, where `U^r_0` is
defined. -/
theorem boxFactor_ne_zero (h : hX.OperationTestsHold hL 𝔫 R s V B A)
    (hdef : ℓ.IsBoxDefinedAt P X 𝔫 R s
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n)) :
    hX.boxFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) ≠ 0 :=
  boxFactor_ne_zero_iff.2 ⟨h.isBoxTested.boxTestFactorAt_ne_zero, hdef,
    (hX.boxFluctuationTest_eq_zero_or_eq_one hL _ _ _).resolve_left h.boxFluctuationTest_ne_zero,
    h.boxHalfFactor_ne_zero⟩

/-- The coordinates of a stage are smaller than `δ'_j` at every bond. -/
theorem norm_val_lt [NeZero N] (h : hX.OperationTestsHold hL 𝔫 R s V B A) (m : ℕ)
    (hm : P.oldOrder n + m < n) (b) : ‖val (B m hm b)‖ < P.δ' (P.oldOrder n + m) := by
  have h3 : 3 ≤ C.cellNum (P.oldOrder n + m + 1) := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
  have : NeZero (C.L * C.cellNum (P.oldOrder n + m + 1)) :=
    ⟨mul_ne_zero C.L_pos.ne' (by omega)⟩
  exact (norm_val_le_norm_lieForm (B m hm) b).trans_lt (h.norm_coord_lt m hm)

/-- **The factors of the stages, given the regularity of the data** (Core, the proof of
`lem:operation-tests`, "The last stage", "From `m + 1` to `m`", "The product"): let the tests of
`OperationTestsHold` not vanish, let the data of all `U^{(m)}_{n,X}` be regular with the constant
`2a_⋆ ≤ a₁`, let `χ^{(N)}_X = 1` (`prop:last-tests`), and let the conclusions of
`prop:preparatory-tests` hold at a stage where the factors in its hypotheses do not vanish.  Then
the conclusions of the lemma hold. -/
theorem operationFactorsEqOne [NeZero N] {T : ℕ → ℝ}
    {A' : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG}
    (h : hX.OperationTestsHold hL 𝔫 R s V B fun j μ y ↦ val (A' j (μ, y))) (hκ : 0 < 𝔫.κs)
    (ha : 2 * P.aStar ≤ 𝔫.cubeTest.a₁v)
    (hδ : ∀ m, P.oldOrder n + m < n → P.δ' (P.oldOrder n + m) ≤ Real.log 2)
    (hdef : ℓ.IsBoxDefinedAt P X 𝔫 R s
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n))
    (hreg : ∀ m, P.oldOrder n + m ≤ n →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
        (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m))
          (2 * P.aStar))
    (hlast : hX.cascadeFunction hL 𝔫 P.depth
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) = 1)
    (hpass : ∀ m hm, hX.stageFactor hL 𝔫 m hm
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 →
      hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 →
      ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm
        (fun μ y ↦ val (A' (P.oldOrder n + m) (μ, y))) ≠ 0 →
      hX.EarlierTestsPass hL 𝔫 (T (P.oldOrder n + m)) m hm
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A' (P.oldOrder n + m))) :
    hX.OperationFactorsEqOne hL 𝔫 T R s V A' := by
  classical
  have hlt := hX.isActive.depth_lt
  have hnN {m : ℕ} : P.oldOrder n + m < n ↔ m < P.depth := by
    unfold OperationParams.oldOrder
    omega
  have hle {m : ℕ} (hm : m ≤ P.depth) : P.oldOrder n + m ≤ n := by
    unfold OperationParams.oldOrder
    omega
  have hind (m) (hm : P.oldOrder n + m < n) : hX.stageRegularIndicator hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1 := by
    refine ite_eq_left ?_
    rw [← stageData_succ hm]
    exact hreg (m + 1) hm
  have hreg' (m) (hm : P.oldOrder n + m < n) : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) := by
    rw [← stageData_succ hm]
    exact (hreg (m + 1) hm).mono ha
  have hdev (m) (hm : P.oldOrder n + m < n) : hX.stageDeviationTest hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1 :=
    (h.isStageCoordinate m hm).stageDeviationTest_eq_one hκ (hreg' m hm) fun b ↦
      (h.norm_val_lt m hm b).le.trans (by linarith [P.δ'_pos (P.oldOrder n + m)])
  have hcoord (m) (hm : P.oldOrder n + m < n) : hX.stageCoordinateTest hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1 :=
    (h.isStageCoordinate m hm).stageCoordinateTest_eq_one hκ (hreg' m hm) (hδ m hm)
      (h.norm_val_lt m hm)
  -- the step from `m + 1` to `m` of the cascade
  have hstep (m) (hm : P.oldOrder n + m < n) (hc : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V (m + 1)) = 1) :
      hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1 := by
    rw [stageFactor, hind m hm, ← stageData_succ hm, hc, one_mul]
  have hall (m) (hm : P.oldOrder n + m < n) (hc : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V (m + 1)) = 1) :=
    hpass m hm ((hstep m hm hc).trans_ne one_ne_zero) ((hdev m hm).trans_ne one_ne_zero)
      (h.stageOuterTest_ne_zero m hm)
  have hcasc (m) (hm : m ≤ P.depth) : hX.cascadeFunction hL 𝔫 m
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) = 1 := by
    induction hm using Nat.decreasingInduction with
    | self => exact hlast
    | of_succ m hm ih => exact (hall m (hnN.2 hm) ih).cascadeFunction_eq_one
  have hearly (m) (hm : P.oldOrder n + m < n) := hall m hm (hcasc (m + 1) (hnN.1 hm))
  have hAx (m) (hm : P.oldOrder n + m < n) :
      𝔫.𝔱.axialCutoff (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal
        (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm)
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)) = 1 := by
    have h₁ := 𝔫.𝔱.axialCutoff_ne_zero_iff.1 ((hearly m hm).axialCutoff_eq_one.trans_ne one_ne_zero)
    exact 𝔫.𝔱.axialCutoff_eq_one _ _ fun z hz ↦ h₁ z <|
      Scales.offCentrePoints_mono (CubeGrid.pointsIn_mono inter_subset_left) hz
  exact {
    isBoxDefinedAt := hdef
    isRegularData := fun m hm ↦ hreg m (hle hm)
    isStageRegular := fun m hm ↦ (hreg m (hle hm)).mono ha
    cascadeFunction_eq_one := hcasc
    stageRegularIndicator_eq_one := hind
    stageDeviationTest_eq_one := hdev
    stageCoordinateTest_eq_one := hcoord
    axialCutoff_eq_one := hAx
    earlierTestsPass := hearly
    operationGaugeProduct_eq := by
      have h0 : hX.cascadeFunction hL 𝔫 0 V = 1 := hcasc 0 (Nat.zero_le _)
      have hw (m) (hm : P.oldOrder n + m < n) :
          hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) *
            hX.stageWeight hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)
              (fun μ y ↦ val (A' (P.oldOrder n + m) (μ, y))) =
          hX.stageCoordinateTest hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) *
              ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm
                (fun μ y ↦ val (A' (P.oldOrder n + m) (μ, y))) *
            (ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) hm *
              Real.exp (-(1 / 𝔫.g (P.oldOrder n + m) ^ 2) *
                𝔫.𝔱.gaugeFixingFunction (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
                  (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm)
                  (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)))) := by
        rw [hstep m hm (hcasc (m + 1) (hnN.1 hm)), one_mul, stageWeight, stageGaugeFixing,
          TransportRule.gaugeFixingWeight, hAx m hm, one_mul, stageTestFactor, hdev m hm, one_mul,
          stageGaugeFixingBound]
        ring
      rw [operationGaugeProduct, operationProduct, h0, one_mul, boxFactor_of_isBoxDefinedAt hdef,
        prod_congr rfl fun (m : Fin P.depth) _ ↦ hw m (hX.isActive.oldOrder_add_lt m.2),
        prod_mul_distrib, mul_comm, ← mul_assoc, ← mul_assoc] }

end OperationTestsHold

end Label.IsSmallOld

end CoreLean.WilsonLoop
