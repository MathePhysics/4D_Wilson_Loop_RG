module

public import CoreLean.WilsonLoop.Core.OperationFactors

/-!
# The support of the products of the operation

Where a product of the operation (Core, `def:r-operation`(i), `eq:operation-factors`) does not
vanish, none of its factors does: `Π^Θ_X ≠ 0` gives `φ_Λ ≠ 0`, and at every stage `φ_m ≠ 0` and
`χ'_j ≠ 0`, at the data of the stages.  In this form the hypothesis is used by
`lem:stage-coordinates`, `prop:last-tests` and `lem:label-data-background`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFactor_ne_zero_of_operationProduct_ne_zero`,
  `.stageFactor_ne_zero_of_operationProduct_ne_zero`,
  `.stageFunction_ne_zero_of_operationProduct_ne_zero`: `φ_Λ ≠ 0`, `φ_m ≠ 0` and `F_m ≠ 0`, for the
  product with functions `F_m` of the stages.
* `.stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero` (same namespace): `χ'_j ≠ 0` where
  `Π^Θ_X ≠ 0`.
* `.isRegularData_stageData_succ_of_stageFactor_ne_zero` (same namespace): where `φ_m ≠ 0`, the data
  of the next stage are regular with the constant `2a_⋆`.

## References

* Core, `def:r-operation`(i), `eq:operation-factors`, `eq:stage-factors`,
  `def:preparatory-tests`(i), (iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {V : Data G C.toScales} {A : (j : ℕ) → Form1 N (C.cellNum j)}

section Product

variable {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
  Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}

/-- Where a product of the operation does not vanish, `φ_Λ ≠ 0` at the data `V^{(N)}`. -/
theorem boxFactor_ne_zero_of_operationProduct_ne_zero
    (h : hX.operationProduct hL 𝔫 F R s V A ≠ 0) :
    hX.boxFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) ≠ 0 :=
  right_ne_zero_of_mul h

/-- Where a product of the operation does not vanish, the factor of every stage does not. -/
theorem stageFactor_mul_ne_zero_of_operationProduct_ne_zero
    (h : hX.operationProduct hL 𝔫 F R s V A ≠ 0) {m : ℕ} (hm : P.oldOrder n + m < n) :
    hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) *
      F m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m)) ≠ 0 := by
  have hN := hX.isActive.depth_lt.le
  exact prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    ⟨m, by unfold OperationParams.oldOrder at hm; omega⟩ (mem_univ _)

/-- Where a product of the operation does not vanish, `φ_m ≠ 0` at the data `V^{(m)}`. -/
theorem stageFactor_ne_zero_of_operationProduct_ne_zero
    (h : hX.operationProduct hL 𝔫 F R s V A ≠ 0) {m : ℕ} (hm : P.oldOrder n + m < n) :
    hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 :=
  left_ne_zero_of_mul (stageFactor_mul_ne_zero_of_operationProduct_ne_zero h hm)

/-- Where a product of the operation does not vanish, the function `F_m` of the stage does not, at
the data `V^{(m)}` and the outer variable `A_{h+m}`. -/
theorem stageFunction_ne_zero_of_operationProduct_ne_zero
    (h : hX.operationProduct hL 𝔫 F R s V A ≠ 0) {m : ℕ} (hm : P.oldOrder n + m < n) :
    F m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m)) ≠ 0 :=
  right_ne_zero_of_mul (stageFactor_mul_ne_zero_of_operationProduct_ne_zero h hm)

end Product

/-- **`χ'_j ≠ 0` where `Π^Θ_X ≠ 0`** (Core, `eq:operation-factors`, `eq:stage-factors`), at the data
`V^{(m)}`, `j = h + m`: `χ'_j` is a factor of `𝗀_j ψ_j`. -/
theorem stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero
    (h : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0) {m : ℕ} (hm : P.oldOrder n + m < n) :
    hX.stageDeviationTest hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul
    (stageFunction_ne_zero_of_operationProduct_ne_zero h hm)))

/-- **Where `φ_m ≠ 0` the data of the next stage are regular with the constant `2a_⋆`** (Core,
`eq:stage-factors`): `𝟏^{(m+1)}_X` is a factor of `φ_m`, a function of `V^{(m+1)}`. -/
theorem isRegularData_stageData_succ_of_stageFactor_ne_zero {m : ℕ} {hm : P.oldOrder n + m < n}
    (h : hX.stageFactor hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V (m + 1))) (2 * P.aStar) := by
  classical
  rw [stageData_succ hm]
  exact (ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1

end CoreLean.WilsonLoop.Label.IsSmallOld
