module

public import CoreLean.WilsonLoop.Core.BoxGauge
public import CoreLean.WilsonLoop.Core.BoxLastTest

/-!
# The reference data of the box and the factors of the operation

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-density`)
multiplies the density, in a small and old component `X` of its label, by a product of the
functions of the stages and of the box.  This file defines the reference data `V_0` of the box,
`def:box-fluctuation`(i), the factor of the box `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}`, and the products
`Π^Θ_X`, `P_X` and `Π_X` of `eq:operation-factors`.  The last test `χ_{h,1/2}` is in
`Core/BoxLastTest.lean`.

## The definitions of the Core

* `def:box-fluctuation`(i): `U^♮_0 := (U^r_0)^{u₀}` is the transform of `U^r_0` by the gauge
  transformation `u₀` of `prop:box-background`(iv), continued by `id` to the points outside `Λ_X`,
  and `V_0(c) := M^i(U^♮_0)(c)` on the bonds `c` of the layer `i` in `𝐁₀`.
* `def:r-operation`(i), `eq:operation-factors`: with `φ_Λ := χ_{n,Λ} χ' χ_{h,1/2}`, each function
  being zero where a field or a configuration which enters it is not defined,
  `Π^Θ_X := χ^{(0)}_X ∏_{m<N} φ_m 𝗀_{h+m} ψ_{h+m} · φ_Λ`,
  `P_X := χ^{(0)}_X ∏_{m<N} φ_m θ̄_{h+m} · φ_Λ`, and `Π_X` is `Π^Θ_X` without the factors `𝗀`.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxGaugeAt`, `.boxReferenceField`, `.boxReferenceData`: `u₀`, `U^♮_0`
  and its averages of all orders for the box of `X`.
* `CoreLean.WilsonLoop.Label.stageGaugeFixingBound`: the bound `z_j^{-(L⁴-1)#𝖯_j}` of `𝗀_j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFactor`: `φ_Λ`;
  `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationFactor`: its factor `χ' χ_{h,1/2}`
  (`boxFactor_eq_mul_boxFluctuationFactor`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.operationProduct`: the product
  `χ^{(0)}_X ∏_{m<N} φ_m F_m · φ_Λ` for a family `F` of functions of the stages, and its instances
  `.operationGaugeProduct`, `.operationAverageProduct`, `.operationTestProduct`: `Π^Θ_X`, `P_X` and
  `Π_X`.

## Main results

* `boxFactor_mem_Icc`, `operationProduct_mem_Icc`,
  `operationAverageProduct_mem_Icc`, `operationTestProduct_mem_Icc`,
  `operationGaugeProduct_nonneg`: the values; `operationProduct_le`, `stageGaugeFixing_le`,
  `stageWeight_le`, `operationGaugeProduct_le`: the bounds, `𝗀_j ≤ z_j^{-(L⁴-1)#𝖯_j}`.
* `operationProduct_eq_mul`: a product of the operation splits off the function of one stage.
* `boxFactor_of_not_isBoxDefinedAt`, `boxFactor_ne_zero_iff`: the zero convention of
  `def:r-operation`(i) and the support of `φ_Λ`.
* `boxFluctuationTest_boxReferenceData`: `χ'` at the averages of `U^♮_0 = (U^r_0)^{u₀}` is `χ'` at
  the averages of `U^r_0`.
* `measurable_boxReferenceData`, `measurable_boxFactor`, `measurable_operationProduct`: Borel
  functions, under the continuity of `U_{n,X}` (`IsFreeMinimiserContinuous`, for `χ_{n,Λ}`) and the
  measurability of `U^r_0` (`IsBoxMinimiserMeasurable`), bundled in `IsBoxMeasurable`.

## Implementation notes

* **Undefined configurations.**  `φ_Λ = 0` where `U^r_0` is not defined (`IsBoxDefinedAt`: the
  background `V^r_Λ` exists and `U_{n,X}` is defined at it).
* **The reference data** are defined for all fields.  `U^r_0` is continued by `1` off the bonds of
  `X`, and `u₀` is `CubeTestParams.boxGauge`, which is the Core's `u₀` at the data of
  `prop:box-background`(iv) (`HasSupportMovedMinimiser.exists_isBoxGaugeAt`).  `χ'` does not depend
  on `u₀` (`boxFluctuationTest_boxReferenceData`), but `χ_{h,1/2}` does.
* **The isometry `r`** which forms `T^r_0` and `U^r_0` is a parameter, a signed permutation
  `R` of the axes; so is the number `s` of the critical set of `U^r_0` (`c₉ M⁻¹⁰` in
  `IsBoxGeneralConstants`).
* **The stages** are functions of the data `V^{(m)} = stageData V m`; the outer variables are a
  family `A` of forms, `A_j` on the bonds of `T^{(j)}`.  `φ_Λ` is a function of `V^{(N)}`, whose
  field of the scale `n` is `V_n`.  `ε_n` enters `χ_{n,Λ}` as the real number `(ε_n).toReal`.

## References

* Core, `def:box-fluctuation`(i), `prop:box-background`(iv), `def:r-operation`(i),
  `eq:operation-factors`, `eq:preparatory-gauge`, `def:box-background`, `eq:stage-factors`,
  `lem:r-decomposition`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The reference data of the box -/

section Box

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

open Classical in
/-- **The gauge transformation `u₀` of the box of `X`** (Core, `prop:box-background`(iv)) as a
function of a field `F`, a continuation of `U^r_0`: `CubeTestParams.boxGauge` for the box
`Λ = Λ_X`.  The matrices of size `N = 0`, for which `boxGauge` is not formed, have the value `1`, so
that the factors of the operation are defined without a hypothesis on `N`. -/
def boxGaugeAt (F : GField G C.size) : GaugeTransform G.carrier C.size :=
  if h : NeZero N then
    haveI := h
    𝔫.cubeTest.boxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) F
  else 1

/-- **The reference field `U^♮_0 = (U^r_0)^{u₀}` of the box of `X`** (Core,
`def:box-fluctuation`(i)), at the field `V_n`: the transform of `U^r_0`, continued by `1` off the
bonds of `X`, by `u₀` (`boxGaugeAt`), for the isometry `r` the signed permutation `R` of the axes
and the number `s` of the critical set. -/
def boxReferenceField (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    GField G C.size :=
  ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1).gauge
    ⇑(ℓ.boxGaugeAt P X 𝔫 ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1))

/-- **The reference data `V_0` of the box** (Core, `def:box-fluctuation`(i)): the averages of all
orders of the reference field `U^♮_0 = (U^r_0)^{u₀}` (`boxReferenceField`); a function of the field
`V_n`. -/
def boxReferenceData (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    Data G C.toScales :=
  Data.averages 𝔫.cubeTest.hr (ℓ.boxReferenceField P X 𝔫 R s V)

variable {P X 𝔫} {F F' : GField G C.size}

theorem boxGaugeAt_eq [h : NeZero N] : ℓ.boxGaugeAt P X 𝔫 F =
    𝔫.cubeTest.boxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) F :=
  dite_eq_left h

/-- `u₀` is `1` off `Λ_X`. -/
theorem boxGaugeAt_eq_one_of_notMem {x : Site C.size}
    (hx : x ∉ ℓ.treatedBox P.toOperationParams X) : ℓ.boxGaugeAt P X 𝔫 F x = 1 := by
  by_cases h : NeZero N
  · rw [boxGaugeAt_eq]
    exact CubeTestParams.boxGauge_eq_one_of_notMem hx
  · rw [boxGaugeAt, dite_eq_right h, GaugeTransform.one_apply]

/-- **`u₀` reads the field in `Λ_X` only**: so it is a function of `U^r_0`, whatever the
continuation to the torus. -/
theorem boxGaugeAt_congr (hΛ : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X))
    (h : EqOnBondsIn (ℓ.treatedBox P.toOperationParams X) F F') :
    ℓ.boxGaugeAt P X 𝔫 F = ℓ.boxGaugeAt P X 𝔫 F' := by
  by_cases hN : NeZero N
  · rw [boxGaugeAt_eq, boxGaugeAt_eq]
    exact CubeTestParams.boxGauge_congr hΛ h
  · rw [boxGaugeAt, boxGaugeAt, dite_eq_right hN, dite_eq_right hN]

/-- **`u₀` is a Borel function of the field.** -/
@[fun_prop]
theorem measurable_boxGaugeAt : Measurable (ℓ.boxGaugeAt P X 𝔫) := by
  by_cases hN : NeZero N
  · rw [show ℓ.boxGaugeAt P X 𝔫 = _ from funext fun F ↦ ℓ.boxGaugeAt_eq]
    exact CubeTestParams.measurable_boxGauge
  · rw [show ℓ.boxGaugeAt P X 𝔫 = _ from funext fun F ↦ dite_eq_right hN]
    exact measurable_const

/-- **`u₀` is a Borel function of the field `V_n`** where `U^r_0` is (implicit in the Core,
`def:box-fluctuation`).  The form `𝔸_0` enters `u₀` only by the transformation of its gauged move,
which is a Borel function of the averages (`DomainSeq.measurable_backgroundGauge`). -/
theorem measurable_boxGaugeAt_boxMinimiserAt {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMinimiserMeasurableAt P X 𝔫 R s) :
    Measurable fun V ↦ ℓ.boxGaugeAt P X 𝔫 ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1) :=
  ℓ.measurable_boxGaugeAt.comp
    ((SupportField.continuous_extend 1).measurable.comp H.measurable_boxMinimiser)

/-- **The reference field of the box is a Borel function of the field `V_n`** where `U^r_0` is. -/
theorem measurable_boxReferenceField {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMinimiserMeasurableAt P X 𝔫 R s) :
    Measurable (ℓ.boxReferenceField P X 𝔫 R s) :=
  (ℓ.measurable_boxGaugeAt_boxMinimiserAt H).smul
    ((SupportField.continuous_extend 1).measurable.comp H.measurable_boxMinimiser)

/-- The reference data of the box are a Borel function of the field `V_n` where `U^r_0` is. -/
theorem measurable_boxReferenceData {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMinimiserMeasurableAt P X 𝔫 R s) :
    Measurable (ℓ.boxReferenceData P X 𝔫 R s) :=
  (Data.measurable_averages _).comp (ℓ.measurable_boxReferenceField H)

end Box

/-! ### The bound of the gauge fixing -/

section GaugeFixingBound

variable (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The bound `z_j^{-(L⁴-1)#𝖯_j}` of the gauge fixing of a stage** (Core,
`eq:preparatory-gauge`): the normalisation of `𝗀_j`, with `z_j = z(g_j, ε_j)`. -/
def stageGaugeFixingBound (j : ℕ) (hj : j < n) : ℝ :=
  (gaugeNormalisation G (𝔫.g j) (𝔫.ε j).toReal ^
    ((C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P X j hj)))⁻¹

variable {ℓ P X 𝔫}

theorem stageGaugeFixingBound_nonneg (j : ℕ) (hj : j < n) :
    0 ≤ ℓ.stageGaugeFixingBound P X 𝔫 j hj :=
  inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G _ _) _)

/-- **`𝗀_j ≤ z_j^{-(L⁴-1)#𝖯_j}`**: the other factors of `𝗀_j` are at most one. -/
theorem stageGaugeFixing_le (j : ℕ) (hj : j < n) (W : Data G C.toScales) :
    ℓ.stageGaugeFixing P X 𝔫 j hj W ≤ ℓ.stageGaugeFixingBound P X 𝔫 j hj :=
  TransportRule.gaugeFixingWeight_le ..

end GaugeFixingBound

namespace IsSmallOld

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **`χ'` does not depend on the gauge transformation `u₀` of `prop:box-background`(iv)** (Core,
`def:box-fluctuation`(i), (iv)): `χ'` at the reference data of the box is `χ'` at the averages of
`U^r_0` itself, continued by `1` (`boxFluctuationTest_averages_gauge`). -/
theorem boxFluctuationTest_boxReferenceData (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : GField G (C.cellNum n)) (W : Data G C.toScales) :
    hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s V) W =
      hX.boxFluctuationTest hL R (Data.averages 𝔫.cubeTest.hr
        ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1)) W :=
  hX.boxFluctuationTest_averages_gauge hL R 𝔫.cubeTest.hr _ W fun _ ↦
    ℓ.boxGaugeAt_eq_one_of_notMem

/-- **`χ'` at the averages of a transform of `U^r_0`**, continued by `1`, by any gauge
transformation trivial off `Λ_X`, is `χ'` at the reference data (Core, `def:box-fluctuation`(i)). -/
theorem boxFluctuationTest_boxReferenceData_gauge
    (R : SignedPerm (Fin 4))
    (s : ℝ) (V : GField G (C.cellNum n)) (W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (Data.averages 𝔫.cubeTest.hr
        (((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1).gauge w)) W =
      hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s V) W :=
  (hX.boxFluctuationTest_averages_gauge hL R 𝔫.cubeTest.hr _ W hw).trans
    (hX.boxFluctuationTest_boxReferenceData hL 𝔫 R s V W).symm

open Classical in
/-- **The factor of the box `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}`** (Core, `def:r-operation`(i)), at the
data `W = V^{(N)}`: the test function `χ_{n,Λ}` of `def:box-background`(i) (`boxTestFactor`, on
the plaquettes of `X \ Ω_n`, with the softness `κ_s` and `ε_n`) of the field `W_n = V_n`, times,
where `U^r_0` is defined, the tests `χ'` and `χ_{h,1/2}` at the averages of `U^♮_0`, and `0`
where it is not. -/
def boxFactor (R : SignedPerm (Fin 4)) (s : ℝ) (W : Data G C.toScales) : ℝ :=
  ℓ.boxTestFactorAt P X 𝔫 (W n) *
    if ℓ.IsBoxDefinedAt P X 𝔫 R s (W n) then
      hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W *
        ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W
    else 0

open Classical in
/-- **The factor `χ' χ_{h,1/2}` of `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}`** (Core, `def:box-fluctuation`(iv),
(v), `def:r-operation`(i)), at the data `W = V^{(N)}`: the tests `χ'` and `χ_{h,1/2}` of the
fluctuation field of the box at the averages of `U^♮_0`, where `U^r_0` is defined, and `0` where it
is not. -/
def boxFluctuationFactor (R : SignedPerm (Fin 4)) (s : ℝ) (W : Data G C.toScales) : ℝ :=
  if ℓ.IsBoxDefinedAt P X 𝔫 R s (W n) then
    hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W *
      ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W
  else 0

/-- `φ_Λ = χ_{n,Λ} · χ' χ_{h,1/2}`. -/
theorem boxFactor_eq_mul_boxFluctuationFactor (R : SignedPerm (Fin 4)) (s : ℝ)
    (W : Data G C.toScales) :
    hX.boxFactor hL 𝔫 R s W =
      ℓ.boxTestFactorAt P X 𝔫 (W n) * hX.boxFluctuationFactor hL 𝔫 R s W :=
  rfl

variable {hX hL 𝔫}

/-- **`φ_Λ` where `U^r_0` is defined**: `χ_{n,Λ} χ' χ_{h,1/2}`. -/
theorem boxFactor_of_isBoxDefinedAt {R : SignedPerm (Fin 4)} {s : ℝ} {W : Data G C.toScales}
    (h : ℓ.IsBoxDefinedAt P X 𝔫 R s (W n)) :
    hX.boxFactor hL 𝔫 R s W =
      ℓ.boxTestFactorAt P X 𝔫 (W n) *
        (hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W *
          ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W) := by
  classical
  simp [boxFactor, h]

/-- **`φ_Λ` vanishes where `U^r_0` is not defined** (Core, `def:r-operation`(i)). -/
theorem boxFactor_of_not_isBoxDefinedAt {R : SignedPerm (Fin 4)} {s : ℝ} {W : Data G C.toScales}
    (h : ¬ℓ.IsBoxDefinedAt P X 𝔫 R s (W n)) : hX.boxFactor hL 𝔫 R s W = 0 := by
  classical
  simp [boxFactor, h]

/-- **The support of `φ_Λ`** (Core, `prop:last-tests`, which works where `φ_Λ ≠ 0`): `φ_Λ ≠ 0`
exactly where `χ_{n,Λ} ≠ 0`, `U^r_0` is defined, `χ' = 1` and `χ_{h,1/2} ≠ 0`. -/
theorem boxFactor_ne_zero_iff {R : SignedPerm (Fin 4)} {s : ℝ} {W : Data G C.toScales} :
    hX.boxFactor hL 𝔫 R s W ≠ 0 ↔
      ℓ.boxTestFactorAt P X 𝔫 (W n) ≠ 0 ∧
        ℓ.IsBoxDefinedAt P X 𝔫 R s (W n) ∧
        hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W = 1 ∧
        ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W ≠ 0 := by
  by_cases h : ℓ.IsBoxDefinedAt P X 𝔫 R s (W n)
  · rw [boxFactor_of_isBoxDefinedAt h]
    rcases hX.boxFluctuationTest_eq_zero_or_eq_one hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W
      with h0 | h0 <;> simp [h, h0]
  · simp [boxFactor_of_not_isBoxDefinedAt h, h]

/-- Where `φ_Λ ≠ 0`, `U^r_0` is defined. -/
theorem isBoxDefinedAt_of_boxFactor_ne_zero {R : SignedPerm (Fin 4)} {s : ℝ}
    {W : Data G C.toScales} (h : hX.boxFactor hL 𝔫 R s W ≠ 0) :
    ℓ.IsBoxDefinedAt P X 𝔫 R s (W n) :=
  (boxFactor_ne_zero_iff.1 h).2.1

/-- Where `φ_Λ ≠ 0`, `χ' = 1`. -/
theorem boxFluctuationTest_eq_one_of_boxFactor_ne_zero {R : SignedPerm (Fin 4)} {s : ℝ}
    {W : Data G C.toScales} (h : hX.boxFactor hL 𝔫 R s W ≠ 0) :
    hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W = 1 :=
  (boxFactor_ne_zero_iff.1 h).2.2.1

/-- Where `φ_Λ ≠ 0`, `χ_{n,Λ} ≠ 0`. -/
theorem boxTestFactor_ne_zero_of_boxFactor_ne_zero {R : SignedPerm (Fin 4)} {s : ℝ}
    {W : Data G C.toScales} (h : hX.boxFactor hL 𝔫 R s W ≠ 0) :
    ℓ.boxTestFactorAt P X 𝔫 (W n) ≠ 0 :=
  (boxFactor_ne_zero_iff.1 h).1

/-- Where `φ_Λ ≠ 0`, `χ_{h,1/2} ≠ 0`. -/
theorem boxHalfFactor_ne_zero_of_boxFactor_ne_zero {R : SignedPerm (Fin 4)} {s : ℝ}
    {W : Data G C.toScales} (h : hX.boxFactor hL 𝔫 R s W ≠ 0) :
    ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W ≠ 0 :=
  (boxFactor_ne_zero_iff.1 h).2.2.2

variable (hX hL 𝔫)

/-- **`φ_Λ ∈ [0, 1]`.** -/
theorem boxFactor_mem_Icc (R : SignedPerm (Fin 4)) (s : ℝ) (W : Data G C.toScales) :
    hX.boxFactor hL 𝔫 R s W ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine unitInterval.mul_mem (CubeTestParams.boxTestFactor_mem_Icc ..) ?_
  split_ifs
  · exact unitInterval.mul_mem (hX.boxFluctuationTest_mem_Icc hL R _ W)
      (ℓ.boxHalfFactor_mem_Icc P X 𝔫 R _ W)
  · exact unitInterval.zero_mem

/-- **`φ_Λ` is a Borel function of the data `V^{(N)}`** under the hypotheses `IsBoxMeasurable`:
the continuity of `U_{n,X}` where it is defined (for `χ_{n,Λ}`) and the measurability of
`U^r_0`. -/
theorem measurable_boxFactor {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMeasurable P X 𝔫 R s) : Measurable (hX.boxFactor hL 𝔫 R s) := by
  classical
  have hn : Measurable fun W : Data G C.toScales ↦ W n := measurable_pi_apply n
  have href := (ℓ.measurable_boxReferenceData H.boxMinimiserMeasurable).comp hn
  have h1 := (ℓ.measurable_boxTestFactorAt (P := P) H.toIsFreeMinimiserContinuous).comp hn
  have h2 := ((hX.measurable_boxFluctuationTest hL R).comp (href.prodMk measurable_id)).mul
    ((ℓ.measurable_boxHalfFactor P X 𝔫 R).comp (href.prodMk measurable_id))
  have h3 : Measurable fun W : Data G C.toScales ↦
      if ℓ.IsBoxDefinedAt P X 𝔫 R s (W n) then
        hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W *
          ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W
      else 0 :=
    Measurable.ite (H.boxMinimiserMeasurable.measurableSet_isBoxDefined.preimage hn) h2
      measurable_const
  exact h1.mul h3

/-! ### The products of the operation -/

/-- **The products of the operation** (Core, `def:r-operation`(i), `eq:operation-factors`):
`χ^{(0)}_X ∏_{m<N} φ_m F_m · φ_Λ` for a family `F` of functions of the stages, at the data `V` of
the label and the outer variables `A`; the functions of the stage `m` are formed with the data
`V^{(m)}` and the outer variable `A_{h+m}`, and `φ_Λ` with `V^{(N)}`.  `Π^Θ_X`, `P_X` and `Π_X` are
the products with `F_m = 𝗀_{h+m} ψ_{h+m}`, `θ̄_{h+m}` and `ψ_{h+m}`. -/
def operationProduct
    (F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ)
    (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) : ℝ :=
  hX.cascadeFunction hL 𝔫 0 V *
    (∏ m : Fin P.depth,
      hX.stageFactor hL 𝔫 m (hX.isActive.oldOrder_add_lt m.2)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) *
        F m (hX.isActive.oldOrder_add_lt m.2)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m))) *
    hX.boxFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth)

/-- **The product `Π^Θ_X`** (Core, `def:r-operation`(i), `eq:operation-factors`):
`χ^{(0)}_X ∏_{m<N} φ_m 𝗀_{h+m} ψ_{h+m} · φ_Λ`. -/
def operationGaugeProduct (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) : ℝ :=
  hX.operationProduct hL 𝔫 (hX.stageWeight hL 𝔫) R s V A

/-- **The product `P_X`** (Core, `def:r-operation`(i), `eq:operation-factors`):
`χ^{(0)}_X ∏_{m<N} φ_m θ̄_{h+m} · φ_Λ`, the product `Π^Θ_X` with the averages `θ̄_j` of `𝗀_j ψ_j`
over the groups `𝒢_j`. -/
def operationAverageProduct (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) : ℝ :=
  hX.operationProduct hL 𝔫 (hX.stageGaugeAverage hL 𝔫) R s V A

/-- **The product `Π_X`** (Core, `def:r-operation`(i)): `Π^Θ_X` without the gauge fixings
`𝗀_{h+m}`, `χ^{(0)}_X ∏_{m<N} φ_m ψ_{h+m} · φ_Λ`. -/
def operationTestProduct (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) : ℝ :=
  hX.operationProduct hL 𝔫 (hX.stageTestFactor hL 𝔫) R s V A

/-! ### Their values -/

/-- **The products of the operation with nonnegative functions of the stages are
nonnegative.** -/
theorem operationProduct_nonneg
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm W A, 0 ≤ F m hm W A) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    0 ≤ hX.operationProduct hL 𝔫 F R s V A :=
  mul_nonneg (mul_nonneg (hX.cascadeFunction_mem_Icc hL 𝔫 0 V).1
    (prod_nonneg fun _ _ ↦ mul_nonneg (hX.stageFactor_mem_Icc hL 𝔫 _ _ _).1 (hF _ _ _ _)))
    (hX.boxFactor_mem_Icc hL 𝔫 R s _).1

/-- **The products of the operation are bounded by the products of the bounds of their functions
of the stages**: the other factors `χ^{(0)}_X`, `φ_m` and `φ_Λ` have values in `[0, 1]`. -/
theorem operationProduct_le
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ} {K : (m : ℕ) → P.oldOrder n + m < n → ℝ}
    (hF : ∀ m hm W A, F m hm W A ∈ Set.Icc 0 (K m hm)) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationProduct hL 𝔫 F R s V A ≤
      ∏ m : Fin P.depth, K m (hX.isActive.oldOrder_add_lt m.2) := by
  have hprod : 0 ≤ ∏ m : Fin P.depth,
      hX.stageFactor hL 𝔫 m (hX.isActive.oldOrder_add_lt m.2)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) *
        F m (hX.isActive.oldOrder_add_lt m.2)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m)) :=
    prod_nonneg fun _ _ ↦ mul_nonneg (hX.stageFactor_mem_Icc hL 𝔫 _ _ _).1 (hF _ _ _ _).1
  refine (mul_le_of_le_one_right (mul_nonneg (hX.cascadeFunction_mem_Icc hL 𝔫 0 V).1 hprod)
    (hX.boxFactor_mem_Icc hL 𝔫 R s _).2).trans <|
    (mul_le_of_le_one_left hprod (hX.cascadeFunction_mem_Icc hL 𝔫 0 V).2).trans <|
    prod_le_prod₀ (fun _ _ ↦ mul_nonneg (hX.stageFactor_mem_Icc hL 𝔫 _ _ _).1 (hF _ _ _ _).1)
      fun _ _ ↦ (mul_le_of_le_one_left (hF _ _ _ _).1 (hX.stageFactor_mem_Icc hL 𝔫 _ _ _).2).trans
        (hF _ _ _ _).2

/-- **The products of the operation with functions of the stages in `[0, 1]` are in `[0, 1]`.** -/
theorem operationProduct_mem_Icc
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm W A, F m hm W A ∈ Set.Icc (0 : ℝ) 1) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationProduct hL 𝔫 F R s V A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hX.operationProduct_nonneg hL 𝔫 (fun m hm W A ↦ (hF m hm W A).1) R s V A,
    (hX.operationProduct_le hL 𝔫 (K := fun _ _ ↦ 1) hF R s V A).trans_eq prod_const_one⟩

/-- **A product of the operation splits off the function of one stage `k`**: it is the product
with the function `1` at the stage `k`, times the function of the stage `k`. -/
theorem operationProduct_eq_mul
    (F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ)
    (k : Fin P.depth) (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationProduct hL 𝔫 F R s V A =
      hX.operationProduct hL 𝔫 (fun m hm ↦ if m = k then fun _ _ ↦ 1 else F m hm) R s V A *
        F k (hX.isActive.oldOrder_add_lt k.2)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V k) (A (P.oldOrder n + k)) := by
  simp only [operationProduct]
  rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k, ite_eq_left rfl]
  conv_rhs => rw [prod_congr rfl fun m hm ↦ by
    rw [ite_eq_right (Fin.val_injective.ne (by simpa using hm))]]
  ring

/-- **`P_X ∈ [0, 1]`** (Core, `lem:r-decomposition`, the first assertion). -/
theorem operationAverageProduct_mem_Icc (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationAverageProduct hL 𝔫 R s V A ∈ Set.Icc (0 : ℝ) 1 :=
  hX.operationProduct_mem_Icc hL 𝔫 (hX.stageGaugeAverage_mem_Icc hL 𝔫) R s V A

/-- **`Π_X ∈ [0, 1]`.** -/
theorem operationTestProduct_mem_Icc (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationTestProduct hL 𝔫 R s V A ∈ Set.Icc (0 : ℝ) 1 :=
  hX.operationProduct_mem_Icc hL 𝔫 (hX.stageTestFactor_mem_Icc hL 𝔫) R s V A

/-- **`Π^Θ_X ≥ 0`**: the gauge fixings are nonnegative. -/
theorem operationGaugeProduct_nonneg (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    0 ≤ hX.operationGaugeProduct hL 𝔫 R s V A :=
  hX.operationProduct_nonneg hL 𝔫 (fun _ _ _ _ ↦ mul_nonneg (stageGaugeFixing_nonneg _ _ _)
    (hX.stageTestFactor_mem_Icc hL 𝔫 _ _ _ _).1) R s V A

/-- **`𝗀_j ψ_j ≤ z_j^{-(L⁴-1)#𝖯_j}`**: `0 ≤ 𝗀_j` and `ψ_j ≤ 1`. -/
theorem stageWeight_le (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    hX.stageWeight hL 𝔫 m hm W A ≤
      ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) hm :=
  (mul_le_of_le_one_right (stageGaugeFixing_nonneg _ hm W)
    (hX.stageTestFactor_mem_Icc hL 𝔫 m hm W A).2).trans (stageGaugeFixing_le _ hm W)

/-- **`Π^Θ_X ≤ ∏_{m<N} z_{h+m}^{-(L⁴-1)#𝖯_{h+m}}`** (`operationProduct_le`, `stageWeight_le`). -/
theorem operationGaugeProduct_le (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationGaugeProduct hL 𝔫 R s V A ≤
      ∏ m : Fin P.depth, ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫
        (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) :=
  hX.operationProduct_le hL 𝔫 (fun m hm W A ↦ ⟨mul_nonneg (stageGaugeFixing_nonneg _ hm W)
    (hX.stageTestFactor_mem_Icc hL 𝔫 m hm W A).1, hX.stageWeight_le hL 𝔫 m hm W A⟩) R s V A

/-- **`Π^Θ_X = Π_X ∏_{m<N} 𝗀_{h+m}`**: `Π_X` is `Π^Θ_X` without the gauge fixings. -/
theorem operationGaugeProduct_eq (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationGaugeProduct hL 𝔫 R s V A =
      hX.operationTestProduct hL 𝔫 R s V A *
        ∏ m : Fin P.depth, ℓ.stageGaugeFixing P.toOperationParams X 𝔫
          (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) := by
  simp only [operationGaugeProduct, operationTestProduct, operationProduct, stageWeight,
    prod_mul_distrib]
  ring

/-! ### Their measurability -/

/-- **The products of the operation are Borel functions of the data and the outer variables**, if
their functions of the stages are, under the hypotheses `IsBoxMeasurable` of the factor of the
box. -/
theorem measurable_operationProduct
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm, Measurable fun p : Data G C.toScales × Form1 N (C.cellNum (P.oldOrder n + m)) ↦
      F m hm p.1 p.2) {R : SignedPerm (Fin 4)} {s : ℝ} (H : ℓ.IsBoxMeasurable P X 𝔫 R s) :
    Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦
      hX.operationProduct hL 𝔫 F R s p.1 p.2 := by
  have hd : ∀ m : ℕ, Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr p.1 m :=
    fun m ↦ (measurable_stageData m).comp measurable_fst
  refine (((hX.measurable_cascadeFunction hL 𝔫 0).comp measurable_fst).mul
    (Finset.measurable_prod _ fun m _ ↦ ?_)).mul
    ((hX.measurable_boxFactor hL 𝔫 H).comp (hd _))
  exact ((hX.measurable_stageFactor hL 𝔫 m _).comp (hd m)).mul
    ((hF m _).comp ((hd m).prodMk
      ((measurable_pi_apply (P.oldOrder n + (m : ℕ))).comp measurable_snd)))

/-- **`Π^Θ_X` is a Borel function of the data and the outer variables**, under the hypotheses
`IsBoxMeasurable`. -/
theorem measurable_operationGaugeProduct {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMeasurable P X 𝔫 R s) :
    Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦
      hX.operationGaugeProduct hL 𝔫 R s p.1 p.2 :=
  hX.measurable_operationProduct hL 𝔫
    (fun m hm ↦ hX.measurable_stageWeight hL 𝔫 m hm) H

/-- **`P_X` is a Borel function of the data and the outer variables**, under the hypotheses
`IsBoxMeasurable`. -/
theorem measurable_operationAverageProduct {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMeasurable P X 𝔫 R s) :
    Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦
      hX.operationAverageProduct hL 𝔫 R s p.1 p.2 :=
  hX.measurable_operationProduct hL 𝔫
    (fun m hm ↦ hX.measurable_stageGaugeAverage hL 𝔫 m hm) H

/-- **`Π_X` is a Borel function of the data and the outer variables**, under the hypotheses
`IsBoxMeasurable`. -/
theorem measurable_operationTestProduct {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMeasurable P X 𝔫 R s) :
    Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦
      hX.operationTestProduct hL 𝔫 R s p.1 p.2 :=
  hX.measurable_operationProduct hL 𝔫
    (fun m hm ↦ hX.measurable_stageTestFactor hL 𝔫 m hm) H

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
