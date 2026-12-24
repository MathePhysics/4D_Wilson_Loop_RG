module

public import CoreLean.WilsonLoop.Core.BoxFluctuation

@[expose] public section

/-!
# The last test of the box and the factors of the operation

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-density`)
multiplies the density, in a small and old component `X` of its label, by a product of the
functions of the stages and of the box.  This file defines the last test of the box,
`def:box-fluctuation`(v), the factor of the box `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}`, and the products
`Π^Θ_X`, `P_X` and `Π_X` of `eq:operation-factors`.

## The definitions of the Core

* `def:box-fluctuation`(v): let `Y_h := W_h^{∼3}`, and let `D_h` be the data, on the determining
  set of the sequence of the label localised to `Y_h`, of the order `h`, which equal `V^{(N)}`, in
  the gauge of (iv), on the bonds with an end in `W_h^{∼1}` and `id` on the other bonds.  If `D_h`
  is regular with the constant `a_⋆`, `U_{h,1/2}` is the minimal configuration for `D_h` on the
  support `Y_h` in the axial gauge, and `f_{h,1/2}` is the supremum of
  `(a_h/a₀)² |U_{h,1/2}(∂p) - id|` over the plaquettes `p` of `T^{(0)}` in `W_h^{∼2}` with no
  corner in `W_h^{∼1}`; otherwise `f_{h,1/2} := ∞`.  Then `χ_{h,1/2} := χ̄(2 f_{h,1/2}/ε_h)`.
* `def:r-operation`(i), `eq:operation-factors`: with `φ_Λ := χ_{n,Λ} χ' χ_{h,1/2}`, each function
  being zero where a field or a configuration which enters it is not defined,
  `Π^Θ_X := χ^{(0)}_X ∏_{m<N} φ_m 𝗀_{h+m} ψ_{h+m} · φ_Λ`,
  `P_X := χ^{(0)}_X ∏_{m<N} φ_m θ̄_{h+m} · φ_Λ`, and `Π_X` is `Π^Θ_X` without the factors `𝗀`.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxHalfSeq`, `.boxHalfData`, `.boxHalfMinimiser`, `.boxHalfTest`:
  the localised sequence of the order `h`, the data `D_h`, `U_{h,1/2}` and `f_{h,1/2}`.
* `CoreLean.WilsonLoop.Label.boxHalfFactor`: `χ_{h,1/2}`.
* `CoreLean.WilsonLoop.Label.IsBoxDefinedAt`, `.IsBoxMinimiserMeasurableAt`, `.IsBoxMeasurable`:
  `U^r_0` of the box of `X` is defined, is a Borel function of the field, and the hypotheses of
  the measurability of the factor of the box.
* `CoreLean.WilsonLoop.Label.boxTestFactorAt`, `.boxMinimiserAt`: `χ_{n,Λ}` and `U^r_0` of the box
  of `X`.
* `CoreLean.WilsonLoop.Label.boxReferenceData`: the averages of all orders of `U^r_0`.
* `CoreLean.WilsonLoop.Label.stageGaugeFixingBound`: the bound `z_j^{-(L⁴-1)#𝖯_j}` of `𝗀_j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFactor`: `φ_Λ`;
  `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationFactor`: its factor `χ' χ_{h,1/2}`
  (`boxFactor_eq_mul_boxFluctuationFactor`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.operationProduct`: the product
  `χ^{(0)}_X ∏_{m<N} φ_m F_m · φ_Λ` for a family `F` of functions of the stages, and its instances
  `.operationGaugeProduct`, `.operationAverageProduct`, `.operationTestProduct`: `Π^Θ_X`, `P_X` and
  `Π_X`.

## Main results

* `boxHalfFactor_mem_Icc`, `boxFactor_mem_Icc`, `operationProduct_mem_Icc`,
  `operationAverageProduct_mem_Icc`, `operationTestProduct_mem_Icc`,
  `operationGaugeProduct_nonneg`: the values; `operationProduct_le`, `stageGaugeFixing_le`,
  `stageWeight_le`, `operationGaugeProduct_le`: the bounds, `𝗀_j ≤ z_j^{-(L⁴-1)#𝖯_j}`.
* `operationProduct_eq_mul`: a product of the operation splits off the function of one stage.
* `isBoxHalfRegular_iff_of_aStar_le`: for `a_⋆ ≤ a^v_1`, `U_{h,1/2}` is defined exactly where the
  Core says.
* `boxHalfFactor_of_not_isBoxHalfRegular`, `boxFactor_of_not_isBoxDefinedAt`,
  `boxFactor_ne_zero_iff`: the zero convention of `def:r-operation`(i) and the support of `φ_Λ`.
* `boxFluctuationTest_boxReferenceData_gauge`: `χ'` at the averages of `(U^r_0)^{u₀}` is `χ'` at
  the averages of `U^r_0`.
* `measurable_boxHalfFactor`, `measurable_boxFactor`, `measurable_operationProduct`: Borel
  functions, under the continuity of `U_{n,X}` (`IsFreeMinimiserContinuous`, for `χ_{n,Λ}`) and the
  measurability of `U^r_0` (`IsBoxMinimiserMeasurable`), bundled in `IsBoxMeasurable`.

## Implementation notes

* **Undefined configurations.**  `U_{h,1/2}` is the axial minimiser in its measurable form
  (`measurableAxialMinimiser`), which is defined where its data are regular with the constant
  `a^v_1`; `f_{h,1/2} = ∞` unless `D_h` is regular with both `a_⋆` (the Core's condition) and
  `a^v_1` (where the minimiser is defined), as for the stages (`IsStageRegular`).  For
  `a_⋆ ≤ a^v_1`, which the Core's choice `a_⋆ ≤ a_∘ ≤ a^v_1/(8 B₃)` (`eq:a-star`) gives, this is the
  Core's condition (`isBoxHalfRegular_iff_of_aStar_le`).  `φ_Λ = 0` where `U^r_0` is not defined
  (`IsBoxDefinedAt`: the background `V^r_Λ` exists and `U_{n,X}` is defined at it).
* **The reference data** of `χ'` and `χ_{h,1/2}` are the averages of all orders of `U^r_0`,
  continued by `1` off the bonds of `X`, without the transformation `u₀` of
  `prop:box-background`(iv) (`boxFluctuationTest_boxReferenceData_gauge`).
* **The isometry `r`** which forms `T^r_0` and `U^r_0` is a parameter, a signed permutation
  `R` of the axes; so is the number `s` of the critical set of `U^r_0` (`c₉ M⁻¹⁰` in
  `IsBoxGeneralConstants`).
* **The stages** are functions of the data `V^{(m)} = stageData V m`; the outer variables are a
  family `A` of forms, `A_j` on the bonds of `T^{(j)}`.  `φ_Λ` is a function of `V^{(N)}`, whose
  field of the scale `n` is `V_n`.  `ε_n` enters `χ_{n,Λ}` as the real number `(ε_n).toReal`.

## References

* Core, `def:box-fluctuation`(v), `def:r-operation`(i), `eq:operation-factors`,
  `eq:preparatory-gauge`, `def:box-background`, `def:localised-sequence`, `eq:stage-factors`,
  `lem:r-decomposition`, `eq:a-star`.
-/

open MeasureTheory Finset

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The last test of the box -/

section Half

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The sequence of the label localised to `Y_h = W_h^{∼3}`, of the order `h`** (Core,
`def:box-fluctuation`(v), `def:localised-sequence`), with the block size `M_c` and the distance
`M₁` of the numbers `𝔫`. -/
def boxHalfSeq : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27 :=
  ℓ.toDomainSeq.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (ℓ.oldNbhd X (P.oldOrder n) 3)
    𝔫.cubeTest.heMc 𝔫.eMc_le_eM le_rfl (P.oldOrder n) ((Nat.sub_le n _).trans ℓ.ord_le)

/-- **The data `D_h`** (Core, `def:box-fluctuation`(v)) of the data `W'` (`V^{(N)}` in the gauge
of (iv)): `W'` on the bonds with an end in `W_h^{∼1}` (operations of `𝗋_{h+1}`), and `1` on the
other bonds (`Data.piecewise`). -/
def boxHalfData (W' : Data G C.toScales) : Data G C.toScales :=
  Data.piecewise (fun i hi ↦ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) W' 1

/-- **The configuration `U_{h,1/2}`** (Core, `def:box-fluctuation`(v)): the minimal configuration
for the data `D_h` on the support `Y_h = W_h^{∼3}`, in the axial gauge of the rule of `𝔫`, in its
measurable form (`measurableAxialMinimiser`). -/
def boxHalfMinimiser (W' : Data G C.toScales) :
    SupportField G (ℓ.oldNbhd X (P.oldOrder n) 3) :=
  measurableAxialMinimiser 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) _ 𝔫.cubeTest.hG 𝔫.𝔱
    𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (ℓ.boxHalfData P X W')

/-- `U_{h,1/2}` is defined at the data `W'`: `D_h` is regular on `Y_h` with the constant `a_⋆` of
the operation (the Core's condition) and with the constant `a^v_1` (where the minimiser is
defined).  For `a_⋆ ≤ a^v_1` the second condition follows from the first
(`isBoxHalfRegular_iff_of_aStar_le`). -/
def IsBoxHalfRegular (W' : Data G C.toScales) : Prop :=
  IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X W') P.aStar ∧
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X W') 𝔫.cubeTest.a₁v

open Classical in
/-- **The test `f_{h,1/2}`** (Core, `def:box-fluctuation`(v)): where `U_{h,1/2}` is defined, the
supremum of `(a_h/a₀)² |U_{h,1/2}(∂p) - 1|` over the plaquettes of `T^{(0)}` in
`W_h^{∼2} \ W_h^{∼1}`; `∞` elsewhere. -/
def boxHalfTest (W' : Data G C.toScales) : ℝ≥0∞ :=
  if ℓ.IsBoxHalfRegular P X 𝔫 W' then
    C.plaqTestValue (P.oldOrder n)
      (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1) (ℓ.boxHalfMinimiser P X 𝔫 W')
  else ⊤

variable {ℓ P X 𝔫}

omit [CompactSpace G.carrier] in
/-- `D_h` is the data on the bonds with an end in `W_h^{∼1}`. -/
theorem boxHalfData_of_mem {i : ℕ} (hi : i ≤ C.k) {W' : Data G C.toScales} {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    ℓ.boxHalfData P X W' i μ y = W' i μ y :=
  Data.piecewise_apply_of_mem hi h

omit [CompactSpace G.carrier] in
/-- `D_h` is `1` on the bonds with no end in `W_h^{∼1}`. -/
theorem boxHalfData_of_notMem {i : ℕ} (hi : i ≤ C.k) {W' : Data G C.toScales} {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : (μ, y) ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    ℓ.boxHalfData P X W' i μ y = 1 :=
  Data.piecewise_apply_of_notMem hi h

/-- **For `a_⋆ ≤ a^v_1`, `U_{h,1/2}` is defined exactly where `D_h` is regular with the constant
`a_⋆`**, the Core's condition (`def:box-fluctuation`(v); the Core's `a_⋆ ≤ a_∘ ≤ a^v_1/(8 B₃)`,
`eq:a-star`, gives `a_⋆ ≤ a^v_1`). -/
theorem isBoxHalfRegular_iff_of_aStar_le (h : P.aStar ≤ 𝔫.cubeTest.a₁v) {W' : Data G C.toScales} :
    ℓ.IsBoxHalfRegular P X 𝔫 W' ↔
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
        (ℓ.boxHalfData P X W') P.aStar :=
  ⟨And.left, fun h' ↦ ⟨h', h'.mono h⟩⟩

/-- `f_{h,1/2}` is the supremum of the plaquettes of `U_{h,1/2}` where `U_{h,1/2}` is defined. -/
theorem boxHalfTest_of_isBoxHalfRegular {W' : Data G C.toScales}
    (h : ℓ.IsBoxHalfRegular P X 𝔫 W') :
    ℓ.boxHalfTest P X 𝔫 W' = C.plaqTestValue (P.oldOrder n)
      (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1)
      (ℓ.boxHalfMinimiser P X 𝔫 W') := by
  classical
  simp [boxHalfTest, h]

/-- `f_{h,1/2} = ∞` where `U_{h,1/2}` is not defined. -/
theorem boxHalfTest_of_not_isBoxHalfRegular {W' : Data G C.toScales}
    (h : ¬ℓ.IsBoxHalfRegular P X 𝔫 W') : ℓ.boxHalfTest P X 𝔫 W' = ⊤ := by
  classical
  simp [boxHalfTest, h]

variable (ℓ P X 𝔫)

omit [CompactSpace G.carrier] in
/-- `D_h` is a Borel function of the data. -/
theorem measurable_boxHalfData : Measurable (ℓ.boxHalfData (G := G) P X) :=
  Measurable.data_piecewise measurable_id measurable_const

/-- The data at which `U_{h,1/2}` is defined form a measurable set. -/
theorem measurableSet_isBoxHalfRegular :
    MeasurableSet {W' : Data G C.toScales | ℓ.IsBoxHalfRegular P X 𝔫 W'} :=
  (measurableSet_isRegularData _ _ _ (measurable_pi_iff.1 (ℓ.measurable_boxHalfData P X)) _).inter
    (measurableSet_isRegularData _ _ _ (measurable_pi_iff.1 (ℓ.measurable_boxHalfData P X)) _)

/-- **`U_{h,1/2}` is a Borel function of the data.** -/
theorem measurable_boxHalfMinimiser : Measurable (ℓ.boxHalfMinimiser P X 𝔫 (G := G)) :=
  (measurable_measurableAxialMinimiser ..).comp (ℓ.measurable_boxHalfData P X)

/-- **`f_{h,1/2}` is a Borel function of the data.** -/
theorem measurable_boxHalfTest : Measurable (ℓ.boxHalfTest P X 𝔫 (G := G)) := by
  classical
  exact Measurable.ite (ℓ.measurableSet_isBoxHalfRegular P X 𝔫)
    ((C.continuous_plaqTestValue _ _).measurable.comp (ℓ.measurable_boxHalfMinimiser P X 𝔫))
    measurable_const

/-- **The test function `χ_{h,1/2} = χ̄(2 f_{h,1/2}/ε_h)`** (Core, `def:box-fluctuation`(v)), with
the softness `κ_s`, at the reference data `W₀` and the data `W = V^{(N)}`: `f_{h,1/2}` is formed
with the data in the gauge of (iv). -/
def boxHalfFactor (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) : ℝ :=
  softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W) /
    𝔫.ε (P.oldOrder n))

/-- `χ_{h,1/2} ∈ [0, 1]`. -/
theorem boxHalfFactor_mem_Icc (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ℓ.boxHalfFactor P X 𝔫 R W₀ W ∈ Set.Icc (0 : ℝ) 1 :=
  softChi_mem_Icc _ _

variable {ℓ P X 𝔫} in
/-- **`χ_{h,1/2} = 0` where `U_{h,1/2}` is not defined** (Core, `def:box-fluctuation`(v):
`f_{h,1/2} = ∞`), for `ε_h < ∞`. -/
theorem boxHalfFactor_of_not_isBoxHalfRegular (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    {R : SignedPerm (Fin 4)} {W₀ W : Data G C.toScales}
    (h : ¬ℓ.IsBoxHalfRegular P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W)) :
    ℓ.boxHalfFactor P X 𝔫 R W₀ W = 0 := by
  rw [boxHalfFactor, boxHalfTest_of_not_isBoxHalfRegular h, ENNReal.mul_top two_ne_zero,
    ENNReal.top_div_of_ne_top hε, softChi_top]

/-- **`χ_{h,1/2}` is a Borel function of the reference data and the data.** -/
theorem measurable_boxHalfFactor (R : SignedPerm (Fin 4)) :
    Measurable fun p : Data G C.toScales × Data G C.toScales ↦
      ℓ.boxHalfFactor P X 𝔫 R p.1 p.2 :=
  (measurable_softChi _).comp ((((ℓ.measurable_boxHalfTest P X 𝔫).comp
    (ℓ.measurable_boxGaugedData P.toOperationParams X R)).const_mul 2).div_const _)

end Half

/-! ### The factor of the box -/

section Box

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **`U^r_0` of the box of `X` is defined at the field `V_n`** (Core, `def:box-background`(iii)):
`CubeTestParams.IsBoxDefined` for the region `Z = X`, the box `Λ = Λ_X`, the isometry `r` the
signed permutation `R` of the axes, and the number `s` of the critical set. -/
abbrev IsBoxDefinedAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : Prop :=
  𝔫.cubeTest.IsBoxDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V

/-- **`U^r_0` of the box of `X` is a Borel function of the field `V_n` where it is defined**
(`CubeTestParams.IsBoxMinimiserMeasurable` for `Z = X`, `Λ = Λ_X`). -/
abbrev IsBoxMinimiserMeasurableAt (R : SignedPerm (Fin 4)) (s : ℝ) : Prop :=
  𝔫.cubeTest.IsBoxMinimiserMeasurable 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R)

/-- **The test function `χ_{n,Λ}` of the box of `X`** (Core, `def:box-background`(i)):
`CubeTestParams.boxTestFactor` for the region `Z = X`, the box `Λ = Λ_X`, the plaquettes of
`X \ Ω_n`, the softness `κ_s` and the threshold `ε_n` (as the real number `(ε_n).toReal`); a
function of the field `V_n`. -/
abbrev boxTestFactorAt (V : GField G (C.cellNum n)) : ℝ :=
  𝔫.cubeTest.boxTestFactor 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) 𝔫.κs (𝔫.ε n).toReal
    ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) V

/-- **The configuration `U^r_0` of the box of `X`** (Core, `def:box-background`(iii)):
`CubeTestParams.boxMinimiser` for the region `Z = X`, the box `Λ = Λ_X`, the isometry `r` the
signed permutation `R` of the axes, and the number `s` of the critical set; a function of the
field `V_n`. -/
abbrev boxMinimiserAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    SupportField G ((C.pi n ℓ.ord_le).unionSites X) :=
  𝔫.cubeTest.boxMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V

/-- **The hypotheses under which the factor of the box of `X` is a Borel function** of the data:
`U_{n,X}` is continuous where it is defined (`IsFreeMinimiserContinuous`, for `χ_{n,Λ}`; the parent
it shares with the hypotheses `Label.IsBoxWeightMeasurable` of the weight and the measure of the box
at the same `r`, and `Label.IsBoxMeanMeasurable` of its measures for every `r`), and `U^r_0` is a
Borel function of the field where it is defined (`IsBoxMinimiserMeasurableAt`). -/
structure IsBoxMeasurable (R : SignedPerm (Fin 4)) (s : ℝ) : Prop extends
    𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) where
  /-- `U^r_0` is a Borel function of the field where it is defined. -/
  boxMinimiserMeasurable : ℓ.IsBoxMinimiserMeasurableAt P X 𝔫 R s

variable {P X 𝔫} in
/-- **`χ_{n,Λ}` of the box of `X` is a Borel function of the field `V_n`**, where `U_{n,X}` is
continuous where it is defined (`CubeTestParams.measurable_boxTestFactor`). -/
theorem measurable_boxTestFactorAt
    (h : 𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    Measurable (ℓ.boxTestFactorAt P X 𝔫) :=
  CubeTestParams.measurable_boxTestFactor _ h

/-- **The reference data of the box** (Core, `def:box-fluctuation`(i)): the averages of all orders
of `U^r_0`, continued by `1` off the bonds of `X`, for the isometry `r` the signed permutation `R`
of the axes and the number `s` of the critical set; a function of the field `V_n`. -/
def boxReferenceData (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    Data G C.toScales :=
  Data.averages 𝔫.cubeTest.hr ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1)

variable {P X 𝔫} in
/-- The reference data of the box are a Borel function of the field `V_n` where `U^r_0` is. -/
theorem measurable_boxReferenceData {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMinimiserMeasurableAt P X 𝔫 R s) :
    Measurable (ℓ.boxReferenceData P X 𝔫 R s) :=
  (Data.measurable_averages _).comp
    ((SupportField.continuous_extend 1).measurable.comp H.measurable_boxMinimiser)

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

/-- **`χ'` at the reference data of the box does not depend on the gauge transformation `u₀` of
`prop:box-background`(iv)** (Core, `def:box-fluctuation`(i)): `χ'` at the averages of the
transform of `U^r_0`, continued by `1`, by a gauge transformation trivial off `Λ_X`, is `χ'` at the
reference data, if `Λ_X` does not wrap around the torus (`boxFluctuationTest_averages_gauge`). -/
theorem boxFluctuationTest_boxReferenceData_gauge
    (hΛ : Cubes.InShortBox (ℓ.treatedBox P.toOperationParams X)) (R : SignedPerm (Fin 4))
    (s : ℝ) (V : GField G (C.cellNum n)) (W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (Data.averages 𝔫.cubeTest.hr
        (((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1).gauge w)) W =
      hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s V) W :=
  hX.boxFluctuationTest_averages_gauge hL hΛ R 𝔫.cubeTest.hr _ W hw

open Classical in
/-- **The factor of the box `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}`** (Core, `def:r-operation`(i)), at the
data `W = V^{(N)}`: the test function `χ_{n,Λ}` of `def:box-background`(i) (`boxTestFactor`, on
the plaquettes of `X \ Ω_n`, with the softness `κ_s` and `ε_n`) of the field `W_n = V_n`, times,
where `U^r_0` is defined, the tests `χ'` and `χ_{h,1/2}` at the averages of `U^r_0`, and `0`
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
fluctuation field of the box at the averages of `U^r_0`, where `U^r_0` is defined, and `0` where it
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
