module

public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.StageCascade
public import CoreLean.WilsonLoop.Core.DataGauge
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral

/-!
# The tests, the gauge fixing and the coordinates of a stage

Before its change of variables the stage `m` of the operation `𝐑` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:preparatory`), at the scale `j = h + m` of a small
and old component `X`, tests the field so that its coordinates are defined, and completes the gauge
fixing which the step `j + 1` made in a part of `D_j` only.  This file defines the functions of a
stage (`def:preparatory-tests`, `eq:stage-factors`), the group `𝒢_j` of `lem:stage-invariance`
acting on the data, and the average `θ̄_j` of `def:r-operation`(i).

## The definitions of the Core

With `V^{(m)}` the data of the `m`-th sequence and `V^{(m+1)}` those formed from it
(`def:successive-sequences`(ii)):

* (i) `𝟏^{(m+1)}_X` is the indicator of the regularity on `X`, with the constant `2a_⋆`, of the
  data of `U^{(m+1)}_{n,X}`;
* (ii) `𝗀_j = z_j^{-(L⁴-1)#𝖯_j} χ_Ax(𝖯_j, V^{(m)}_j) exp(-𝐆(𝖯_j, V^{(m)}_j)/g_j²)`
  (`eq:preparatory-gauge`), with the functions of `def:gauge-fixing` for `ε = ε_j` and
  `z_j = z(g_j, ε_j)`;
* (iii) `V^{(j)}_X = M^j(U^{(m+1)}_{n,X})`,
  `f'_j = sup_{b ∈ D*_j} ‖V^{(m)}_j(b) V^{(j)}_X(b)⁻¹ - id‖` and `χ'_j = χ̄(f'_j/(2δ'_j))`;
* (iv) `χ^{(j)}_cpl` is the product, over the cubes `□'` of `𝗌_{j+1}` in
  `X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})`, of the characteristic functions of `g_j‖A'_j(b)‖ < ϑ_j` for the
  bonds `b` of `(□'^{∼2})^*` with an end in `Ω_{j+1}`, `A'_j` the outer variable of the step
  `j + 1`;
* (v) where `χ'_j ≠ 0`, `g_j B_j(b) = (1/i) log(V^{(m)}_j(b) V^{(j)}_X(b)⁻¹)` on `D*_j`, and
  `χ'^{(j)}` is the characteristic function of `g_j‖B_j(b)‖ < δ'_j` for all `b ∈ D*_j`;
  `χ'^{(j)} = 0` where `χ'_j = 0`;
* `φ_m = χ^{(m+1)}_X 𝟏^{(m+1)}_X` and `ψ_j = χ'_j χ^{(j)}_cpl χ'^{(j)}` (`eq:stage-factors`);
* `𝒢_j` (`lem:stage-invariance`): the gauge transformations of `T^{(j)}` which are `id` outside
  `𝖯'_j`, acting on every field by the transformation `ũ` of `T^{(0)}`;
  `θ̄_j = ∫_{𝒢_j} (𝗀_j ψ_j)(V^u) du` with the Haar measure of total mass one (`def:r-operation`(i)).

## Main definitions

* `CoreLean.WilsonLoop.Label.stageBlockGauge`: the transformation `ũ` of `T^{(0)}` of `u ∈ 𝒢_j`.
* `CoreLean.WilsonLoop.Label.stageGaugeTransform`: the action of `u ∈ 𝒢_j` on data, `W ↦ W^{ũ}`
  (`Data.gauge`).
* `CoreLean.WilsonLoop.Label.stageGaugeFixing`, `.stageOuterTest`: `𝗀_j` (the weight
  `TransportRule.gaugeFixingWeight`) and `χ^{(j)}_cpl`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageRegularIndicator`, `.stageFactor`,
  `.stageReferenceField`, `.stageDeviation`, `.stageDeviationTest`, `.stageCoordinate`,
  `.stageCoordinateTest`, `.stageTestFactor`, `.stageWeight`, `.stageGaugeAverage`:
  `𝟏^{(m+1)}_X`, `φ_m`, `V^{(j)}_X`, `f'_j`, `χ'_j`, `B_j`, `χ'^{(j)}`, `ψ_j`, `𝗀_j ψ_j`, `θ̄_j`.

## Main results

* `CoreLean.WilsonLoop.Label.stageGaugeTransform_apply_self`,
  `CoreLean.WilsonLoop.Label.stageGaugeTransform_apply_of_lt`: the action is `V_j ↦ V_j^u` on the
  scale `j` and trivial on the scales `i > j`.
* `CoreLean.WilsonLoop.Label.stageNext_stageGaugeTransform`,
  `CoreLean.WilsonLoop.Label.stageData_stageGaugeTransform`: `𝒢_j` commutes with the passage to
  the successive data, `(V^u)^{(m)} = (V^{(m)})^u`, for all `j < n` and `m`.
* `CoreLean.WilsonLoop.Label.integral_stageGaugeFixing`: `∫_{𝒢_j} 𝗀_j(V^u) du = 1`
  (`lem:gauge-fixing`), for `ε_j > 0`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageGaugeAverage_mem_Icc`: `θ̄_j ∈ [0, 1]`
  (`lem:r-decomposition`, first assertion).
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageFactor_mem_Icc`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageTestFactor_mem_Icc`: `φ_m, ψ_j ∈ [0, 1]`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageTestFactor_of_not_isStageRegular`,
  `.stageWeight_of_not_isStageRegular`: `ψ_j` and `𝗀_j ψ_j` vanish where `U^{(m+1)}_{n,X}` is not
  defined (`def:r-operation`(i)).
* `CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageFactor`,
  `.measurable_stageReferenceField`, `.measurable_stageTestFactor`, `.measurable_stageWeight`,
  `.measurable_stageGaugeAverage`: the functions of a stage are Borel functions of the data and
  of the outer variable, with no hypothesis on the minimisers or on the softness.

## Implementation notes

* **The action of `𝒢_j`.**  As in the Core (`lem:stage-invariance`), `u ∈ 𝒢_j` acts on the data by
  the transformation `ũ` of `T^{(0)}`, on every scale through the centres of the cells: on `V_j` it
  is `V_j^u`, on the scales `i > j` it is trivial, and on the scales `i < j` it is constant on the
  blocks of `T^{(j)}`.  An action on `V_j` alone would not do for `n₀ < j < n`: then `𝖯'_j` meets
  `X \ Ω_j`, where the stage `j - 1` writes the data of the scale `j`, and it would not commute with
  the passage to the successive data, which the proof of `lem:r-decomposition` needs; the action by
  `ũ` does (`stageData_stageGaugeTransform`).  The groups `𝒢_i` and `𝒢_j`, `n₀ ≤ i < j < n`, do not
  commute, but normalise each other preserving the Haar measure.  The action on the outer variables
  is `Label.stageOuterTransform` (`Core/StageOuterVariables.lean`).
* **The stage as a function of `V^{(m)}`.**  The functions of the stage `m` are functions of the
  data `W = V^{(m)}` (and of the outer variable `A'_j`); `V^{(m+1)}` is `Label.stageNext` of `W`.
  Composed with `Label.stageData` they are functions of the data of the label.
* **Total functions.**  The Core defines each function "to be zero where a field or a
  configuration which enters it is not defined" (`def:r-operation`(i)).  The minimisers are total,
  with a junk value off regular data (in their measurable form, `measurableAxialMinimiser`, which
  is the minimiser under `DomainSeq.MinimiserUniquenessHyp`). The functions which read
  `U^{(m+1)}_{n,X}` are set to zero where it is not defined (`IsStageRegular` of the new data):
  `χ'_j` (`stageDeviationTest_of_not_isStageRegular`) and `B_j`, hence `χ'^{(j)}`, `ψ_j` and
  `𝗀_j ψ_j` (`stageTestFactor_of_not_isStageRegular`, `stageWeight_of_not_isStageRegular`), and
  `θ̄_j` is their average.  The tests of the cascade are `∞` there
  (`cascadeTest_of_not_isStageRegular`), so that `χ^{(m)}_X` and `φ_m` do not see the junk value.
  `𝟏^{(m+1)}_X`, `𝗀_j` and `χ^{(j)}_cpl` read no minimiser.  The intermediate fields
  `V^{(j)}_X` and `f'_j` carry the junk value, and are read only through `χ'_j`, `B_j` and
  `χ'^{(j)}`.  The logarithm is the series `CoreLean.LogM` (`bondLog`), and `ε_j` enters `χ_Ax` as
  the real number `(ε_j).toReal`.
* **The coordinate test.**  `χ'^{(j)}` tests
  `‖g_j B_j(b)‖ = ‖(1/i) log(V^{(m)}_j(b) V^{(j)}_X(b)⁻¹)‖ < δ'_j`, the Core's condition
  `g_j‖B_j(b)‖ < δ'_j` for `g_j > 0`, without dividing by `g_j`.
* **Norms.**  `‖·‖` is the operator norm of matrices, as in the deviation tests
  (`bondDeviation`).  The values `B_j(b)` are matrices; that they lie in `𝔤` is
  `lem:logarithm`(ii) where `χ'_j ≠ 0`.
* **The outer variable** `A'_j` of the step `j + 1` is an argument: a form on the bonds of `T^{(j)}`
  (`Form1`).  The outer variables of a step are not yet formalised (`def:step-operation`).
* **`X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})`** is formed with the operations of `𝗋_{j+1}`
  (`CubeGrid.shrinkSites`), as in `def:treated-components`(iii), by which it is `S_{j+1} ∩ X`
  (`IsSmallOld.S_inter`).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core, `def:preparatory-tests`, `eq:preparatory-gauge`, `eq:stage-factors`,
  `lem:stage-invariance`, `def:r-operation`(i), `def:gauge-fixing`, `lem:gauge-fixing`,
  `def:step-regions`(iii), `lem:r-decomposition`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The group `𝒢_j` and the gauge fixing of a stage -/

/-- **The transformation `ũ` of `T^{(0)}`** (Core, `lem:stage-invariance`) of `u ∈ 𝒢_j`:
`ũ(x) = u(x_j)` for `x` in the block `B^j(x_j)` of a point `x_j ∈ 𝖯'_j`, and `id` elsewhere; it is
the function constant on the cells of `T^{(j)}` (`CubeGrid.blockConst`) with the values of the
extension of `u` by `id` (`Scales.extendOne`). -/
def stageBlockGauge (j : ℕ) (hj : j < n) (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    Site C.size → G.carrier :=
  (C.cells j (hj.trans_le ℓ.ord_le).le).blockConst
    (C.extendOne j (hj.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P X j hj) u)

/-- **The action of `u ∈ 𝒢_j` on data** (Core, `lem:stage-invariance`): the gauge transform
`W ↦ W^{ũ}` by the transformation `ũ` of `T^{(0)}` (`stageBlockGauge`), acting on every scale
through the centres of the cells (`Data.gauge`).  On the scale `j` it is `V_j ↦ V_j^u`
(`stageGaugeTransform_apply_self`), on the scales `i > j` it is trivial
(`stageGaugeTransform_apply_of_lt`), and on the scales `i < j` it is the transform by `ũ`, constant
on the blocks of `T^{(j)}`.

This is the Core's action, "on `V_i` by its restriction to `T^{(i)}`".  It commutes with the passage
to the successive data for all `j` (`stageData_gauge`), which an action on `V_j` alone does not for
`n₀ < j < n`, where the stage `j - 1` writes data of the scale `j` on `𝖯'_j`.  For `n₀ ≤ i < j < n`
the groups `𝒢_i` and `𝒢_j` do not commute, but they normalise each other preserving the Haar
measure, which is what the proof of `lem:r-decomposition` uses.  The action on the outer variables,
which goes with it, is `stageOuterTransform`. -/
def stageGaugeTransform (j : ℕ) (hj : j < n) (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (W : Data G C.toScales) : Data G C.toScales :=
  W.gauge (ℓ.stageBlockGauge P X j hj u)

variable (𝔫 : StageNumbers C G)

/-- **The gauge fixing `𝗀_j` of a stage** (Core, `def:preparatory-tests`(ii),
`eq:preparatory-gauge`): `z_j^{-(L⁴-1)#𝖯_j} χ_Ax(𝖯_j, V_j) exp(-𝐆(𝖯_j, V_j)/g_j²)` at the datum
`V_j = V^{(m)}_j` of the scale `j`, with `z_j = z(g_j, ε_j)` and the transports of the rule of
`𝔫`: the weight `TransportRule.gaugeFixingWeight` of the step. -/
def stageGaugeFixing (j : ℕ) (hj : j < n) (W : Data G C.toScales) : ℝ :=
  𝔫.𝔱.gaugeFixingWeight j (hj.trans_le ℓ.ord_le) (𝔫.g j) (𝔫.ε j).toReal
    (ℓ.stageGaugePoints P X j hj) (W j)

open Classical in
/-- **The test of the fluctuation field of the label `χ^{(j)}_cpl`** (Core,
`def:preparatory-tests`(iv)): the product, over the cubes `□'` of `𝗌_{j+1}` in
`X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})` (operations of `𝗋_{j+1}`), of the characteristic functions of
`g_j‖A'_j(b)‖ < ϑ_j` for the bonds `b` of `(□'^{∼2})^*` with an end in `Ω_{j+1}`, at the outer
variable `A'_j` of the step `j + 1`. -/
def stageOuterTest (j : ℕ) (hj : j < n) (A : Form1 N (C.cellNum j)) : ℝ :=
  ∏ c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)),
    if ∀ b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c ∩
        C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)),
        ENNReal.ofReal (𝔫.g j * ‖A b.1 b.2‖) < 𝔫.ϑ j then 1 else 0

variable {ℓ P X 𝔫}

omit [CompactSpace G.carrier] in
/-- `ũ` is `u` at the centres of the cells of `T^{(j)}`. -/
@[simp]
theorem stageBlockGauge_centre {j : ℕ} {hj : j < n} (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (y : Site (C.cellNum j)) :
    ℓ.stageBlockGauge P X j hj u ((C.cells j (hj.trans_le ℓ.ord_le).le).centre y) =
      C.extendOne j (hj.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P X j hj) u y :=
  CubeGrid.blockConst_centre ..

omit [CompactSpace G.carrier] in
/-- `ũ` is `id` at the centres of the cells of `T^{(i)}`, `i > j`: they are centres of blocks of
order one of `T^{(j)}`, where `u` is `id` (`Scales.extendOne_centreChild`). -/
theorem stageBlockGauge_centre_of_lt {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {i : ℕ} (hji : j < i) (hi : i ≤ C.k)
    (y : Site (C.cellNum i)) : ℓ.stageBlockGauge P X j hj u ((C.cells i hi).centre y) = 1 := by
  rw [← Scales.centre_cubeOf_centre (S := C.toScales) (hj.trans_le ℓ.ord_le) hi hji y]
  exact (CubeGrid.blockConst_apply ..).trans (Scales.extendOne_centreChild u _)

omit [CompactSpace G.carrier] in
@[simp]
theorem stageBlockGauge_one {j : ℕ} {hj : j < n} :
    ℓ.stageBlockGauge P X j hj (1 : ℓ.stageGaugeSites P X j hj → G.carrier) = 1 := by
  rw [stageBlockGauge, Scales.extendOne_one]
  exact CubeGrid.blockConst_one _

omit [CompactSpace G.carrier] in
theorem stageBlockGauge_mul {j : ℕ} {hj : j < n} (u v : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ℓ.stageBlockGauge P X j hj (u * v) =
      ℓ.stageBlockGauge P X j hj u * ℓ.stageBlockGauge P X j hj v := by
  rw [stageBlockGauge, Scales.extendOne_mul]
  exact CubeGrid.blockConst_mul _ _ _

omit [CompactSpace G.carrier] in
/-- `ũ` is a Borel function of `u`. -/
theorem measurable_stageBlockGauge (j : ℕ) (hj : j < n) :
    Measurable (ℓ.stageBlockGauge (G := G) P X j hj) :=
  (CubeGrid.measurable_blockConst _).comp (Scales.measurable_extendOne _)

omit [CompactSpace G.carrier] in
/-- **On the scale `j` the action is `V_j ↦ V_j^u`.** -/
@[simp]
theorem stageGaugeTransform_apply_self {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    ℓ.stageGaugeTransform P X j hj u W j =
      (W j).gauge (C.extendOne j (hj.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P X j hj) u) := by
  rw [stageGaugeTransform, Data.gauge_apply_of_le _ _ (hj.trans_le ℓ.ord_le).le]
  exact congrArg _ (funext fun y ↦ stageBlockGauge_centre u y)

omit [CompactSpace G.carrier] in
/-- **On the scales `i > j` the action is trivial.** -/
theorem stageGaugeTransform_apply_of_lt {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) {i : ℕ} (hji : j < i) :
    ℓ.stageGaugeTransform P X j hj u W i = W i := by
  by_cases hi : i ≤ C.k
  · rw [stageGaugeTransform, Data.gauge_apply_of_le _ _ hi]
    have h : (fun y ↦ ℓ.stageBlockGauge P X j hj u ((C.cells i hi).centre y)) = 1 :=
      funext fun y ↦ stageBlockGauge_centre_of_lt u hji hi y
    exact (congrArg (W i).gauge h).trans (GField.gauge_one _)
  · exact Data.gauge_apply_of_not_le _ _ hi

omit [CompactSpace G.carrier] in
@[simp]
theorem stageGaugeTransform_one {j : ℕ} {hj : j < n} (W : Data G C.toScales) :
    ℓ.stageGaugeTransform P X j hj 1 W = W := by
  rw [stageGaugeTransform, stageBlockGauge_one, Data.gauge_one]

omit [CompactSpace G.carrier] in
/-- `𝒢_j` acts on data: `(V^v)^u = V^{uv}`. -/
theorem stageGaugeTransform_stageGaugeTransform {j : ℕ} {hj : j < n}
    (u v : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    ℓ.stageGaugeTransform P X j hj u (ℓ.stageGaugeTransform P X j hj v W) =
      ℓ.stageGaugeTransform P X j hj (u * v) W := by
  rw [stageGaugeTransform, stageGaugeTransform, stageGaugeTransform, Data.gauge_gauge,
    stageBlockGauge_mul]

omit [CompactSpace G.carrier] in
/-- **The action of `𝒢_j` is a Borel function of the transformation and the data.** -/
theorem measurable_stageGaugeTransform (j : ℕ) (hj : j < n) :
    Measurable fun p : (ℓ.stageGaugeSites P X j hj → G.carrier) × Data G C.toScales ↦
      ℓ.stageGaugeTransform P X j hj p.1 p.2 :=
  measurable_snd.data_gauge ((measurable_stageBlockGauge (ℓ := ℓ) (P := P) (X := X) j hj).comp
    measurable_fst)

/-- `𝒢_j` commutes with the passage from `V^{(m)}` to `V^{(m+1)}` (`stageNext_gauge`). -/
theorem stageNext_stageGaugeTransform {r : ℝ} (hr : G.IsLogRadius r) {j : ℕ} {hj : j < n}
    (i : ℕ) (hi : i < n) (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    ℓ.stageNext P X hr i hi (ℓ.stageGaugeTransform P X j hj u W) =
      ℓ.stageGaugeTransform P X j hj u (ℓ.stageNext P X hr i hi W) :=
  stageNext_gauge i hi W _

/-- **`𝒢_j` commutes with the passage to the successive data**: `(V^u)^{(m)} = (V^{(m)})^u` for
`u ∈ 𝒢_j`, every `j < n` and every `m` (the proof of `lem:r-decomposition`; `stageData_gauge`). -/
theorem stageData_stageGaugeTransform {r : ℝ} (hr : G.IsLogRadius r) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (V : Data G C.toScales) (m : ℕ) :
    ℓ.stageData P X hr (ℓ.stageGaugeTransform P X j hj u V) m =
      ℓ.stageGaugeTransform P X j hj u (ℓ.stageData P X hr V m) :=
  stageData_gauge V _ m

/-- `𝗀_j ≥ 0`. -/
theorem stageGaugeFixing_nonneg (j : ℕ) (hj : j < n) (W : Data G C.toScales) :
    0 ≤ ℓ.stageGaugeFixing P X 𝔫 j hj W :=
  TransportRule.gaugeFixingWeight_nonneg ..

/-- `𝗀_j` is a Borel function of the data. -/
theorem measurable_stageGaugeFixing (j : ℕ) (hj : j < n) :
    Measurable (ℓ.stageGaugeFixing P X 𝔫 j hj) :=
  (TransportRule.measurable_gaugeFixingWeight ..).comp (measurable_pi_apply j)

/-- **The average of the gauge fixing over `𝒢_j` is one** (Core, `lem:gauge-fixing`,
`eq:gauge-fixing-identity`) where its normalisation `z_j^{(L⁴-1)#𝖯_j}` does not vanish:
`∫_{𝒢_j} 𝗀_j(V^u) du = 1`, with the normalised Haar measure on the values of `u` on `𝖯'_j`. -/
theorem integral_stageGaugeFixing_of_ne_zero {j : ℕ} {hj : j < n} (W : Data G C.toScales)
    (hz : gaugeNormalisation G (𝔫.g j) (𝔫.ε j).toReal ^
      ((C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P X j hj)) ≠ 0) :
    ∫ u, ℓ.stageGaugeFixing P X 𝔫 j hj (ℓ.stageGaugeTransform P X j hj u W)
      ∂(Measure.pi fun _ ↦ haar G) = 1 := by
  simp only [stageGaugeFixing, stageGaugeTransform_apply_self]
  exact 𝔫.𝔱.integral_gaugeFixingWeight_gauge_extendOne hz (W j)

/-- **The average of the gauge fixing over `𝒢_j` is one** (Core, `lem:gauge-fixing`,
`eq:gauge-fixing-identity`), for `ε_j > 0`. -/
theorem integral_stageGaugeFixing {j : ℕ} {hj : j < n} (W : Data G C.toScales)
    (hε : 0 < (𝔫.ε j).toReal) :
    ∫ u, ℓ.stageGaugeFixing P X 𝔫 j hj (ℓ.stageGaugeTransform P X j hj u W)
      ∂(Measure.pi fun _ ↦ haar G) = 1 :=
  integral_stageGaugeFixing_of_ne_zero W (pow_ne_zero _ (gaugeNormalisation_pos G _ hε).ne')

omit [CompactSpace G.carrier] in
theorem stageOuterTest_mem_Icc (j : ℕ) (hj : j < n) (A : Form1 N (C.cellNum j)) :
    ℓ.stageOuterTest X 𝔫 j hj A ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨prod_nonneg fun _ _ ↦ ?_, prod_le_one₀ (fun _ _ ↦ ?_) fun _ _ ↦ ?_⟩ <;>
    split_ifs <;> norm_num

omit [CompactSpace G.carrier] in
/-- `χ^{(j)}_cpl` is a Borel function of the outer variable. -/
theorem measurable_stageOuterTest (j : ℕ) (hj : j < n) :
    Measurable (ℓ.stageOuterTest X 𝔫 j hj) := by
  classical
  refine Finset.measurable_prod _ fun c _ ↦ Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_setOfPred.2 (Measurable.forall fun b ↦ Measurable.imp measurable_const ?_)
  -- elaborated without the expected type: unifying with it unfolds the norm
  have h := ENNReal.measurable_ofReal.comp ((measurable_const (a := 𝔫.g j)).mul
    ((measurable_pi_apply (X := fun _ : Site (C.cellNum j) ↦ Mat) b.2).comp
      (measurable_pi_apply (X := fun _ : Fin 4 ↦ Site (C.cellNum j) → Mat) b.1)).norm)
  exact measurableSet_setOfPred.1 (measurableSet_lt h measurable_const)

/-! ### The tests and the coordinates of a stage -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

open Classical in
/-- **The indicator `𝟏^{(m+1)}_X` of the regularity of the new data** (Core,
`def:preparatory-tests`(i)): the data of `U^{(m+1)}_{n,X}`, formed with
`V^{(m+1)} = stageNext W`, `W = V^{(m)}`, are regular on `X` with the constant `2a_⋆`. -/
def stageRegularIndicator (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) : ℝ :=
  if IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) (2 * P.aStar)
  then 1 else 0

/-- **The factor `φ_m = χ^{(m+1)}_X 𝟏^{(m+1)}_X` of the stage `m`** (Core, `eq:stage-factors`), a
function of the new data `V^{(m+1)}`. -/
def stageFactor (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) : ℝ :=
  hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) *
    hX.stageRegularIndicator hL 𝔫 m hm W

/-- **The reference field `V^{(j)}_X = M^j(U^{(m+1)}_{n,X})` of the stage** (Core,
`def:preparatory-tests`(iii)): the average of the order `j` of the localised configuration of the
next sequence, continued off `X` by the datum `V₀` of its data; the field `evaluationField` of the
localised problem (`stageReferenceField_eq_evaluationField`). -/
def stageReferenceField (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) :
    GField G (C.cellNum (P.oldOrder n + m)) :=
  fieldAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
    ((hX.stageMinimiser hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).extend
      (hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).background)

/-- **The deviation `f'_j` from the reference field** (Core, `def:preparatory-tests`(iii)):
`sup_{b ∈ D*_j} ‖V^{(m)}_j(b) V^{(j)}_X(b)⁻¹ - id‖`, the largest deviation `bondsDeviation` on
`D*_j`. -/
def stageDeviation (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) : ℝ≥0∞ :=
  bondsDeviation (ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
    (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W)

open Classical in
/-- **The test `χ'_j = χ̄(f'_j/(2δ'_j))` of the deviation** (Core, `def:preparatory-tests`(iii)),
with the softness `κ_s`, where `U^{(m+1)}_{n,X}` is defined, and `0` where it is not
(`def:r-operation`(i): each function is zero where a configuration which enters it is not
defined). -/
def stageDeviationTest (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) : ℝ :=
  if hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) then
    softChi 𝔫.κs (hX.stageDeviation hL 𝔫 m hm W / ENNReal.ofReal (2 * P.δ' (P.oldOrder n + m)))
  else 0

open Classical in
/-- **The coordinates `B_j` of the stage** (Core, `def:preparatory-tests`(v)):
`g_j B_j(b) = (1/i) log(V^{(m)}_j(b) V^{(j)}_X(b)⁻¹)` (`bondLog`) at the bonds `b` of `T^{(j)}`
where `U^{(m+1)}_{n,X}` is defined, and `0` where it is not (`def:r-operation`(i)); the Core reads
them on `D*_j` where `χ'_j ≠ 0`. -/
def stageCoordinate (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))) : Mat :=
  if hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) then
    (𝔫.g (P.oldOrder n + m) : ℂ)⁻¹ •
      bondLog (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b
  else 0

open Classical in
/-- **The test `χ'^{(j)}` of the coordinates** (Core, `def:preparatory-tests`(v)): the
characteristic function of `g_j‖B_j(b)‖ < δ'_j` for all `b ∈ D*_j` where `χ'_j ≠ 0`, and `0` where
`χ'_j = 0`; `g_j B_j(b)` is `bondLog`. -/
def stageCoordinateTest (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) : ℝ :=
  if hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 ∧
      ∀ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm,
        ‖bondLog (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b‖ <
          P.δ' (P.oldOrder n + m)
  then 1 else 0

/-- **The factor `ψ_j = χ'_j χ^{(j)}_cpl χ'^{(j)}` of the stage** (Core, `eq:stage-factors`), at the
data `W = V^{(m)}` and the outer variable `A'_j` of the step `j + 1`. -/
def stageTestFactor (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) : ℝ :=
  hX.stageDeviationTest hL 𝔫 m hm W *
    ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm A *
      hX.stageCoordinateTest hL 𝔫 m hm W

/-- **The weight `𝗀_j ψ_j` of the stage** (Core, `def:r-operation`(i)), at the data `W = V^{(m)}`
and the outer variable `A'_j`. -/
def stageWeight (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) : ℝ :=
  ℓ.stageGaugeFixing P.toOperationParams X 𝔫 (P.oldOrder n + m) hm W *
    hX.stageTestFactor hL 𝔫 m hm W A

/-- **The average `θ̄_j = ∫_{𝒢_j} (𝗀_j ψ_j)(V^u) du` of the stage** (Core, `def:r-operation`(i)),
with the normalised Haar measure on the values of `u ∈ 𝒢_j` on `𝖯'_j`.  The outer variable is not
transformed here; it makes no difference, since `𝗀_j ψ_j` reads the norms of its values only
(`IsSmallOld.dependsOnNorms_stageWeight`). -/
def stageGaugeAverage (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) : ℝ :=
  ∫ u, hX.stageWeight hL 𝔫 m hm
      (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W) A
    ∂(Measure.pi fun _ ↦ haar G)

/-! ### Their values -/

/-- **`V^{(j)}_X` is the field `evaluationField` of the localised problem** of the next sequence
under `DomainSeq.MinimiserUniquenessHyp` on it (`stageMinimiser_eq`). -/
theorem stageReferenceField_eq_evaluationField [NeZero N] {m : ℕ} (hm : P.oldOrder n + m < n)
    {B₃ : ℝ} (H : (hX.stageLocalSeq hL 𝔫 (m + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (W : Data G C.toScales) :
    hX.stageReferenceField hL 𝔫 m hm W =
      evaluationField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.𝔱 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) (hX.stageLocalData hL 𝔫 (m + 1)
          (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) := by
  rw [stageReferenceField, hX.stageMinimiser_eq hL 𝔫 H]
  rfl

theorem stageRegularIndicator_mem_Icc (m : ℕ) (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) : hX.stageRegularIndicator hL 𝔫 m hm W ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold stageRegularIndicator
  split_ifs <;> norm_num

/-- **`φ_m ∈ [0, 1]`.** -/
theorem stageFactor_mem_Icc (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) :
    hX.stageFactor hL 𝔫 m hm W ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (hX.cascadeFunction_mem_Icc hL 𝔫 (m + 1) _)
    (hX.stageRegularIndicator_mem_Icc hL 𝔫 m hm W)

theorem stageDeviationTest_mem_Icc (m : ℕ) (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) : hX.stageDeviationTest hL 𝔫 m hm W ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold stageDeviationTest
  split_ifs
  exacts [softChi_mem_Icc .., ⟨le_rfl, zero_le_one⟩]

/-- **`χ'_j` vanishes where `U^{(m+1)}_{n,X}` is not defined.** -/
theorem stageDeviationTest_of_not_isStageRegular {m : ℕ} {hm : P.oldOrder n + m < n}
    {W : Data G C.toScales} (h : ¬hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) :
    hX.stageDeviationTest hL 𝔫 m hm W = 0 := by
  classical
  simp only [stageDeviationTest, h, ↓reduceIte]

theorem stageCoordinateTest_mem_Icc (m : ℕ) (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) : hX.stageCoordinateTest hL 𝔫 m hm W ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold stageCoordinateTest
  split_ifs <;> norm_num

/-- Where `χ'_j` vanishes, so does `χ'^{(j)}`. -/
theorem stageCoordinateTest_of_stageDeviationTest_eq_zero {m : ℕ} {hm : P.oldOrder n + m < n}
    {W : Data G C.toScales} (h : hX.stageDeviationTest hL 𝔫 m hm W = 0) :
    hX.stageCoordinateTest hL 𝔫 m hm W = 0 := by
  classical
  simp [stageCoordinateTest, h]

/-- **`ψ_j` vanishes where `U^{(m+1)}_{n,X}` is not defined.** -/
theorem stageTestFactor_of_not_isStageRegular {m : ℕ} {hm : P.oldOrder n + m < n}
    {W : Data G C.toScales} (h : ¬hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W))
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) : hX.stageTestFactor hL 𝔫 m hm W A = 0 := by
  rw [stageTestFactor, hX.stageDeviationTest_of_not_isStageRegular hL 𝔫 h, zero_mul, zero_mul]

/-- **`𝗀_j ψ_j` vanishes where `U^{(m+1)}_{n,X}` is not defined.** -/
theorem stageWeight_of_not_isStageRegular {m : ℕ} {hm : P.oldOrder n + m < n}
    {W : Data G C.toScales} (h : ¬hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W))
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) : hX.stageWeight hL 𝔫 m hm W A = 0 := by
  rw [stageWeight, hX.stageTestFactor_of_not_isStageRegular hL 𝔫 h, mul_zero]

/-- **`ψ_j ∈ [0, 1]`.** -/
theorem stageTestFactor_mem_Icc (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    hX.stageTestFactor hL 𝔫 m hm W A ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (unitInterval.mul_mem (hX.stageDeviationTest_mem_Icc hL 𝔫 m hm W)
    (stageOuterTest_mem_Icc (ℓ := ℓ) (X := X) (𝔫 := 𝔫) _ hm A))
    (hX.stageCoordinateTest_mem_Icc hL 𝔫 m hm W)

/-- **`θ̄_j ∈ [0, 1]`** (Core, `lem:r-decomposition`, the first assertion): `0 ≤ 𝗀_j ψ_j ≤ 𝗀_j` and
the average of `𝗀_j` over `𝒢_j` is one (`integral_stageGaugeFixing_of_ne_zero`); where `z_j = 0`,
`𝗀_j = 0` (`MeasureTheory.integral_mul_mem_Icc`). -/
theorem stageGaugeAverage_mem_Icc (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    hX.stageGaugeAverage hL 𝔫 m hm W A ∈ Set.Icc (0 : ℝ) 1 := by
  unfold stageGaugeAverage stageWeight
  by_cases hz : gaugeNormalisation G (𝔫.g (P.oldOrder n + m)) (𝔫.ε (P.oldOrder n + m)).toReal ^
      ((C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm)) = 0
  · simp only [stageGaugeFixing, 𝔫.𝔱.gaugeFixingWeight_of_eq_zero hz, zero_mul, integral_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · exact integral_mul_mem_Icc (.of_forall fun u ↦ stageGaugeFixing_nonneg _ hm _)
      (.of_forall fun u ↦ hX.stageTestFactor_mem_Icc hL 𝔫 m hm _ A)
      (integral_stageGaugeFixing_of_ne_zero W hz)

/-! ### Their measurability -/

/-- **`φ_m` is a Borel function of the data `V^{(m)}`.** -/
theorem measurable_stageFactor (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable (hX.stageFactor hL 𝔫 m hm) := by
  classical
  have hnext := measurable_stageNext (ℓ := ℓ) (P := P.toOperationParams) (X := X)
    (hr := 𝔫.cubeTest.hr) (P.oldOrder n + m) hm
  refine ((hX.measurable_cascadeFunction hL 𝔫 (m + 1)).comp hnext).mul ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_isRegularData 𝔫.cubeTest.hr _ _
    (fun i ↦ (hX.measurable_stageLocalData hL 𝔫 (m + 1) i).comp hnext) _

/-- **The averages of `U^{(m)}_{n,X}`, continued by the datum `V₀`, are a Borel function of the
data `W`**: the field `V^{(j)}_X` as a function of the data `W = V^{(m)}`
(`stageEvaluationField`). -/
theorem measurable_fieldAverage_extend_stageMinimiser (m i : ℕ) (hi : i ≤ C.k) :
    Measurable fun W : Data G C.toScales ↦ fieldAverage C.toScales 𝔫.cubeTest.hr i hi
      ((hX.stageMinimiser hL 𝔫 m W).extend (hX.stageLocalData hL 𝔫 m W).background) := by
  have hbg : Measurable fun W : Data G C.toScales ↦ (hX.stageLocalData hL 𝔫 m W).background :=
    (GField.continuous_cast _).measurable.comp (hX.measurable_stageLocalData hL 𝔫 m 0)
  have hE := SupportField.continuous_extend_prod.measurable.comp
    (hbg.prodMk (hX.measurable_stageMinimiser hL 𝔫 m))
  exact (measurable_averagePow G 𝔫.cubeTest.hr C.L _).comp
    ((GField.continuous_cast _).measurable.comp hE)

/-- **`V^{(j)}_X` is a Borel function of the data `V^{(m)}`.** -/
theorem measurable_stageReferenceField (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable (hX.stageReferenceField hL 𝔫 m hm) :=
  (hX.measurable_fieldAverage_extend_stageMinimiser hL 𝔫 (m + 1) _ _).comp
    (measurable_stageNext (ℓ := ℓ) (P := P.toOperationParams) (X := X) (hr := 𝔫.cubeTest.hr)
      (P.oldOrder n + m) hm)

/-- **`f'_j` is a Borel function of the data `V^{(m)}`.** -/
theorem measurable_stageDeviation (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable (hX.stageDeviation hL 𝔫 m hm) :=
  measurable_bondsDeviation (m := C.cellNum (P.oldOrder n + m))
    (measurable_pi_apply (P.oldOrder n + m)) (hX.measurable_stageReferenceField hL 𝔫 m hm) _

/-- **`χ'_j` is a Borel function of the data `V^{(m)}`.** -/
theorem measurable_stageDeviationTest (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable (hX.stageDeviationTest hL 𝔫 m hm) := by
  classical
  exact Measurable.ite ((hX.measurableSet_isStageRegular hL 𝔫 (m + 1)).preimage
      (measurable_stageNext (ℓ := ℓ) (P := P.toOperationParams) (X := X) (hr := 𝔫.cubeTest.hr)
        (P.oldOrder n + m) hm))
    ((measurable_softChi _).comp
      ((hX.measurable_stageDeviation hL 𝔫 m hm).div_const _)) measurable_const

/-- **`χ'^{(j)}` is a Borel function of the data `V^{(m)}`.** -/
theorem measurable_stageCoordinateTest (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable (hX.stageCoordinateTest hL 𝔫 m hm) := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.forall fun b ↦
    Measurable.imp measurable_const ?_))
  · exact measurableSet_setOfPred.1 ((hX.measurable_stageDeviationTest hL 𝔫 m hm)
      (measurableSet_singleton 0).compl)
  · exact measurableSet_setOfPred.1 (measurableSet_lt
      (Measurable.bondLog (V := fun W : Data G C.toScales ↦ W (P.oldOrder n + m))
        (measurable_pi_apply _) (hX.measurable_stageReferenceField hL 𝔫 m hm) b).norm
      measurable_const)

/-- **`ψ_j` is a Borel function of the data `V^{(m)}` and the outer variable.** -/
theorem measurable_stageTestFactor (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable fun p : Data G C.toScales × Form1 N (C.cellNum (P.oldOrder n + m)) ↦
      hX.stageTestFactor hL 𝔫 m hm p.1 p.2 :=
  (((hX.measurable_stageDeviationTest hL 𝔫 m hm).comp measurable_fst).mul
    ((measurable_stageOuterTest _ hm).comp measurable_snd)).mul
    ((hX.measurable_stageCoordinateTest hL 𝔫 m hm).comp measurable_fst)

/-- **`𝗀_j ψ_j` is a Borel function of the data `V^{(m)}` and the outer variable.** -/
theorem measurable_stageWeight (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable fun p : Data G C.toScales × Form1 N (C.cellNum (P.oldOrder n + m)) ↦
      hX.stageWeight hL 𝔫 m hm p.1 p.2 :=
  ((measurable_stageGaugeFixing _ hm).comp measurable_fst).mul
    (hX.measurable_stageTestFactor hL 𝔫 m hm)

/-- **`θ̄_j` is a Borel function of the data `V^{(m)}` and the outer variable.** -/
theorem measurable_stageGaugeAverage (m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable fun p : Data G C.toScales × Form1 N (C.cellNum (P.oldOrder n + m)) ↦
      hX.stageGaugeAverage hL 𝔫 m hm p.1 p.2 := by
  have hq : Measurable fun q : (Data G C.toScales × Form1 N (C.cellNum (P.oldOrder n + m))) ×
      (ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm → G.carrier) ↦
      (q.2, q.1.1) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hT := (measurable_stageGaugeTransform (ℓ := ℓ) (P := P.toOperationParams) (X := X)
    (G := G) _ hm).comp hq
  have h := (hX.measurable_stageWeight hL 𝔫 m hm).comp
    (hT.prodMk (measurable_snd.comp measurable_fst))
  have h' := h.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ ↦ haar G)
  exact h'.measurable

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
