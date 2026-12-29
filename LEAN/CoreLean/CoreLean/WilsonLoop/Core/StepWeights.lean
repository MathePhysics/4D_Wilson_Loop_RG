module

public import CoreLean.GaugeFixing
public import CoreLean.WilsonLoop.Core.AxialGauge
public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.Trace
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# The gauge fixing in the blocks, and the weights of a step

The gauge of a step is fixed in the blocks of order one by a weight and not by a condition
(Core, `def:gauge-fixing`), and its insertion into the integral of a gauge invariant function costs
the number `z(g, ε)^{(L⁴-1)#𝖯}` (`lem:gauge-fixing`). With the density `σ₀` of the Haar measure
at `id` (`CoreLean.WilsonLoop.haarDensityZero`) and the maps `q_c` of the unit lattice, these
numbers make the constant and the factor of the central bonds of a step (`def:step-weights`(iii)).

## Main definitions

* `CoreLean.WilsonLoop.Scales.offCentrePoints`: the set `𝖯' = ⋃_{y ∈ 𝖯} B¹(y) \ {y}` of the
  points of `T^{(n)}` in the blocks of order one of a set `𝖯 ⊂ T^{(n+1)}`, but the centres.
* `CoreLean.WilsonLoop.gaugeNormalisation`: `z(g, ε)` (`eq:gauge-normalisation`).
* `CoreLean.WilsonLoop.TransportRule.gaugeFixingFunction`,
  `CoreLean.WilsonLoop.TransportRule.axialCutoff`: `𝐆(𝖯, V_n)` and `χ_Ax(𝖯, V_n)`
  (`eq:gauge-fixing-function`), for the transports of a transport rule.
* `CoreLean.WilsonLoop.TransportRule.gaugeFixingWeight`: the normalised weight
  `z(g, ε)^{-(L⁴-1)#𝖯} χ_Ax(𝖯, V_n) exp(-𝐆(𝖯, V_n)/g²)` of the gauge fixing.
* `CoreLean.WilsonLoop.Scales.extendOne`: a gauge transformation of `T^{(n)}` which is `id`
  outside `𝖯'`, the extension by `1` (`Function.extend`) of its values on `𝖯'`.
* `CoreLean.WilsonLoop.stepConstant`: `E^{(n)}_0(Ω_{n+1})` (`eq:step-constant`); the factor
  `z^{(n)}` of the central bonds is `CoreLean.WilsonLoop.centralFactor`, defined with the Jacobian
  of the fluctuation coordinates.

## Main results

* `CoreLean.WilsonLoop.Scales.card_offCentrePoints`: `#𝖯' = (L⁴ - 1)#𝖯`;
  `Scales.mem_offCentrePoints_iff_mem_refine`: `𝖯'` is `CubeGrid.refine 𝖯` without the centres.
* `CoreLean.WilsonLoop.TransportRule.integral_axialCutoff_mul_exp`: the insertion of the gauge
  fixing (`lem:gauge-fixing`, `eq:gauge-fixing-identity`), from upstream's
  `CoreLean.GaugeFixing.gauge_fixing`; `TransportRule.integral_gaugeFixingWeight_gauge_extendOne`,
  `TransportRule.integral_gaugeFixingWeight_gauge_extendOne_of_pos`: the average of the normalised
  weight is one, for `ε > 0` by `gaugeNormalisation_pos`: `z(g, ε) > 0`.
* `CoreLean.WilsonLoop.TransportRule.gaugeFixingWeight_le`: the weight is at most
  `z(g, ε)^{-(L⁴-1)#𝖯}`, by `TransportRule.gaugeFixingFunction_nonneg` (`𝐆 ≥ 0`, from
  `GaugeGroup/Trace.lean`) and `TransportRule.axialCutoff_le_one`;
  `TransportRule.axialCutoff_eq_one`: the cutoff is one where the transports are close to `id`;
  `TransportRule.gaugeFixingWeight_union`: the weight is multiplicative in the set of points.
* `CoreLean.WilsonLoop.exp_stepConstant`: `e^{E₀} = g^{dim 𝔤 #𝖻^*} σ₀^{#𝖻^*} z(g, ε)^{-(L⁴-1)#Γ}`,
  with the points `Γ` of `T^{(n+1)}` in `Ω_{n+1}`.
* `CoreLean.WilsonLoop.Scales.ofFun_extendOne_mem_trivialOff`: `extendOne u` is a gauge
  transformation of the points of `𝖯'`.
* `CoreLean.WilsonLoop.CubeGrid.measurable_blockConst`,
  `CoreLean.WilsonLoop.CubeGrid.continuous_blockConst`: the block-constant lift `ũ` of a gauge
  transformation is a Borel and a continuous function of it.

## Implementation notes

* The transports `V_n(y, x)` are those of an arbitrary `CoreLean.WilsonLoop.TransportRule`
  (the Core takes the mean transports of `def:group-mean`(ii)); the identity uses only their
  covariance and their triviality at the centres. A transport rule is total, so the hypothesis of
  `lem:gauge-fixing` that the transports `V^u_n(y, x)` are defined is void here.
* `𝖯'` is a set of points `Site (S.cellNum n)` of `T^{(n)}`, the type of the arguments of the
  transports, and not of `(S.cells n _).Idx`, the type of `CubeGrid.refine` and
  `CubeGrid.children`: the two types agree only after unfolding `Scales.cells`, and terms which
  mix them cannot be rewritten.  The relation to `CubeGrid.refine` is
  `Scales.mem_offCentrePoints_iff_mem_refine`, and the count uses `Scales.card_children_cells_succ`.
* `𝐆(𝖯, V_n)` and `χ_Ax(𝖯, V_n)` are written as a sum and a product over `𝖯'`; the Core's double
  sum over `y ∈ 𝖯` and `x ∈ B¹(y) \ {y}` is the same, the blocks being disjoint.
* `z(g, ε)` is defined for all real `g` and `ε`; the Core takes `g > 0` and `0 < ε ≤ r_G`.
* `tr` is the normalised trace `CoreLean.ntr` (Core, `def:group`), and `‖·‖` the operator norm.
* `z^{(n)}` (`CoreLean.WilsonLoop.centralFactor`) is defined on the unit lattice, for a
  configuration `V` and a set of bonds of the block lattice; at a step these are the field of the
  data of `lem:old-tests`(ii) and `𝖼(Ω_{n+1})`.
* The function `ζ(Ω^c_{n+1})` of `def:step-weights`(i) and the test functions of (ii) are not
  defined here: they need the soft characteristic functions `χ(·; f, t)` of `def:step-regions`(v).

## References

* Core, `def:gauge-fixing`, `lem:gauge-fixing`, `def:step-weights`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open GaugeGroup

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The points of the blocks but the centres -/

namespace Scales

variable (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The points `𝖯' = ⋃_{y ∈ 𝖯} B¹(y) \ {y}`** (Core, `lem:gauge-fixing`) of `T^{(n)}` in the
blocks of order one of the points of a set `𝖯 ⊂ T^{(n+1)}`, but the centres of the blocks. -/
def offCentrePoints (P : Finset (S.cells (n + 1) hn).Idx) : Finset (Site (S.cellNum n)) :=
  univ.filter fun z ↦ CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∈ P ∧
    S.blockCentre n hn z ≠ z

variable {S n hn}

theorem mem_offCentrePoints {P : Finset (S.cells (n + 1) hn).Idx} {z : Site (S.cellNum n)} :
    z ∈ S.offCentrePoints n hn P ↔
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∈ P ∧
        S.blockCentre n hn z ≠ z := by
  simp [offCentrePoints]

/-- `𝖯'` is `CubeGrid.refine 𝖯`, the points of the blocks of `𝖯`, without the centres. -/
theorem mem_offCentrePoints_iff_mem_refine {P : Finset (S.cells (n + 1) hn).Idx}
    {z : Site (S.cellNum n)} :
    z ∈ S.offCentrePoints n hn P ↔
      z ∈ CubeGrid.refine (S.cells n (by omega)) (S.cells (n + 1) hn) P ∧
        S.blockCentre n hn z ≠ z :=
  mem_offCentrePoints.trans (and_congr_left' CubeGrid.mem_refine.symm)

/-- `𝖯'` grows with `𝖯`. -/
@[gcongr]
theorem offCentrePoints_mono {P Q : Finset (S.cells (n + 1) hn).Idx} (h : P ⊆ Q) :
    S.offCentrePoints n hn P ⊆ S.offCentrePoints n hn Q := fun _ hz ↦
  mem_offCentrePoints.2 ⟨h (mem_offCentrePoints.1 hz).1, (mem_offCentrePoints.1 hz).2⟩

/-- The points of `𝖯'` for a union `𝖯 ∪ 𝖰` are those for `𝖯` and those for `𝖰`. -/
theorem offCentrePoints_union (P Q : Finset (S.cells (n + 1) hn).Idx) :
    S.offCentrePoints n hn (P ∪ Q) = S.offCentrePoints n hn P ∪ S.offCentrePoints n hn Q := by
  ext z
  simp only [mem_offCentrePoints, mem_union, or_and_right]

/-- The points of `𝖯'` for disjoint sets are disjoint. -/
theorem disjoint_offCentrePoints {P Q : Finset (S.cells (n + 1) hn).Idx} (h : Disjoint P Q) :
    Disjoint (S.offCentrePoints n hn P) (S.offCentrePoints n hn Q) :=
  disjoint_left.2 fun _ hz hz' ↦
    disjoint_left.1 h (mem_offCentrePoints.1 hz).1 (mem_offCentrePoints.1 hz').1

/-- The centres of the blocks are not points of `𝖯'`. -/
theorem blockCentre_notMem_offCentrePoints (P : Finset (S.cells (n + 1) hn).Idx)
    (z : Site (S.cellNum n)) : S.blockCentre n hn z ∉ S.offCentrePoints n hn P := by
  simp [mem_offCentrePoints]

/-- `𝖯'` is the union over `y ∈ 𝖯` of the block `B¹(y)` without its centre. -/
theorem offCentrePoints_eq_biUnion (P : Finset (S.cells (n + 1) hn).Idx) :
    S.offCentrePoints n hn P = P.biUnion fun y ↦
      (univ.filter fun z ↦
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = y).erase
        (S.centreChild n hn y) := by
  ext z
  simp only [mem_offCentrePoints, mem_biUnion, mem_erase, mem_filter, mem_univ, true_and,
    blockCentre_eq_centreChild]
  constructor
  · rintro ⟨hP, hz⟩
    exact ⟨_, hP, Ne.symm hz, rfl⟩
  · rintro ⟨y, hy, hz, rfl⟩
    exact ⟨hy, Ne.symm hz⟩

/-- **`#𝖯' = (L⁴ - 1)#𝖯`**: each block of order one has `L⁴` points
(`card_children_cells_succ`), one of which is its centre, and the blocks are disjoint. -/
theorem card_offCentrePoints (P : Finset (S.cells (n + 1) hn).Idx) :
    #(S.offCentrePoints n hn P) = (S.L ^ 4 - 1) * #P := by
  rw [offCentrePoints_eq_biUnion, card_biUnion, sum_const_nat, mul_comm]
  · intro y _
    rw [card_erase_of_mem (by simp [parent_centreChild])]
    exact congrArg (· - 1) (card_children_cells_succ hn y)
  · intro y _ y' _ hyy'
    refine disjoint_left.2 fun z hz hz' ↦ hyy' ?_
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hz hz'
    exact hz.2.symm.trans hz'.2

variable {α : Type*} [One α]

variable (S n hn) in
/-- **A gauge transformation of `T^{(n)}` which is `id` outside `𝖯'`**, from its values `u` on
`𝖯'`: the extension `Function.extend` of `u` by `1`. -/
abbrev extendOne (P : Finset (S.cells (n + 1) hn).Idx) (u : S.offCentrePoints n hn P → α) :
    Site (S.cellNum n) → α :=
  Function.extend Subtype.val u 1

theorem extendOne_apply_coe {P : Finset (S.cells (n + 1) hn).Idx}
    (u : S.offCentrePoints n hn P → α) (x : S.offCentrePoints n hn P) :
    S.extendOne n hn P u x = u x :=
  Subtype.val_injective.extend_apply u 1 x

/-- The extension is `id` at the centres of the blocks. -/
@[simp]
theorem extendOne_blockCentre {P : Finset (S.cells (n + 1) hn).Idx}
    (u : S.offCentrePoints n hn P → α) (z : Site (S.cellNum n)) :
    S.extendOne n hn P u (S.blockCentre n hn z) = 1 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦
    blockCentre_notMem_offCentrePoints P z (ha ▸ a.2)

/-- The extension is `id` at the centre `centreChild y` of every block of order one. -/
@[simp]
theorem extendOne_centreChild {P : Finset (S.cells (n + 1) hn).Idx}
    (u : S.offCentrePoints n hn P → α) (y : (S.cells (n + 1) hn).Idx) :
    S.extendOne n hn P u (S.centreChild n hn y) = 1 := by
  conv_lhs => rw [← parent_centreChild hn y, ← blockCentre_eq_centreChild]
  exact extendOne_blockCentre u _

/-- The extension of the trivial values is trivial. -/
@[simp]
theorem extendOne_one {P : Finset (S.cells (n + 1) hn).Idx} :
    S.extendOne n hn P (1 : S.offCentrePoints n hn P → α) = 1 := by
  funext x
  by_cases hx : ∃ a : S.offCentrePoints n hn P, a.1 = x
  · obtain ⟨a, rfl⟩ := hx
    exact extendOne_apply_coe _ a
  · exact Function.extend_apply' _ _ _ hx

/-- The extension is multiplicative. -/
theorem extendOne_mul {β : Type*} [MulOneClass β] {P : Finset (S.cells (n + 1) hn).Idx}
    (u v : S.offCentrePoints n hn P → β) :
    S.extendOne n hn P (u * v) = S.extendOne n hn P u * S.extendOne n hn P v := by
  funext x
  by_cases hx : ∃ a : S.offCentrePoints n hn P, a.1 = x
  · obtain ⟨a, rfl⟩ := hx
    simp only [Pi.mul_apply, extendOne_apply_coe]
  · simp only [Pi.mul_apply, Function.extend_apply' _ _ _ hx, Pi.one_apply, mul_one]

/-- The extension is a Borel function of the values. -/
theorem measurable_extendOne [MeasurableSpace α] (P : Finset (S.cells (n + 1) hn).Idx) :
    Measurable (S.extendOne n hn P (α := α)) := by
  refine Measurable.of_eval fun x ↦ ?_
  by_cases hx : ∃ a : S.offCentrePoints n hn P, a.1 = x
  · obtain ⟨a, rfl⟩ := hx
    simp only [extendOne_apply_coe]
    exact measurable_pi_apply a
  · simp only [Function.extend_apply' _ _ _ hx]
    exact measurable_const

/-- The extension is `1` off `𝖯'`. -/
theorem extendOne_apply_of_notMem {P : Finset (S.cells (n + 1) hn).Idx}
    (u : S.offCentrePoints n hn P → α) {x : Site (S.cellNum n)}
    (hx : x ∉ S.offCentrePoints n hn P) : S.extendOne n hn P u x = 1 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨a, rfl⟩
  exact hx a.2

/-- **The gauge transformation `extendOne u` is trivial off `𝖯'`**: it is a gauge transformation of
the points of `𝖯'`. -/
theorem ofFun_extendOne_mem_trivialOff {β : Type*} [Group β] (P : Finset (S.cells (n + 1) hn).Idx)
    (u : S.offCentrePoints n hn P → β) :
    GaugeTransform.ofFun (S.extendOne n hn P u) ∈
      GaugeTransform.trivialOff (S.offCentrePoints n hn P : Set (Site (S.cellNum n))) :=
  GaugeTransform.mem_trivialOff.2 fun _ hx ↦ extendOne_apply_of_notMem u hx

end Scales

namespace CubeGrid

variable {n : ℕ} (g : CubeGrid n) {K : Type*}

/-- The function constant on the cubes is a Borel function of its values on the cubes. -/
theorem measurable_blockConst [MeasurableSpace K] : Measurable (g.blockConst (K := K)) :=
  Measurable.of_eval fun x ↦ measurable_pi_apply (g.cubeOf x)

/-- The function constant on the cubes is a continuous function of its values on the cubes. -/
theorem continuous_blockConst [TopologicalSpace K] : Continuous (g.blockConst (K := K)) :=
  continuous_pi fun x ↦ continuous_apply (g.cubeOf x)

end CubeGrid

/-! ### The gauge-fixing function -/

variable (G : GaugeGroup N)

/-- **The normalisation of the gauge fixing** (Core, `eq:gauge-normalisation`):
`z(g, ε) = ∫_G χ(‖v - id‖ < ε) exp(-(1 - re tr v)/g²) dv`, upstream's `CoreLean.GaugeFixing.z` for
the normalised Haar measure, the operator norm and the normalised trace. -/
def gaugeNormalisation [CompactSpace G.carrier] (g ε : ℝ) : ℝ :=
  GaugeFixing.z (haar G) (fun v ↦ ‖((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖)
    (fun v ↦ (ntr ((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)).re) g ε

/-- `z(g, ε) ≥ 0`: it is the integral of a nonnegative function. -/
theorem gaugeNormalisation_nonneg [CompactSpace G.carrier] (g ε : ℝ) :
    0 ≤ gaugeNormalisation G g ε :=
  integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _

/-- **`z(g, ε) > 0` for `ε > 0`**: the integrand is positive on the open neighbourhood
`{‖v - id‖ < ε}` of `id`, whose Haar measure is positive. -/
theorem gaugeNormalisation_pos [CompactSpace G.carrier] (g : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < gaugeNormalisation G g ε := by
  set U := {v : G.carrier | ‖((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ < ε}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hc : Continuous fun v : G.carrier ↦
      Real.exp (-(1 / g ^ 2) * (1 - (ntr ((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)).re)) := by
    unfold ntr
    fun_prop
  have hint := (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (μ := haar G) hU.measurableSet
  unfold gaugeNormalisation GaugeFixing.z
  refine (integral_pos_iff_support_of_nonneg
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _) hint).2 ?_
  refine (hU.measure_pos (haar G) ⟨1, by simpa [U] using hε⟩).trans_le (measure_mono ?_)
  intro v hv
  rw [Function.mem_support, Set.indicator_of_mem hv]
  exact (Real.exp_pos _).ne'

namespace TransportRule

variable {G} {S : Scales} (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The gauge-fixing function** (Core, `eq:gauge-fixing-function`):
`𝐆(𝖯, V_n) = Σ_{y ∈ 𝖯} Σ_{x ∈ B¹(y), x ≠ y} (1 - re tr V_n(y, x))`, with the transports
`V_n(y, x)` of the rule `𝔱`. -/
def gaugeFixingFunction (P : Finset (S.cells (n + 1) hn).Idx) (V : GField G (S.cellNum n)) : ℝ :=
  ∑ z ∈ S.offCentrePoints n hn P,
    (1 - (ntr (((𝔱.transport n hn V z : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)).re)

/-- **The cutoff of the axial gauge** (Core, `eq:gauge-fixing-function`):
`χ_Ax(𝖯, V_n) = Π_{y ∈ 𝖯} Π_{x ∈ B¹(y), x ≠ y} χ(‖V_n(y, x) - id‖ < ε)`, with the transports
`V_n(y, x)` of the rule `𝔱`. -/
def axialCutoff (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx) (V : GField G (S.cellNum n)) : ℝ :=
  ∏ z ∈ S.offCentrePoints n hn P,
    Set.indicator {v : G.carrier | ‖((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ < ε} 1
      (𝔱.transport n hn V z)

/-- `χ_Ax(𝖯, V_n) ≥ 0`. -/
theorem axialCutoff_nonneg (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) : 0 ≤ 𝔱.axialCutoff n hn ε P V :=
  prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- **`𝐆(𝖯, V_n) ≥ 0`**: each term `1 - re tr V_n(y, x)` is nonnegative
(`GaugeGroup.re_ntr_le_one`). -/
theorem gaugeFixingFunction_nonneg (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) : 0 ≤ 𝔱.gaugeFixingFunction n hn P V :=
  sum_nonneg fun _ _ ↦ sub_nonneg.2 (GaugeGroup.re_ntr_le_one _)

/-- `χ_Ax(𝖯, V_n) ≤ 1`: a product of indicators. -/
theorem axialCutoff_le_one (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) : 𝔱.axialCutoff n hn ε P V ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    fun _ _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _

/-- `χ_Ax(𝖯, V_n) = 1` where every transport `V_n(y, x)` from the centre of a block of `𝖯` to a
point `x` of `𝖯'` is within `ε` of `id`. -/
theorem axialCutoff_eq_one {ε : ℝ} {P : Finset (S.cells (n + 1) hn).Idx}
    {V : GField G (S.cellNum n)}
    (h : ∀ z ∈ S.offCentrePoints n hn P,
      ‖(((𝔱.transport n hn V z : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ < ε) :
    𝔱.axialCutoff n hn ε P V = 1 :=
  prod_eq_one fun z hz ↦ Set.indicator_of_mem (h z hz) _

/-- The gauge-fixing function is a Borel function of the field. -/
theorem measurable_gaugeFixingFunction (P : Finset (S.cells (n + 1) hn).Idx) :
    Measurable (𝔱.gaugeFixingFunction n hn P) := by
  refine Finset.measurable_sum _ fun z _ ↦ measurable_const.sub ?_
  have hc : Continuous fun v : G.carrier ↦
      (ntr (((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat))).re := by
    unfold ntr
    fun_prop
  exact hc.measurable.comp (𝔱.measurable_transport n hn z)

/-- The cutoff of the axial gauge is a Borel function of the field. -/
theorem measurable_axialCutoff (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx) :
    Measurable (𝔱.axialCutoff n hn ε P) := by
  refine Finset.measurable_prod _ fun z _ ↦ (measurable_const.indicator ?_).comp
    (𝔱.measurable_transport n hn z)
  exact (isOpen_lt (by fun_prop) continuous_const).measurableSet

variable {n hn}

/-- After a gauge transformation which is `id` outside `𝖯'` (`Scales.extendOne`) the transport
from the centre of a block to a point `x` of `𝖯'` is `V_n(y, x)u(x)⁻¹`. -/
theorem transport_gauge_extendOne (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) (u : S.offCentrePoints n hn P → G.carrier)
    (x : S.offCentrePoints n hn P) :
    𝔱.transport n hn (V.gauge (S.extendOne n hn P u)) x =
      𝔱.transport n hn V x * (u x)⁻¹ := by
  rw [𝔱.transport_gauge, Scales.extendOne_blockCentre, Scales.extendOne_apply_coe, one_mul]

variable [CompactSpace G.carrier]

/-- **The insertion of the gauge fixing** (Core, `lem:gauge-fixing`, `eq:gauge-fixing-identity`):
for a set `𝖯 ⊂ T^{(n+1)}` and a gauge field `V_n` of `T^{(n)}`,
`∫ χ_Ax(𝖯, V^u_n) exp(-𝐆(𝖯, V^u_n)/g²) Π_{x ∈ 𝖯'} du(x) = z(g, ε)^{(L⁴-1)#𝖯}`, the gauge
transformations `u` being `id` outside `𝖯'` (`Scales.extendOne`) and the integral
being over their values on `𝖯'` with the normalised Haar measure. -/
theorem integral_axialCutoff_mul_exp (g ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    ∫ u : S.offCentrePoints n hn P → G.carrier,
        𝔱.axialCutoff n hn ε P (V.gauge (S.extendOne n hn P u)) *
          Real.exp (-(1 / g ^ 2) *
            𝔱.gaugeFixingFunction n hn P (V.gauge (S.extendOne n hn P u)))
        ∂(Measure.pi fun _ ↦ haar G) =
      gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P) := by
  have h := GaugeFixing.gauge_fixing (haar G)
    (fun v ↦ ‖((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖)
    (fun v ↦ (ntr ((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)).re) g ε
    (fun x : S.offCentrePoints n hn P ↦ 𝔱.transport n hn V x)
  rw [Fintype.card_coe, Scales.card_offCentrePoints] at h
  rw [gaugeNormalisation, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [axialCutoff, gaugeFixingFunction, ← prod_coe_sort (S.offCentrePoints n hn P),
    ← sum_coe_sort (S.offCentrePoints n hn P), transport_gauge_extendOne]
  rfl

/-- **The normalised weight of the gauge fixing** (Core, `def:step-weights`(i),
`eq:preparatory-gauge`):
`z(g, ε)^{-(L⁴-1)#𝖯} χ_Ax(𝖯, V_n) exp(-𝐆(𝖯, V_n)/g²)`, whose average over the gauge
transformations which are `id` outside `𝖯'` is one (`integral_gaugeFixingWeight_gauge_extendOne`).
The gauge fixings `𝗀_j` of the stages of the operation `𝐑` (`Label.stageGaugeFixing`) are of this
form. -/
def gaugeFixingWeight (n : ℕ) (hn : n + 1 ≤ S.k) (g ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) : ℝ :=
  (gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P))⁻¹ *
    (𝔱.axialCutoff n hn ε P V * Real.exp (-(1 / g ^ 2) * 𝔱.gaugeFixingFunction n hn P V))

/-- The weight of the gauge fixing is nonnegative. -/
theorem gaugeFixingWeight_nonneg (g ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) : 0 ≤ 𝔱.gaugeFixingWeight n hn g ε P V :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g ε) _))
    (mul_nonneg (𝔱.axialCutoff_nonneg ..) (Real.exp_pos _).le)

/-- **The weight of the gauge fixing is at most `z(g, ε)^{-(L⁴-1)#𝖯}`**: `χ_Ax ≤ 1` and
`𝐆 ≥ 0`. -/
theorem gaugeFixingWeight_le (g ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingWeight n hn g ε P V ≤ (gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P))⁻¹ := by
  refine mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g ε) _)) ?_
  refine (mul_le_mul (𝔱.axialCutoff_le_one ..) (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le
    zero_le_one).trans_eq (one_mul 1)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
    (𝔱.gaugeFixingFunction_nonneg ..)

/-- **The weight of the gauge fixing is multiplicative in the set of points**: the weight of a
disjoint union `𝖯 ∪ 𝖰` is the product of the weights of `𝖯` and `𝖰`, for all `g` and `ε` (Core, the
proof of `thm:step-identity`, "The grouping by the new region"). -/
theorem gaugeFixingWeight_union (g ε : ℝ) {P Q : Finset (S.cells (n + 1) hn).Idx}
    (h : Disjoint P Q) (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingWeight n hn g ε (P ∪ Q) V =
      𝔱.gaugeFixingWeight n hn g ε P V * 𝔱.gaugeFixingWeight n hn g ε Q V := by
  have h' := Scales.disjoint_offCentrePoints h
  simp only [gaugeFixingWeight, axialCutoff, gaugeFixingFunction, Scales.offCentrePoints_union,
    prod_union h', sum_union h', card_union_of_disjoint h, mul_add, pow_add, Real.exp_add, mul_inv]
  ring

/-- The weight of the gauge fixing is a Borel function of the field. -/
theorem measurable_gaugeFixingWeight (g ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx) :
    Measurable (𝔱.gaugeFixingWeight n hn g ε P) :=
  measurable_const.mul ((𝔱.measurable_axialCutoff _ _ ε P).mul
    (Real.measurable_exp.comp (measurable_const.mul (𝔱.measurable_gaugeFixingFunction _ _ P))))

/-- **The average of the weight of the gauge fixing is one** (Core, `lem:gauge-fixing`,
`eq:gauge-fixing-identity`) where its normalisation `z(g, ε)^{(L⁴-1)#𝖯}` does not vanish: the
average over the values on `𝖯'` of the gauge transformations which are `id` outside `𝖯'`, with the
normalised Haar measure.  Where the normalisation vanishes the weight is `0`. -/
theorem integral_gaugeFixingWeight_gauge_extendOne {g ε : ℝ} {P : Finset (S.cells (n + 1) hn).Idx}
    (hz : gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P) ≠ 0) (V : GField G (S.cellNum n)) :
    ∫ u : S.offCentrePoints n hn P → G.carrier,
        𝔱.gaugeFixingWeight n hn g ε P (V.gauge (S.extendOne n hn P u))
        ∂(Measure.pi fun _ ↦ haar G) = 1 := by
  simp only [gaugeFixingWeight]
  rw [integral_const_mul, 𝔱.integral_axialCutoff_mul_exp, inv_mul_cancel₀ hz]

/-- **The average of the weight of the gauge fixing is one** for `ε > 0`
(`gaugeNormalisation_pos`). -/
theorem integral_gaugeFixingWeight_gauge_extendOne_of_pos (g : ℝ) {ε : ℝ} (hε : 0 < ε)
    (P : Finset (S.cells (n + 1) hn).Idx) (V : GField G (S.cellNum n)) :
    ∫ u : S.offCentrePoints n hn P → G.carrier,
        𝔱.gaugeFixingWeight n hn g ε P (V.gauge (S.extendOne n hn P u))
        ∂(Measure.pi fun _ ↦ haar G) = 1 :=
  𝔱.integral_gaugeFixingWeight_gauge_extendOne
    (pow_ne_zero _ (gaugeNormalisation_pos G g hε).ne') V

/-- Where the normalisation vanishes the weight of the gauge fixing is `0`. -/
theorem gaugeFixingWeight_of_eq_zero {g ε : ℝ} {P : Finset (S.cells (n + 1) hn).Idx}
    (hz : gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P) = 0) (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingWeight n hn g ε P V = 0 := by
  simp [gaugeFixingWeight, hz]

end TransportRule

/-! ### The constant of a step -/

variable {G} [CompactSpace G.carrier] (hG : G.LieInput)

/-- **The constant of a step** (Core, `eq:step-constant`):
`E^{(n)}_0(Ω_{n+1}) = #𝖻^*(Ω_{n+1})(dim 𝔤 log g_n + log σ₀) - (L⁴ - 1)#Ω^{(n+1)}_{n+1} log z_n`,
with `z_n = z(g_n, ε_n)`, the constant of a bond (`haarBondConstant`), the bonds `𝖻^*(Ω_{n+1})` of
the step (`Scales.stepStarBonds`) and the points `Ω^{(n+1)}_{n+1}` of `T^{(n+1)}` in `Ω_{n+1}`. -/
def stepConstant (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k) (g ε : ℝ) (Ω : Finset (Site S.size)) :
    ℝ :=
  #(S.stepStarBonds n hn Ω) * haarBondConstant hG g -
    (S.L ^ 4 - 1 : ℕ) * #((S.cells (n + 1) hn).pointsIn Ω) * Real.log (gaugeNormalisation G g ε)

/-- **The exponential of the constant of a step** (Core, `eq:step-constant`), for `g > 0` and
`z(g, ε) > 0`: `e^{E₀} = g^{dim 𝔤 #𝖻^*(Ω)} σ₀^{#𝖻^*(Ω)} z(g, ε)^{-(L⁴-1)#Ω^{(n+1)}}`. -/
theorem exp_stepConstant (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k) {g ε : ℝ} (hg : 0 < g)
    (hz : 0 < gaugeNormalisation G g ε) (Ω : Finset (Site S.size)) :
    Real.exp (stepConstant hG S n hn g ε Ω) =
      g ^ (#(S.stepStarBonds n hn Ω) * Module.finrank ℝ (LieSpace hG)) *
        haarDensityZero hG ^ #(S.stepStarBonds n hn Ω) *
        (gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #((S.cells (n + 1) hn).pointsIn Ω)))⁻¹ := by
  rw [stepConstant, Real.exp_sub, div_eq_mul_inv, Real.exp_nat_mul, exp_haarBondConstant hG hg,
    mul_pow, ← pow_mul, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log hz,
    mul_comm (Module.finrank ℝ (LieSpace hG))]

end WilsonLoop

end CoreLean
