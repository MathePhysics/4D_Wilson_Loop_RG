import CoreLean.GaugeFixing
import CoreLean.WilsonLoop.Core.AxialGauge
import CoreLean.WilsonLoop.Core.RealUnitAverage
import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
import CoreLean.WilsonLoop.Proof.Haar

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
  `CoreLean.GaugeFixing.gauge_fixing`.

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

end Scales

/-! ### The gauge-fixing function -/

variable (G : GaugeGroup N)

/-- **The normalisation of the gauge fixing** (Core, `eq:gauge-normalisation`):
`z(g, ε) = ∫_G χ(‖v - id‖ < ε) exp(-(1 - re tr v)/g²) dv`, upstream's `CoreLean.GaugeFixing.z` for
the normalised Haar measure, the operator norm and the normalised trace. -/
def gaugeNormalisation [CompactSpace G.carrier] (g ε : ℝ) : ℝ :=
  GaugeFixing.z (haar G) (fun v ↦ ‖((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖)
    (fun v ↦ (ntr ((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)).re) g ε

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

end TransportRule

/-! ### The constant of a step -/

variable {G} [CompactSpace G.carrier] (hG : G.LieInput)

/-- **The constant of a step** (Core, `eq:step-constant`):
`E^{(n)}_0(Ω_{n+1}) = #𝖻^*(Ω_{n+1})(dim 𝔤 log g_n + log σ₀) - (L⁴ - 1)#Ω^{(n+1)}_{n+1} log z_n`,
with `z_n = z(g_n, ε_n)`, the bonds `𝖻^*(Ω_{n+1})` of the step (`Scales.stepStarBonds`) and the
points `Ω^{(n+1)}_{n+1}` of `T^{(n+1)}` in `Ω_{n+1}`. -/
def stepConstant (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k) (g ε : ℝ) (Ω : Finset (Site S.size)) :
    ℝ :=
  #(S.stepStarBonds n hn Ω) *
      (Module.finrank ℝ (LieSpace hG) * Real.log g + Real.log (haarDensityZero hG)) -
    (S.L ^ 4 - 1 : ℕ) * #((S.cells (n + 1) hn).pointsIn Ω) * Real.log (gaugeNormalisation G g ε)

end WilsonLoop

end CoreLean
