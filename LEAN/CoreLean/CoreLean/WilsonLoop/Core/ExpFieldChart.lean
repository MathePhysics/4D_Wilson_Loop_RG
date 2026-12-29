module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.GaugeGroup.LogChartContinuity
public import CoreLean.WilsonLoop.Lattice.ConfigFamily

/-!
# The exponential chart of the gauge fields is a local chart at every gauge field

Near a gauge field `V₀` of a lattice, every gauge field is `e^{ip} V₀` (`expField`) for a
`1`-form `p` with values in `𝔤`, `p = (1/i) log(V V₀⁻¹)` (`logField`), continuous in `V` and `0`
at `V₀` (Core `lem:logarithm`).  So a function of the gauge field is continuous at `V₀` as soon as
it is continuous along the chart `p ↦ e^{ip} V₀` at `0`, and the chart is a real analytic family
of gauge fields.  This is the version with values in `G` of upstream's
`AverageHolo.continuousAt_comp_moveC_iff`, whose chart `e^{ip} V₀` with complex `p` leaves `G`: it
turns analyticity along the families of gauge fields (`GField.AnalyticFamilyAt`) into continuity in
the topology of the gauge fields.

## Main statements

* `CoreLean.WilsonLoop.GField.continuous_gauge`: `(V, g) ↦ V^g` is continuous.
* `CoreLean.WilsonLoop.analyticFamilyAt_expField`: the chart is a real analytic family of gauge
  fields.
* `CoreLean.WilsonLoop.continuousAt_logField`: its inverse is continuous at `V₀`.
* `CoreLean.WilsonLoop.eventually_expField_logField`: `e^{i (1/i) log(V V₀⁻¹)} V₀ = V` near `V₀`.
* `CoreLean.WilsonLoop.continuousAt_comp_expField_iff`: **a function of the gauge field is
  continuous at `V₀` if and only if it is continuous along the chart at `0`**.

## References

* Core `lem:logarithm`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A gauge field read on the positive bonds, `V ↦ ((μ, x) ↦ V μ x)`, is continuous. -/
theorem GField.continuous_uncurry : Continuous (Function.uncurry : GField G n → _) :=
  continuous_pi fun b ↦ (continuous_apply b.2).comp (continuous_apply b.1)

/-- **The gauge transformation `(V, g) ↦ V^g` of the gauge fields with values in `G` is
continuous** in the field and the transformation together. -/
theorem GField.continuous_gauge :
    Continuous fun p : GField G n × (Site n → G.carrier) ↦ p.1.gauge p.2 :=
  continuous_pi fun μ ↦ continuous_pi fun x ↦
    (((continuous_apply x).comp continuous_snd).mul
      ((continuous_apply x).comp ((continuous_apply μ).comp continuous_fst))).mul
      ((continuous_apply (x + unit n μ)).comp continuous_snd).inv

/-- **The exponential chart `p ↦ e^{ip} V₀` is continuous** (`LieSpace.continuous_expChartAt`). -/
theorem continuous_expField (V₀ : GField G n) : Continuous (expField hG V₀) :=
  continuous_pi fun μ ↦ continuous_pi fun x ↦
    (continuous_apply (μ, x)).comp (LieSpace.continuous_expChartAt (Function.uncurry V₀))

/-- **The exponential chart is a real analytic family of gauge fields**
(`analyticAt_expField_apply`): its values `e^{ip(b)} V₀(b)` on the positive bonds are real
analytic in `p`. -/
theorem analyticFamilyAt_expField [NeZero n] (V₀ : GField G n)
    (p₀ : Fin 4 × Site n → LieSpace hG) : GField.AnalyticFamilyAt (expField hG V₀) p₀ :=
  fun μ x ↦ analyticAt_expField_apply hG V₀ μ x p₀

/-- **The inverse `V ↦ (1/i) log(V V₀⁻¹)` of the chart is continuous at `V₀`**
(`LieSpace.continuousAt_logChartAt_self`, on the positive bonds). -/
theorem continuousAt_logField (V₀ : GField G n) : ContinuousAt (logField hG V₀) V₀ :=
  (LieSpace.continuousAt_logChartAt_self hG (Function.uncurry V₀)).comp
    (f := Function.uncurry) GField.continuous_uncurry.continuousAt

/-- **The chart inverts its inverse near `V₀`** (Core `lem:logarithm`(ii)): for `V` near `V₀`,
every `V(b) V₀(b)⁻¹` lies in the ball `‖W - 1‖ ≤ r_G` of a logarithm radius, on which
`e^{i (1/i) log (V V₀⁻¹)} V₀ = V` (`expField_logField`). -/
theorem eventually_expField_logField [NeZero n] {r : ℝ} (hr : G.IsLogRadius r) (V₀ : GField G n) :
    ∀ᶠ V in 𝓝 V₀, expField hG V₀ (logField hG V₀ V) = V := by
  have hb (b : Fin 4 × Site n) : ∀ᶠ V in 𝓝 V₀,
      ‖(((V b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ r := by
    have hc : Continuous fun V : GField G n ↦
        ‖(((V b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ :=
      (((Units.continuous_val.comp continuous_subtype_val).comp
        (((continuous_apply b).comp GField.continuous_uncurry).mul continuous_const)).sub
          continuous_const).norm
    refine hc.continuousAt.eventually (Iic_mem_nhds ?_)
    simpa using hr.pos
  filter_upwards [eventually_all.2 hb] with V hV
  exact expField_logField hG hr fun μ x ↦ hV (μ, x)

/-- **A function of the gauge field is continuous at `V₀` if and only if it is continuous along
the exponential chart at `0`** (Core `lem:logarithm`): near `V₀` every gauge field is `e^{ip} V₀`
with `p = (1/i) log(V V₀⁻¹)` continuous in the field and `0` at `V₀` (`continuousAt_logField`,
`eventually_expField_logField`), and the chart is continuous.  The version with values in `G` of
`AverageHolo.continuousAt_comp_moveC_iff`. -/
theorem continuousAt_comp_expField_iff [NeZero n] {r : ℝ} (hr : G.IsLogRadius r) {X : Type*}
    [TopologicalSpace X] {f : GField G n → X} {V₀ : GField G n} :
    ContinuousAt (fun p ↦ f (expField hG V₀ p)) 0 ↔ ContinuousAt f V₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.comp_of_eq (continuous_expField hG V₀).continuousAt (expField_zero hG V₀)⟩
  refine (h.comp_of_eq (continuousAt_logField hG V₀) (logField_self hG V₀)).congr ?_
  filter_upwards [eventually_expField_logField hG hr V₀] with V hV
  simp only [Function.comp_apply, hV]

end CoreLean.WilsonLoop
