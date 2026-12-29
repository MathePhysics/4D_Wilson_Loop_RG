module

public import CoreLean.AverageHolo
public import CoreLean.ChartLog
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsNearOne
public import CoreLean.WilsonLoop.Lattice.ConfigAnalytic
public import CoreLean.WilsonLoop.Lattice.ConfigFamily

/-!
# The moves `e^{iB}U` of configurations and the logarithmic chart

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a configuration `U` by a matrix valued
`1`-form `B` to `e^{iB}U` (`AverageHolo.moveC`), and reads the configurations near `U` in the
chart inverse to the moves, `V ↦ (1/i) Log(V U⁻¹)` (`lem:logarithm`(i)).  This file collects the
analyticity of the moves along analytic families and the chart.

## Main definitions

* `CoreLean.Config.logChart V₀ V`: the exponents `(1/i) Log(V V₀⁻¹)` of `V` relative to `V₀`.

## Main statements

* `CoreLean.AverageHolo.analyticAt_moveC_apply`: the values of `e^{iB(p)} U(p)` are holomorphic
  where those of `U(p)` and the form `B(p)` are.
* `CoreLean.Config.AnalyticFamilyAt.moveC`: a real analytic move of a real analytic family is a
  real analytic family.
* `CoreLean.Config.continuousAt_logChart_apply`: a value of the chart is continuous at every
  configuration whose quotient by `V₀` at that bond lies within `1` of `1`;
  `CoreLean.Config.continuousAt_logChart`: the chart is continuous at its centre;
  `CoreLean.Config.AnalyticFamilyAt.logChart`: the chart of an analytic family is analytic where
  the quotients lie within `1` of `1`.
* `CoreLean.RelativeAverage.eventually_moveC_logChart_eq`: `V = e^{iB(V)} V₀` near `V₀`.

## References

* Core `lem:logarithm`(i), `lem:average-domain`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Analyticity of the moves -/

/-- The values on the positive bonds of `e^{iB(p)} U(p)` are analytic in `p` where those of `U(p)`
and the form `B(p)` are.  This generalises upstream's `RelativeAverage.moveC_analyticAt` (a fixed
configuration, `B(p) = p`). -/
theorem AverageHolo.analyticAt_moveC_apply [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : E → Config N n} {B : E → Form1 N n} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (hB : AnalyticAt ℂ B p₀)
    (σ : Fin 4) (w : Site n) :
    AnalyticAt ℂ (fun p ↦ ((moveC (U p) (B p) σ w : GLN) : Mat)) p₀ := by
  simp only [moveC, Units.val_mul, expU_val]
  exact ((NormedSpace.exp_analytic _).comp_of_eq
    ((hB.form1_apply σ w).fun_const_smul (c := Complex.I)) rfl).mul (hU σ w)

/-- **A real analytic move of a real analytic family is a real analytic family**: the values of
`e^{iB(p)} U(p)` (`AverageHolo.moveC`) are real analytic at `p₀` where those of `U(p)` and the form
`B(p)` are, the moved values being holomorphic in the matrix coordinates of the configuration and
in the form (`AverageHolo.analyticAt_moveC_apply`). -/
theorem Config.AnalyticFamilyAt.moveC [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → Config N n} {B : E → Form1 N n} {p₀ : E}
    (hU : Config.AnalyticFamilyAt U p₀) (hB : AnalyticAt ℝ B p₀) :
    Config.AnalyticFamilyAt (fun p ↦ AverageHolo.moveC (U p) (B p)) p₀ := fun σ w ↦ by
  have h := AverageHolo.analyticAt_moveC_apply (U := fun q : Form1 N n × Form1 N n ↦
    Config.ofForm q.1) (B := Prod.snd) (p₀ := (Config.toForm (U p₀), B p₀))
    (fun σ w ↦ (Config.analyticAt_ofForm_apply_toForm (U p₀) σ w).comp_of_eq analyticAt_fst rfl)
    analyticAt_snd σ w
  have h' := (h.restrictScalars (𝕜 := ℝ)).comp_of_eq
    ((Config.analyticAt_toForm_comp hU).prod hB) rfl
  simpa only [Function.comp_def, Config.ofForm_toForm] using h'

/-! ### The logarithmic chart -/

namespace Config

/-- **The logarithmic chart of the configurations at `V₀`**: the exponents
`B(V) = (1/i) Log(V V₀⁻¹)` of the configurations `V` relative to `V₀`. -/
def logChart (V₀ V : Config N n) : Fin 4 → Site n → Mat :=
  fun μ z ↦ (1 / Complex.I) • LogM (((V μ z * (V₀ μ z)⁻¹ : GLN) : Mat))

/-- The chart at the trivial configuration is the logarithm of the values. -/
@[simp]
theorem logChart_one_apply (V : Config N n) (μ : Fin 4) (z : Site n) :
    logChart 1 V μ z = (1 / Complex.I) • LogM ((V μ z : GLN) : Mat) := by
  simp [logChart]

/-- The quotient `V_μ(z) V₀_μ(z)⁻¹` of a bond is continuous in `V`. -/
theorem continuous_mul_inv_apply (V₀ : Config N n) (μ : Fin 4) (z : Site n) :
    Continuous fun V : Config N n ↦ V μ z * (V₀ μ z)⁻¹ :=
  (continuous_apply_apply μ z).mul continuous_const

/-- The chart vanishes at its centre. -/
@[simp]
theorem logChart_self (V₀ : Config N n) : logChart V₀ V₀ = 0 := by
  funext μ z
  simp [logChart, LogM_one]

/-- **A value of the chart is continuous** at every configuration `V₁` whose quotient
`V₁_μ(z) V₀_μ(z)⁻¹` lies within `1` of `1`, where `Log` is holomorphic (`lem:logarithm`(i)). -/
theorem continuousAt_logChart_apply {V₀ V₁ : Config N n} {μ : Fin 4} {z : Site n}
    (h : ‖((V₁ μ z * (V₀ μ z)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    ContinuousAt (fun V ↦ logChart V₀ V μ z) V₁ := by
  have hc : Continuous fun V : Config N n ↦ ((V μ z * (V₀ μ z)⁻¹ : GLN) : Mat) :=
    Units.continuous_val.comp (continuous_mul_inv_apply V₀ μ z)
  exact ((analyticOnNhd_LogM (N := N) _ h).continuousAt.comp
    (f := fun V : Config N n ↦ ((V μ z * (V₀ μ z)⁻¹ : GLN) : Mat)) hc.continuousAt).const_smul
    (1 / Complex.I)

/-- The chart is continuous at its centre (`lem:logarithm`(i): `Log` is holomorphic near `1`). -/
theorem continuousAt_logChart (V₀ : Config N n) : ContinuousAt (logChart V₀) V₀ :=
  continuousAt_pi.2 fun _ ↦ continuousAt_pi.2 fun _ ↦ continuousAt_logChart_apply (by simp)

/-- **The chart of an analytic family is analytic** (Core, `lem:logarithm`(i): `Log` is
holomorphic on the ball `‖W - 1‖ < 1`): if the values of the family `U` are real analytic at `p₀`
and the quotients `U(p₀)_μ(z) V₀_μ(z)⁻¹` lie within `1` of `1`, the exponents
`(1/i) Log(U(p) V₀⁻¹)` are real analytic at `p₀`.  For gauge fields and `V₀ = U(p₀)` this is
`analyticAt_logField_comp`, which reads the chart of `𝔤`. -/
theorem AnalyticFamilyAt.logChart [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → Config N n} {p₀ : E} (hU : AnalyticFamilyAt U p₀) (V₀ : Config N n)
    (h : ∀ μ z, ‖((U p₀ μ z * (V₀ μ z)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℝ (fun p ↦ Config.logChart V₀ (U p)) p₀ := by
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun z ↦ ?_
  simp only [Config.logChart, Units.val_mul]
  have hq : AnalyticAt ℝ (fun p ↦ ((U p μ z : GLN) : Mat) * (((V₀ μ z)⁻¹ : GLN) : Mat)) p₀ :=
    (hU μ z).mul analyticAt_const
  exact (((analyticOnNhd_LogM (N := N) _ (by simpa using h μ z)).restrictScalars
    (𝕜 := ℝ)).comp_of_eq hq rfl).fun_const_smul (c := (1 / Complex.I : ℂ))

end Config

namespace RelativeAverage

open AverageHolo

/-- **Near `V₀` every configuration is `e^{iB}V₀`** with the exponents of the chart:
`V = moveC V₀ (V₀.logChart V)` where the quotients `V V₀⁻¹` lie in the domain of `Log`
(`exp_LogM`). -/
theorem eventually_moveC_logChart_eq [NeZero n] (V₀ : Config N n) :
    ∀ᶠ V in 𝓝 V₀, moveC V₀ (V₀.logChart V) = V := by
  have h : ∀ μ z, ∀ᶠ V in 𝓝 V₀, ‖((V μ z * (V₀ μ z)⁻¹ : GLN) : Mat) - 1‖ < 1 := fun μ z ↦
    (V₀.continuous_mul_inv_apply μ z).continuousAt.eventually_norm_units_val_sub_one_lt
      (mul_inv_cancel _) one_pos
  filter_upwards [eventually_all.2 fun μ ↦ eventually_all.2 fun z ↦ h μ z] with V hV
  funext μ z
  have hW : expU (LogM ((V μ z * (V₀ μ z)⁻¹ : GLN) : Mat)) = V μ z * (V₀ μ z)⁻¹ :=
    Units.ext (by rw [expU_val, exp_LogM (hV μ z)])
  simp only [moveC, Config.logChart, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul,
    hW, inv_mul_cancel_right]

end RelativeAverage

end CoreLean
