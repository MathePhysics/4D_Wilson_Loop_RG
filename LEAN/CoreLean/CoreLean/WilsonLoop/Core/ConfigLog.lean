module

public import CoreLean.AverageHoloLogRel
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The logarithm of a configuration

The field `(1/i) log U` of a configuration `U` of the lattice, bond by bond, projected on `𝔤`
(`configLog`): for `U` with values in `G` near `1` it is the exponential chart of `U`, so that
`e^{i log U} = U` (`toConfig_expField_configLog`), and it is real analytic along a real analytic
family of configurations through `1` (`analyticAt_configLog`).  The logarithmic coordinates of the
configurations of the Supplement (`S-sec:symbols`, the coordinates `e^{iηA}U` of the core; the lift
`B_0 = a₀𝓗_k` of `S-lem:level-lift`) are `configLog` of a configuration.

## Main definitions

* `configLog hG U`: the field `(1/i) log U` of a configuration, projected on `𝔤` bond by bond.

## Main statements

* `configLog_eq_proj_logRel`: `configLog` is the projection of upstream's `logRel 1`.
* `configLog_one`, `configLog_translate`, `configLog_cast`: `log 1 = 0`; the logarithm commutes
  with the translations and with the transport of the sizes.
* `toConfig_expField_configLog`, `configLog_moveC_one_apply`: `e^{i log U} = U` for `U` with
  values in `G` near `1`, and `log e^{iX} = X` projected on `𝔤` for `‖X‖ < log 2`.
* `analyticAt_configLog`: the logarithm is real analytic along a real analytic family through `1`.

## References

* Core `lem:logarithm`; Supplement `S-sec:symbols`, `S-lem:level-lift`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The logarithm of a configuration -/

section ConfigLog

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The logarithm of a configuration**, bond by bond: `(1/i) log U_μ(x)` (`LogM`), projected on
`𝔤` (`LieSpace.proj`).  It is total, and for `U` with values in `G` near `1` it is the chart
`LieSpace.logChart` of `U`, so that `e^{i log U} = U` (`toConfig_expField_configLog`). -/
def configLog (U : Config N n) : Fin 4 × Site n → LieSpace hG :=
  fun b ↦ LieSpace.proj hG ((1 / Complex.I : ℂ) • LogM ((U b.1 b.2 : GLN) : Mat))

theorem configLog_apply (U : Config N n) (b : Fin 4 × Site n) :
    configLog hG U b = LieSpace.proj hG ((1 / Complex.I : ℂ) • LogM ((U b.1 b.2 : GLN) : Mat)) :=
  rfl

/-- **The logarithm of a configuration is the projection on `𝔤` of upstream's exponent relative
to `1`** (`RetainedUnit.logRel`). -/
theorem configLog_eq_proj_logRel (U : Config N n) (b : Fin 4 × Site n) :
    configLog hG U b = LieSpace.proj hG (RetainedUnit.logRel 1 U b.1 b.2) := by
  simp [configLog, RetainedUnit.logRel]

/-- `log 1 = 0`. -/
@[simp]
theorem configLog_one : configLog hG (1 : Config N n) = 0 := by
  funext b
  simp [configLog, LogM_one]

/-- **The logarithm commutes with the translations**: `log (θ_t U) = θ_t (log U)` for the
translations of the configurations (`StraightExtension.translate`) and of the fields
(`LatticeSymm.translation`). -/
theorem configLog_translate [NeZero n] (U : Config N n) (t : Site n) :
    configLog hG (StraightExtension.translate U t) =
      (LatticeSymm.translation t).fieldEquiv (LieSpace hG) (configLog hG U) := by
  funext b
  have hs : (translateBond t).symm b = (b.1, b.2 - t) := by
    rw [sub_eq_neg_add]
    rfl
  simp only [LatticeSymm.fieldEquiv_translation, permField_apply, Pi.one_apply, Units.val_one,
    one_smul, hs]
  rfl

/-- **`e^{i log U} = U`** for a configuration with values in `G` within a logarithm radius of `1`
(`LieSpace.logChart_eq_proj_smul_logM`, `LieSpace.expChart_logChart`). -/
theorem toConfig_expField_configLog {r : ℝ} (hr : G.IsLogRadius r) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (h1 : ∀ μ x, ‖((U μ x : GLN) : Mat) - 1‖ ≤ r) :
    (expField hG 1 (configLog hG U)).toConfig = U := by
  funext μ x
  have e := LieSpace.logChart_eq_proj_smul_logM (hG := hG) hr (W := ⟨U μ x, hU μ x⟩) (h1 μ x)
  rw [GField.toConfig_apply, expField_apply, Pi.one_apply, Pi.one_apply, mul_one, configLog_apply]
  change ((LieSpace.expChart (LieSpace.proj hG _) : G.carrier) : GLN) = _
  rw [← e, LieSpace.expChart_logChart hG hr (W := ⟨U μ x, hU μ x⟩) (h1 μ x)]

/-- **The logarithm commutes with the transport along an equality of sizes** (`Config.cast`,
`formCast`). -/
theorem configLog_cast {n' : ℕ} (h : n = n') (U : Config N n) :
    configLog hG (U.cast h) = formCast (LieSpace hG) h (configLog hG U) := by
  funext b
  simp only [configLog_apply, formCast_apply, Config.cast_apply_eq]

/-- **`log e^{iX} = X`, projected on `𝔤`**, at a bond where `‖X‖ < log 2` (`LogM_exp`), for the
configuration `e^{iX}` of a form `X` with values in `M_N(ℂ)` (`AverageHolo.moveC`). -/
theorem configLog_moveC_one_apply [NeZero n] (X : Form1 N n) (b : Fin 4 × Site n)
    (hX : ‖X b.1 b.2‖ < Real.log 2) :
    configLog hG (AverageHolo.moveC 1 X) b = LieSpace.proj hG (X b.1 b.2) := by
  have hIX : ‖Complex.I • X b.1 b.2‖ < Real.log 2 := by
    rwa [norm_smul, Complex.norm_I, one_mul]
  rw [configLog_apply, AverageHolo.moveC, Pi.one_apply, Pi.one_apply, mul_one, CoreLean.expU_val,
    LogM_exp hIX, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- **The logarithm is real analytic along a real analytic family of configurations at `1`**
(`analyticOnNhd_LogM`). -/
theorem analyticAt_configLog [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N n} {p₀ : E}
    (hU : ∀ μ x, AnalyticAt ℝ (fun p ↦ ((U p μ x : GLN) : Mat)) p₀) (h1 : U p₀ = 1) :
    AnalyticAt ℝ (fun p ↦ configLog hG (U p)) p₀ := by
  refine analyticAt_pi_iff.2 fun b ↦ ?_
  have hL : AnalyticAt ℝ (fun p ↦ (1 / Complex.I : ℂ) • LogM ((U p b.1 b.2 : GLN) : Mat)) p₀ :=
    (((analyticOnNhd_LogM _ (by simp [h1])).const_smul
      (c := (1 / Complex.I : ℂ))).restrictScalars (𝕜 := ℝ)).comp (hU b.1 b.2)
  exact ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp hL

end ConfigLog

end CoreLean.WilsonLoop
