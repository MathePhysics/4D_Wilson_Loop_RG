module

public import CoreLean.ChartLog
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The logarithm `(1/i) log` of the gauge group is analytic near `1`

Core `lem:logarithm` gives a radius `r_G ∈ (0, 1)` on whose ball `‖W - 1‖ ≤ r_G` every `W ∈ G` is
`e^{iA}` with `A = (1/i) log W ∈ 𝔤`, and the logarithm series is holomorphic on `‖W - 1‖ < 1`.
This file reads that as a statement on `logChart`, the chart `G → 𝔤` of `GaugeGroup.LieSpace`:
along a family `W(p)` of elements of `G` whose values are real analytic at `p₀` and which lies in
the open ball at `p₀`, the logarithm `p ↦ (1/i) log W(p)` is real analytic at `p₀`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.logChart_one`: `(1/i) log 1 = 0`;
  `CoreLean.GaugeGroup.LieSpace.expChart_logChart`: `e^{i (1/i) log W} = W` near `1`;
  `CoreLean.GaugeGroup.LieSpace.norm_val_logChart_le`: `‖(1/i) log W‖ ≤ (π/2) ‖W - 1‖` near `1`.
* `CoreLean.GaugeGroup.LieSpace.analyticAt_logChart_comp`: the analyticity along families in the
  open ball `‖W(p₀) - 1‖ < r_G`.
* `CoreLean.GaugeGroup.LieSpace.analyticAt_logChart_comp_of_eq_one`: the case `W(p₀) = 1`.

## Implementation notes

`logChart` is the projection to `𝔤` of Mathlib's `Unitary.argSelfAdjoint`; on the ball
`‖W - 1‖ ≤ r_G` it is the projection of `(1/i) LogM W` (`logChart_eq_proj_smul_logM`), and the
series `LogM` is holomorphic on `‖W - 1‖ < 1` (`analyticOnNhd_LogM`).

## References

* Core `lem:logarithm`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {W : E → G.carrier} {p₀ : E}

/-- `(1/i) log 1 = 0`. -/
@[simp]
theorem logChart_one : logChart hG 1 = 0 := by
  simpa using logChart_expChart (hG := hG) (X := 0) (by simpa using Real.pi_pos)

/-- **The exponential chart inverts the logarithm near `1`** (Core `lem:logarithm`(ii)): on the
ball `‖W - 1‖ ≤ r_G` of `G`, `e^{i (1/i) log W} = W`. -/
theorem expChart_logChart (hr : G.IsLogRadius r) {W : G.carrier}
    (hW : ‖((W : GLN) : Mat) - 1‖ ≤ r) : expChart (logChart hG W) = W := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_expChart, expU_val, val_logChart_eq_smul_logM hr hW, smul_smul,
    show Complex.I * (1 / Complex.I) = 1 by field_simp, one_smul,
    exp_LogM (hW.trans_lt hr.lt_one)]

/-- **`‖(1/i) log W‖ ≤ (π/2) ‖W - 1‖` near `1`** (Core `lem:logarithm`(ii), (iii)): on the ball
`‖W - 1‖ ≤ r_G` of `G`, the logarithm read in `𝔤` (`logChart`) is at most `(π/2) ‖W - 1‖`. -/
theorem norm_val_logChart_le (hr : G.IsLogRadius r) {W : G.carrier}
    (hW : ‖((W : GLN) : Mat) - 1‖ ≤ r) :
    ‖val (logChart hG W)‖ ≤ Real.pi / 2 * ‖((W : GLN) : Mat) - 1‖ := by
  rw [val_logChart_eq_smul_logM hr hW]
  exact hr.norm_smul_logM_le W.2 hW

/-- **The logarithm is analytic along analytic families near `1`** (Core `lem:logarithm`): if the
values `W(p) ∈ G` are real analytic at `p₀` and `‖W(p₀) - 1‖ < r_G`, then `p ↦ (1/i) log W(p)`,
read in `𝔤` (`logChart`), is real analytic at `p₀`. -/
theorem analyticAt_logChart_comp (hr : G.IsLogRadius r)
    (hW : AnalyticAt ℝ (fun p ↦ ((W p : GLN) : Mat)) p₀) (h : ‖((W p₀ : GLN) : Mat) - 1‖ < r) :
    AnalyticAt ℝ (fun p ↦ logChart hG (W p)) p₀ := by
  have hc : ∀ᶠ p in 𝓝 p₀, ‖((W p : GLN) : Mat) - 1‖ ≤ r :=
    (hW.continuousAt.sub continuousAt_const).norm.eventually (Iic_mem_nhds h)
  have hL : AnalyticAt ℝ (fun p ↦ (1 / Complex.I : ℂ) • LogM ((W p : GLN) : Mat)) p₀ :=
    (((analyticOnNhd_LogM _ (by exact h.trans hr.lt_one)).const_smul
      (c := (1 / Complex.I : ℂ))).restrictScalars (𝕜 := ℝ)).comp hW
  refine (((proj hG).toContinuousLinearMap.analyticAt _).comp hL).congr ?_
  filter_upwards [hc] with p hp
  exact (logChart_eq_proj_smul_logM hr hp).symm

/-- **The logarithm is analytic along analytic families through `1`** (Core `lem:logarithm`): the
case `W(p₀) = 1` of `analyticAt_logChart_comp`. -/
theorem analyticAt_logChart_comp_of_eq_one (hr : G.IsLogRadius r)
    (hW : AnalyticAt ℝ (fun p ↦ ((W p : GLN) : Mat)) p₀) (h1 : W p₀ = 1) :
    AnalyticAt ℝ (fun p ↦ logChart hG (W p)) p₀ :=
  analyticAt_logChart_comp hG hr hW (by simpa [h1] using hr.pos)

end CoreLean.GaugeGroup.LieSpace
