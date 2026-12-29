module

public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm

/-!
# Detecting the exponential chart by the logarithm series

## Main definitions

* `GaugeGroup.IsChartRadius` gives the chart coverage in Core `lem:logarithm`(ii).
* `GaugeGroup.CoversLogBall` gives coverage on the support of a logarithmic cut-off.

## Main statements

* `GaugeGroup.LieSpace.smul_logM_expChart` identifies the logarithm with the chart coordinate.
* `GaugeGroup.IsChartRadius.coversLogBall` gives chart coverage up to the radius of Core
  `lem:logarithm`(ii).
* `GaugeGroup.IsLogRadius.coversLogBall` gives a sufficient bound for an upstream radius.
  `GaugeGroup.IsLogRadius.exists_chart_radius` recovers the radius of the Core.

## Implementation notes

Core `lem:logarithm`(ii) gives a coordinate of norm below `log 2` on the closed
`r_G`-ball about the identity. Upstream's `RegularAverages.ChartR` only gives `< π`.
For the latter we use the strict bound on the logarithm itself to check membership
in `chartBall`. In both cases `norm_sub_one_le_norm_logM` turns a cut-off on the
logarithm into a bound on the distance to the identity.

## References

* Core, `lem:logarithm`, `lem:haar-density`, `prop:box-denominator`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup

open WilsonLoop LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {r ρ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The series coordinate of `e^{iX}` is `X` on the full ball of `lem:haar-density`
(Core, `lem:logarithm`(i)), by upstream's `RetainedUnit.log_chartG`. -/
theorem LieSpace.smul_logM_expChart {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    (-Complex.I) • LogM ((expChart X : GLN) : Mat) = val X := by
  rw [← Complex.inv_I, ← one_div, ← chartG_equivLieSub]
  exact RetainedUnit.log_chartG hG (X := equivLieSub hG X) hX

/-- The closed ball of radius `r` about the identity lies in the exponential chart of
`lem:haar-density` (Core, `lem:logarithm`(ii)). Positivity is imposed when choosing `r_G`.
The radius of upstream's `GaugeGroup.IsLogRadius` has a logarithm in `𝔤`, which need not lie in
`chartBall`. A smaller radius does (`IsLogRadius.exists_chart_radius`). -/
def IsChartRadius (hG : G.LieInput) (r : ℝ) : Prop :=
  ∀ ⦃W : G.carrier⦄, ‖((W : GLN) : Mat) - 1‖ ≤ r → W ∈ expChart '' chartBall hG

/-- The closed ball remains inside the chart when its radius decreases. -/
theorem IsChartRadius.mono (hr : IsChartRadius hG r) (h : ρ ≤ r) : IsChartRadius hG ρ :=
  fun _ hW ↦ hr (hW.trans h)

/-- The exponential chart of `lem:haar-density` covers the open logarithmic cut-off
of radius `ρ` on the series domain (Core, `prop:box-denominator`, “The variable”). -/
def CoversLogBall (hG : G.LieInput) (ρ : ℝ) : Prop :=
  ∀ ⦃W : G.carrier⦄, ‖((W : GLN) : Mat) - 1‖ < 1 → ‖LogM ((W : GLN) : Mat)‖ < ρ →
    W ∈ expChart '' chartBall hG

/-- The chart covers every smaller logarithmic cut-off. -/
theorem CoversLogBall.mono (hr : CoversLogBall hG r) (h : ρ ≤ r) : CoversLogBall hG ρ :=
  fun _ hW hL ↦ hr hW (hL.trans_le h)

/-- The sharp unitary bound converts a logarithmic cut-off to a distance bound
(Core, `lem:logarithm`(iii)). -/
theorem IsChartRadius.coversLogBall (hr : IsChartRadius hG r) : CoversLogBall hG r :=
  fun W hW hL ↦ hr ((norm_sub_one_le_norm_logM (G.unitary _ W.2) hW).trans hL.le)

/-- Upstream's logarithm radius ensures Lie algebra membership. The logarithmic
cut-off can reach the boundary of `chartBall` since the cut-off is open. -/
theorem IsLogRadius.coversLogBall (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hρ : ρ ≤ min r (Real.log 2)) : CoversLogBall hG ρ := by
  intro W hW hL
  obtain ⟨hd, hb⟩ := lt_min_iff.mp (hL.trans_le hρ)
  have hw := (norm_sub_one_le_norm_logM (G.unitary _ W.2) hW).trans hd.le
  refine ⟨logChart hG W, ?_, expChart_logChart hG hr hw⟩
  rwa [mem_chartBall, val_logChart_eq_smul_logM hr hw, norm_smul_logM]

/-- A radius as in Core `lem:logarithm`(ii) for the Haar chart. Shrink the
upstream radius using `‖log W‖ ≤ (π/2) ‖W - 1‖` from part (iii). -/
theorem IsLogRadius.exists_chart_radius (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ rG > (0 : ℝ), IsChartRadius hG rG := by
  let c := min r (Real.log 2)
  have hc : 0 < c := lt_min hr.pos (Real.log_pos one_lt_two)
  refine ⟨min r (c / Real.pi), lt_min hr.pos (div_pos hc Real.pi_pos), ?_⟩
  intro W hW
  obtain ⟨hd, hπ⟩ := le_min_iff.mp hW
  apply hr.coversLogBall hG (ρ := c) le_rfl (hd.trans_lt hr.lt_one)
  rw [← norm_smul_logM]
  refine (hr.norm_smul_logM_le W.2 hd).trans_lt ?_
  linarith [(le_div_iff₀ Real.pi_pos).mp hπ]

end CoreLean.GaugeGroup
