module

public import CoreLean.RetainedHaarHolo
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Constructions
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceAnalytic

/-!
# The density of the Haar measure is real analytic on the ball of the chart

The density `σ` of the Haar measure in exponential coordinates (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:haar-density`; `haarDensity`) is
`σ(X) = σ₀ |det φ(ad_X)|` on the ball `‖X‖ < log 2` (`eq:haar-density`,
`haarDensity_eq_mul_abs_det`), with `φ(ad_X)` holomorphic in `X` (upstream's
`RetainedUnit.analyticAt_phiAd`) and the determinant non-zero there, `σ` being positive
(`haarDensity_pos`).  So `σ` is real analytic on the ball: the Core's "for small `X` it is
`σ₀ det φ(ad_X)`, the restriction to `𝔤` of a holomorphic function on `𝔤^c`", on the whole ball.

## Main statements

* `CoreLean.WilsonLoop.analyticAt_haarDensity`, `CoreLean.WilsonLoop.analyticOnNhd_haarDensity`:
  `σ` is real analytic at every point of the ball `‖X‖ < log 2`.

## References

* Core `lem:haar-density`, `eq:haar-density`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}

/-- **`σ` is real analytic on the ball `‖X‖ < log 2`** (Core, `lem:haar-density`): there
`σ(X) = σ₀ |det φ(ad_X)|` (`haarDensity_eq_mul_abs_det`), the real linear maps `φ(ad_X)` of `𝔤`
depend analytically on `X` (`RetainedUnit.analyticAt_phiAd`), and their determinant does not
vanish, `σ` being positive (`haarDensity_pos`). -/
theorem analyticAt_haarDensity {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    AnalyticAt ℝ (haarDensity hG) X := by
  set d : LieSpace hG → ℝ := fun Y ↦ LinearMap.det (LieSpace.compress hG
    ((RetainedUnit.phiAd (LieSpace.val Y)).toLinearMap.restrictScalars ℝ))
  have hdet : AnalyticAt ℝ d X := LieSpace.analyticAt_det_compress
    (((RetainedUnit.analyticAt_phiAd (LieSpace.val X)).restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((LieSpace.valL (hG := hG)).analyticAt X) rfl)
  have hσ := haarDensity_pos (hG := hG) hX
  rw [haarDensity_eq_mul_abs_det hG hX] at hσ
  have hσ' : 0 < haarDensityZero hG * |d X| := hσ
  have hd0 : d X ≠ 0 := fun h ↦ by
    rw [h, abs_zero, mul_zero] at hσ'
    exact lt_irrefl _ hσ'
  refine ((analyticAt_const (v := haarDensityZero hG)).fun_mul (hdet.abs hd0)).congr ?_
  filter_upwards [(isOpen_chartBall hG).mem_nhds hX] with Y hY
  exact (haarDensity_eq_mul_abs_det hG hY).symm

/-- **`σ` is real analytic on the ball `‖X‖ < log 2`** (Core, `lem:haar-density`;
`analyticAt_haarDensity`). -/
theorem analyticOnNhd_haarDensity : AnalyticOnNhd ℝ (haarDensity hG) (chartBall hG) :=
  fun _ hX ↦ analyticAt_haarDensity hX

end CoreLean.WilsonLoop
