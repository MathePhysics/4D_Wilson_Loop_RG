module

public import CoreLean.RemJac
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceAnalytic

/-!
# The density of the Haar measure and the determinants on the complexified Lie algebra

Core, `lem:haar-density`: in the exponential chart the Haar measure of `G` has the density
`σ(X) = σ₀ |det φ(ad_X)|`, `φ(z) = (1 - e^{-iz})/(iz)`, on the ball `‖X‖ < log 2`.  The determinant
is `1` at `X = 0` and does not vanish on the ball, so that it is positive there and the absolute
value may be left out.

Upstream writes the terms of the exponent of a step (`StepGeometry.dExp`) with the complex
logarithms of determinants on `𝔤^c`: `detLie hG M` of a complex linear map `M` of the matrices, and
`detC hG Z = det φ(ad_Z)`.  This file identifies them, on the maps which preserve `𝔤`, with the
real determinants of the compressions to `𝔤` (`LieSpace.compress`), in which our Jacobian
(`fluctJacobian`) is written.

## Main statements

* `CoreLean.WilsonLoop.det_compress_eq_det_restrictLie`, `detLie_eq_ofReal_det_compress`: the
  determinant on `𝔤` of a map which preserves `𝔤`, in upstream's two forms and in ours.
* `CoreLean.WilsonLoop.det_compress_phiAd_pos`: `det φ(ad_X) > 0` for `‖X‖ < log 2`;
  `haarDensity_eq_mul_det`: `σ(X) = σ₀ det φ(ad_X)` there.
* `CoreLean.WilsonLoop.log_detC_eq`: upstream's `log det φ(ad_X)` is `log(σ(X)/σ₀)`.

## References

* Core, `lem:haar-density`, `eq:haar-density`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup RetainedUnit

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- The determinant of the compression to `𝔤` of a map which preserves `𝔤` is that of its
restriction to upstream's copy of `𝔤`. -/
theorem det_compress_eq_det_restrictLie
    {T : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hT : Set.MapsTo T G.lie G.lie) :
    LinearMap.det (LieSpace.compress hG (T.toLinearMap.restrictScalars ℝ)) =
      LinearMap.det (restrictLie hG T fun _ hZ ↦ hT hZ) := by
  have hc : LieSpace.compress hG (T.toLinearMap.restrictScalars ℝ) =
      ((LieSpace.equivLieSub hG).toLinearEquiv.symm : lieSub hG →ₗ[ℝ] LieSpace hG) ∘ₗ
        restrictLie hG T (fun _ hZ ↦ hT hZ) ∘ₗ
        ((LieSpace.equivLieSub hG).toLinearEquiv.symm.symm : LieSpace hG →ₗ[ℝ] lieSub hG) :=
    LinearMap.ext fun Y ↦ LieSpace.ext (LieSpace.val_compress_of_mapsTo hT Y)
  rw [hc, LinearMap.det_conj]

/-- **Upstream's determinant on `𝔤^c` of a map which preserves `𝔤` is the real determinant of its
compression to `𝔤`** (upstream's `detLie_lie`). -/
theorem detLie_eq_ofReal_det_compress
    {T : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hT : Set.MapsTo T G.lie G.lie) :
    detLie hG T =
      ((LinearMap.det (LieSpace.compress hG (T.toLinearMap.restrictScalars ℝ)) : ℝ) : ℂ) := by
  rw [detLie_lie hG T fun _ hZ ↦ hT hZ, det_compress_eq_det_restrictLie hT]

variable (hG) in
/-- The ball `‖X‖ < log 2` of `𝔤` is convex. -/
theorem convex_chartBall : Convex ℝ (chartBall hG) := by
  have h : chartBall hG =
      (LieSpace.valL (hG := hG)).toLinearMap ⁻¹' Metric.ball 0 (Real.log 2) := by
    ext Y
    simp [mem_chartBall]
  rw [h]
  exact (convex_ball _ _).linear_preimage _

variable [CompactSpace G.carrier] {X : LieSpace hG}

/-- **`det φ(ad_X) > 0` on the ball `‖X‖ < log 2`** (Core, `lem:haar-density`): it is `1` at
`X = 0`, it is continuous, and it vanishes nowhere on the ball, `σ` being positive
(`haarDensity_pos`, `haarDensity_eq_mul_abs_det`). -/
theorem det_compress_phiAd_pos (hX : X ∈ chartBall hG) :
    0 < LinearMap.det (LieSpace.compress hG
      ((phiAd (LieSpace.val X)).toLinearMap.restrictScalars ℝ)) := by
  set d : LieSpace hG → ℝ := fun Y ↦ LinearMap.det (LieSpace.compress hG
    ((phiAd (LieSpace.val Y)).toLinearMap.restrictScalars ℝ))
  have hd : Continuous d := continuous_iff_continuousAt.2 fun Y ↦
    (LieSpace.analyticAt_det_compress
      (((analyticAt_phiAd (LieSpace.val Y)).restrictScalars (𝕜 := ℝ)).comp_of_eq
        ((LieSpace.valL (hG := hG)).analyticAt Y) rfl)).continuousAt
  have h0 : d 0 = 1 := by
    simp only [d, map_zero, phiAd_zero]
    exact (congrArg LinearMap.det LieSpace.compress_id).trans LinearMap.det_id
  have hne : ∀ Y ∈ chartBall hG, d Y ≠ 0 := fun Y hY h ↦ by
    have hσ := haarDensity_pos (hG := hG) hY
    rw [haarDensity_eq_mul_abs_det hG hY] at hσ
    exact (pos_of_mul_pos_right hσ (haarDensityZero_pos hG).le).ne' (abs_eq_zero.2 h)
  by_contra hle
  obtain ⟨Y, hY, hY0⟩ := (convex_chartBall hG).isPreconnected.intermediate_value hX
    (zero_mem_chartBall hG) hd.continuousOn ⟨not_lt.1 hle, h0 ▸ zero_le_one⟩
  exact hne Y hY hY0

/-- **`σ(X) = σ₀ det φ(ad_X)`** on the ball `‖X‖ < log 2` (Core, `lem:haar-density`,
`eq:haar-density`), where the determinant is positive (`det_compress_phiAd_pos`). -/
theorem haarDensity_eq_mul_det (hX : X ∈ chartBall hG) :
    haarDensity hG X = haarDensityZero hG * LinearMap.det (LieSpace.compress hG
      ((phiAd (LieSpace.val X)).toLinearMap.restrictScalars ℝ)) := by
  rw [haarDensity_eq_mul_abs_det hG hX, abs_of_pos (det_compress_phiAd_pos hX)]

/-- **Upstream's `log det φ(ad_X)` is `log(σ(X)/σ₀)`** (Core, `lem:haar-density`): for `X ∈ 𝔤` with
`‖X‖ < log 2` the complex logarithm of upstream's `detC` is real. -/
theorem log_detC_eq (hX : X ∈ chartBall hG) :
    Complex.log (detC hG (LieSpace.val X)) =
      ((Real.log (haarDensity hG X / haarDensityZero hG) : ℝ) : ℂ) := by
  rw [show detC hG (LieSpace.val X) = detLie hG (phiAd (LieSpace.val X)) from rfl,
    detLie_eq_ofReal_det_compress (mapsTo_phiAd hG hX), haarDensity_eq_mul_det hX,
    mul_div_cancel_left₀ _ (haarDensityZero_pos hG).ne',
    Complex.ofReal_log (det_compress_phiAd_pos hX).le]

end CoreLean.WilsonLoop
