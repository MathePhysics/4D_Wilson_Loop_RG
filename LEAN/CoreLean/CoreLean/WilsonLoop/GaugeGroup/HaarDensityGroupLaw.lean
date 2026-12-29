module

public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieProduct

/-!
# The group law in exponential coordinates and the density of the Haar measure

The density `σ` of the Haar measure in the exponential coordinates `X ↦ e^{iX}` (Core,
`lem:haar-density`, `GaugeGroup/HaarDensity.lean`) transforms under a right translation by the
derivative of the group law: since the Haar measure is right invariant, the coordinates `X` and
`ζ` with `e^{iζ} = e^{iX} e^{iY}` give the same measure, `σ(ζ(X)) |det dζ/dX| = σ(X)`, and at
`X = 0`, where `ζ = Y`,

`σ(Y) |det (d/dX log(e^{iX} e^{iY}))(0)| = σ₀`.

The Core uses this "right invariance of the Haar measure" in the proof of
`thm:fluctuation-coordinates`(iii), where the central bond is written in the coordinates
`V(b₀) = e^{iζ} V^ref(b₀)` while the chart of the change of variables is centred at the point
`e^{iB'(b₀)} V^ref(b₀)` (ledger #294).

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.chartMul hG Y`: the right translation by `e^{iY}` in exponential
  coordinates, `X ↦ log(e^{iX} e^{iY})`; near `0` it is the function `Ψ(·, Y)` of `lem:product`
  (`LieSpace.chartMul_eq_psi`).

## Main statements

* `CoreLean.WilsonLoop.eventually_expChart_chartMul`: `e^{i chartMul Y X} = e^{iX} e^{iY}` near
  `X = 0`.
* `CoreLean.WilsonLoop.hasFDerivAt_chartMul`: for `‖Y‖ < log 2` the map `chartMul hG Y` is
  differentiable at `0`, with the derivative of the library `HaarChartDensity` read on
  `LieSpace hG`.
* `CoreLean.WilsonLoop.haarDensity_mul_abs_det_fderiv_chartMul`:
  `σ(Y) |det (d chartMul Y)(0)| = σ₀`.
* `CoreLean.WilsonLoop.haarDensity_adIsometry`: `σ(Ad_w X) = σ(X)` for `w ∈ G`.

## Implementation notes

Both statements are transported from the library of exponential charts of compact groups
(`HaarChartDensity.ExpChart.hasFDerivAt_left`, `HaarChartDensity.ExpChart.density_mul_det_neg`),
through the identification `LieSpace.equivLieSub` of `LieSpace hG` with upstream's copy of `𝔤`.

## References

* Core, `lem:haar-density`, the proof of `thm:fluctuation-coordinates`(iii).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The right translation by `e^{iY}` in exponential coordinates**: `X ↦ log(e^{iX} e^{iY})`,
the logarithm being `logChart`.  For `‖X‖, ‖Y‖` small it is the coordinate `ζ` with
`e^{iζ} = e^{iX} e^{iY}`. -/
def chartMul (Y X : LieSpace hG) : LieSpace hG :=
  logChart hG (expChart X * expChart Y)

theorem chartMul_apply (Y X : LieSpace hG) :
    chartMul hG Y X = logChart hG (expChart X * expChart Y) :=
  rfl

variable {hG}

/-- `chartMul Y 0 = Y` for `‖Y‖ < π`. -/
theorem chartMul_zero {Y : LieSpace hG} (hY : ‖val Y‖ < Real.pi) : chartMul hG Y 0 = Y := by
  rw [chartMul, expChart_zero, one_mul, logChart_expChart hY]

/-- **`chartMul` is the function `Ψ` of `lem:product`** near `0`: `log(e^{iX} e^{iY}) = Ψ(X, Y)`
for `‖X‖ + ‖Y‖ < 1/10` (operator norms). -/
theorem chartMul_eq_psi {X Y : LieSpace hG} (h : ‖val X‖ + ‖val Y‖ < 1 / 10) :
    chartMul hG Y X = psi hG X Y := by
  have hn : ‖val (psi hG X Y)‖ < Real.pi := by
    rw [val_psi h]
    have := norm_psi_le_mul (X := val X) (Y := val Y) (by linarith)
    linarith [Real.pi_gt_three]
  rw [chartMul, ← expChart_psi h, logChart_expChart hn]

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput} [CompactSpace G.carrier]

/-- Near `X = 0`, `e^{iX} e^{iY}` lies in the image `U` of the chart `haarChart hG` of the
library, for `‖Y‖ < log 2`. -/
theorem eventually_expChart_mul_mem_haarChart_U {Y : LieSpace hG} (hY : Y ∈ chartBall hG) :
    ∀ᶠ X in 𝓝 (0 : LieSpace hG), expChart X * expChart Y ∈ (haarChart hG).U := by
  have hO : ∀ᶠ X in 𝓝 (0 : LieSpace hG),
      (equivLieSub hG X, equivLieSub hG Y) ∈ (haarChart hG).O := by
    refine ((haarChart hG).isOpen_O.preimage
      ((equivLieSub hG).continuous.prodMk continuous_const)).mem_nhds ?_
    simpa only [mem_preimage, map_zero] using
      ((haarChart hG).Ψ_zero_left (norm_equivLieSub_lt_haarChart_R hY)).1
  filter_upwards [hO] with X hX
  simpa only [haarChart_phi_equivLieSub] using hX.2.2

/-- **`chartMul Y` is the group law in exponential coordinates near `0`**: for `‖Y‖ < log 2`,
`e^{i chartMul Y X} = e^{iX} e^{iY}` for `X` near `0`. -/
theorem eventually_expChart_chartMul {Y : LieSpace hG} (hY : Y ∈ chartBall hG) :
    ∀ᶠ X in 𝓝 (0 : LieSpace hG), expChart (chartMul hG Y X) = expChart X * expChart Y := by
  filter_upwards [eventually_expChart_mul_mem_haarChart_U hY] with X hU
  rw [chartMul, ← haarChart_phi_equivLieSub, ← haarChart_log_eq hU, ((haarChart hG).φ_log hU).1]

/-- Near `X = 0`, `chartMul Y` is the group law `Ψ(·, Y)` of the chart `haarChart hG` of the
library, read on `LieSpace hG`. -/
theorem chartMul_eventuallyEq_haarChart_Ψ {Y : LieSpace hG} (hY : Y ∈ chartBall hG) :
    chartMul hG Y =ᶠ[𝓝 0] fun X ↦ (equivLieSub hG).symm
      ((haarChart hG).Ψ (equivLieSub hG X) (equivLieSub hG Y)) := by
  filter_upwards [eventually_expChart_mul_mem_haarChart_U hY] with X hU
  rw [HaarChartDensity.ExpChart.Ψ, haarChart_phi_equivLieSub, haarChart_phi_equivLieSub,
    haarChart_log_eq hU, ContinuousLinearEquiv.symm_apply_apply, chartMul]

/-- **The derivative of the right translation in exponential coordinates at `0`** (Core, the proof
of `thm:fluctuation-coordinates`(iii)): for `‖Y‖ < log 2`, `X ↦ log(e^{iX} e^{iY})` has at `0` the
derivative `D(-Y, 0)` of the library `HaarChartDensity` (its derivative of the group law), read on
`LieSpace hG`. -/
theorem hasFDerivAt_chartMul {Y : LieSpace hG} (hY : Y ∈ chartBall hG) :
    HasFDerivAt (chartMul hG Y) (((equivLieSub hG).symm : _ →L[ℝ] LieSpace hG) ∘L
      (haarChart hG).D (-equivLieSub hG Y) 0 ∘L (equivLieSub hG : LieSpace hG →L[ℝ] _)) 0 := by
  have hD := (haarChart hG).hasFDerivAt_left
    ((haarChart hG).Ψ_zero_left (norm_equivLieSub_lt_haarChart_R hY)).1
  rw [neg_zero] at hD
  rw [← map_zero (equivLieSub hG)] at hD
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (chartMul_eventuallyEq_haarChart_Ψ hY)
  exact (equivLieSub hG).symm.hasFDerivAt.comp 0 (hD.comp 0 (equivLieSub hG).hasFDerivAt)

/-- `chartMul Y` is differentiable at `0` for `‖Y‖ < log 2`. -/
theorem differentiableAt_chartMul {Y : LieSpace hG} (hY : Y ∈ chartBall hG) :
    DifferentiableAt ℝ (chartMul hG Y) 0 :=
  (hasFDerivAt_chartMul hY).differentiableAt

/-- **The density of the Haar measure under a right translation** (Core, `lem:haar-density` and the
right invariance of the Haar measure, in the proof of `thm:fluctuation-coordinates`(iii)): for
`‖Y‖ < log 2`, `σ(Y) |det (d/dX log(e^{iX} e^{iY}))(0)| = σ₀`, the determinant being that of a real
linear map of `𝔤`.  From the library's `HaarChartDensity.ExpChart.density_mul_det_neg`. -/
theorem haarDensity_mul_abs_det_fderiv_chartMul {Y : LieSpace hG} (hY : Y ∈ chartBall hG) :
    haarDensity hG Y * |LinearMap.det (fderiv ℝ (chartMul hG Y) 0 : LieSpace hG →ₗ[ℝ] _)| =
      haarDensityZero hG := by
  have h := (haarChart hG).density_mul_det_neg (haar G)
    ((volume : Measure (LieSpace hG)).map (equivLieSub hG)) (norm_equivLieSub_lt_haarChart_R hY)
  rw [(hasFDerivAt_chartMul hY).fderiv]
  have e : LinearMap.det ((((equivLieSub hG).symm : _ →L[ℝ] LieSpace hG) ∘L
      (haarChart hG).D (-equivLieSub hG Y) 0 ∘L (equivLieSub hG : LieSpace hG →L[ℝ] _) :
        LieSpace hG →L[ℝ] LieSpace hG) : LieSpace hG →ₗ[ℝ] LieSpace hG) =
      LinearMap.det ((haarChart hG).D (-equivLieSub hG Y) 0 :
        RetainedUnit.lieSub hG →ₗ[ℝ] RetainedUnit.lieSub hG) :=
    LinearMap.det_conj ((haarChart hG).D (-equivLieSub hG Y) 0).toLinearMap
      (equivLieSub hG).symm.toLinearEquiv
  rw [e, haarDensityZero, haarDensity, haarDensity, map_zero]
  exact h

/-! ### The density under the adjoint action -/

/-- **`σ` is invariant under the adjoint action** (Core, `lem:haar-density`): `σ(Ad_w X) = σ(X)`
for `w ∈ G`, the Haar measure being invariant under conjugations and `Ad_w` an isometry of `𝔤`. -/
theorem haarDensity_adIsometry {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : w ∈ G.carrier)
    (X : LieSpace hG) : haarDensity hG (adIsometry hG hw X) = haarDensity hG X := by
  have hball (Y : LieSpace hG) : adIsometry hG hw Y ∈ chartBall hG ↔ Y ∈ chartBall hG := by
    rw [mem_chartBall, mem_chartBall, val_adIsometry, opNorm_Ad hw]
  by_cases hX : X ∈ chartBall hG
  swap
  · rw [haarDensity_eq_zero_of_notMem hG hX, haarDensity_eq_zero_of_notMem hG (mt (hball X).1 hX)]
  refine eqOn_haarDensity_of_integral_eq hG (σ' := haarDensity hG ∘ adIsometry hG hw)
    ((continuousOn_haarDensity hG).comp (adIsometry hG hw).continuous.continuousOn
      fun Y hY ↦ (hball Y).2 hY) (fun f _ hf ↦ ?_) hX
  set g : G.carrier := ⟨w, hw⟩
  have hAd (Y : LieSpace hG) : expChart (adIsometry hG hw Y) =
      g * expChart Y * g⁻¹ := expChart_adIsometry hw Y
  have hsupp : Function.support (fun V ↦ f (g⁻¹ * V * g)) ⊆ expChart '' chartBall hG := by
    intro V hV
    obtain ⟨Y, hY, hYV⟩ := hf (subset_tsupport f hV)
    refine ⟨adIsometry hG hw Y, (hball Y).2 hY, ?_⟩
    rw [hAd, hYV]
    group
  calc ∫ V, f V ∂haar G = ∫ V, f (g⁻¹ * V * g) ∂haar G := by
        exact ((integral_mul_right_eq_self (μ := haar G) (fun V ↦ f (g⁻¹ * V)) g).trans
          (integral_mul_left_eq_self (μ := haar G) f g⁻¹)).symm.trans (by simp only [mul_assoc])
    _ = ∫ Y in chartBall hG, haarDensity hG Y * f (g⁻¹ * expChart Y * g) :=
        integral_eq_setIntegral_haarDensity hG hsupp
    _ = ∫ Y in chartBall hG, haarDensity hG (adIsometry hG hw Y) *
          f (expChart Y) := by
        have h := ((adIsometry hG hw).measurePreserving).setIntegral_preimage_emb
          (adIsometry hG hw).toHomeomorph.measurableEmbedding
          (fun Y ↦ haarDensity hG Y * f (g⁻¹ * expChart Y * g)) (chartBall hG)
        rw [← h, show adIsometry hG hw ⁻¹' chartBall hG = chartBall hG from
          Set.ext hball]
        refine setIntegral_congr_fun (measurableSet_chartBall hG) fun Y _ ↦ ?_
        simp only [hAd, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end WilsonLoop

end CoreLean
