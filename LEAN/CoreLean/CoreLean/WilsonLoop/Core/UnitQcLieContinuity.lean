module

public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.Core.UnitAverageContinuity

/-!
# Continuity of `det(L q_c)` in the configuration

The real linear maps `L q_c` of `𝔤` (`unitQcLie`, Core `eq:jacobian`, `def:step-weights`(iii)) are
formed at a configuration `V` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).  Where the loops
of the bond `c` lie strictly inside the ball, `L q_c` depends continuously on `V`
(`continuousAt_smul_unitQc`), and so does its determinant on `𝔤`.  The factor of the central bonds
`z = ∏_{c ∈ s} |det(L q_c)|⁻¹` (`centralFactor`, `eq:step-constant`) is then a Borel function of
the gauge field on the set where the loops of every `c ∈ s` lie inside the ball: the inverse is
not continuous where a determinant vanishes, but it is Borel.

## Main statements

* `GaugeGroup.LieSpace.continuous_det_compress`: the determinant on `𝔤` of the compression of a
  complex linear map of the matrices is continuous in the map.
* `continuousAt_det_unitQcLie`, `continuousOn_det_unitQcLie`: `V ↦ det(L q_c)` is continuous where
  the loops of `c` lie strictly inside the ball.
* `measurable_centralFactor`: `V ↦ z(V)` is Borel on the gauge fields whose loops of the bonds of
  `s` lie strictly inside the ball.

## Implementation notes

* The compression `T ↦ proj ∘ T ∘ val` is continuous for the operator norms (it is
  `ContinuousLinearMap.restrictScalarsL` followed by composition with fixed maps), and the
  determinant of a continuous linear map of a finite-dimensional space is continuous
  (`ContinuousLinearMap.continuous_det`).
* The measurability is stated for gauge fields, which carry the Borel σ-algebra; configurations
  carry none here.

## References

* Core, `def:unit-average`(ii), `eq:jacobian`, `eq:step-constant`, `def:step-weights`(iii).
-/

@[expose] public section

open Function MeasureTheory Topology Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open GaugeGroup

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The determinant on `𝔤` of the compression of a complex linear map is continuous in the
map**: `T ↦ det(proj ∘ T ∘ val)`, for `T` a complex linear map of the `N × N` matrices with the
operator norm.  The compression (`compress`) is the composition with the continuous linear maps
`val` and `proj` after the restriction of scalars to `ℝ`, all continuous in `T`. -/
theorem continuous_det_compress :
    Continuous fun T : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ ↦
      LinearMap.det (compress hG (T.toLinearMap.restrictScalars ℝ)) := by
  have h : Continuous fun T : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ ↦
      (projL hG).comp ((T.restrictScalars ℝ).comp (valL (hG := hG))) :=
    continuous_const.clm_comp
      ((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).continuous.clm_comp continuous_const)
  exact ContinuousLinearMap.continuous_det.comp h

end GaugeGroup.LieSpace

namespace WilsonLoop

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-- **`det(L q_c)` on `𝔤` is continuous in the configuration** (Core, `def:unit-average`(ii),
`eq:jacobian`), where the loops of `c` lie strictly inside the ball of radius `r ≤ 1`, since
`L q_c` is (`continuousAt_smul_unitQc`, `LieSpace.continuous_det_compress`). -/
theorem continuousAt_det_unitQcLie (hL : Odd L) (hr : r ≤ 1) {V₀ : Config N (L * m)}
    {c : Fin 4 × Site m} (hV₀ : V₀.AvgLoopsLtAt r L c.1 c.2) :
    ContinuousAt (fun V ↦ LinearMap.det (unitQcLie hG r L V c)) V₀ :=
  (LieSpace.continuous_det_compress hG).continuousAt.comp (continuousAt_smul_unitQc hL hr hV₀)

/-- **`det(L q_c)` on `𝔤` is continuous** on the configurations whose loops of `c` lie strictly
inside the ball of radius `r ≤ 1` (`continuousAt_det_unitQcLie`). -/
theorem continuousOn_det_unitQcLie (hL : Odd L) (hr : r ≤ 1) (c : Fin 4 × Site m) :
    ContinuousOn (fun V ↦ LinearMap.det (unitQcLie hG r L V c))
      {V : Config N (L * m) | V.AvgLoopsLtAt r L c.1 c.2} :=
  fun _ hV ↦ (continuousAt_det_unitQcLie hG hL hr hV).continuousWithinAt

/-- **The factor of the central bonds is Borel** (Core, `eq:step-constant`,
`def:step-weights`(iii)): `V ↦ z(V) = ∏_{c ∈ s} |det(L q_c)|⁻¹` is a Borel function of the gauge
field on the set where the loops of every `c ∈ s` lie strictly inside the ball of radius `r ≤ 1`,
since each determinant is continuous there (`continuousOn_det_unitQcLie`). -/
theorem measurable_centralFactor (hL : Odd L) (hr : r ≤ 1) (s : Finset (Fin 4 × Site m)) :
    Measurable ({V : GField G (L * m) | ∀ c ∈ s, V.toConfig.AvgLoopsLtAt r L c.1 c.2}.domRestrict
      fun V ↦ centralFactor hG r L V.toConfig s) := by
  set T := {V : GField G (L * m) | ∀ c ∈ s, V.toConfig.AvgLoopsLtAt r L c.1 c.2}
  refine Finset.measurable_prod s fun c hc ↦ ?_
  have h : ContinuousOn (fun V : GField G (L * m) ↦ LinearMap.det (unitQcLie hG r L V.toConfig c))
      T :=
    (continuousOn_det_unitQcLie hG hL hr c).comp GField.continuous_toConfig.continuousOn
      fun _ hV ↦ hV c hc
  exact (continuous_abs.measurable.comp h.domRestrict.measurable).inv

end WilsonLoop

end CoreLean
