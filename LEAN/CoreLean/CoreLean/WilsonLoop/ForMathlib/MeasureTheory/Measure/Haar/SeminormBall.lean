module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Continuous

/-!
# The Haar measure of the balls of a seminorm; thin shells

Let `p` be a seminorm on a finite-dimensional real normed space `E`, `μ` an additive Haar measure
on `E` and `d = finrank ℝ E`.  The balls of `p` centred at `0` are homothetic,
`p.closedBall 0 r = r • p.closedBall 0 1` for `r > 0`, so that their measure scales as `r ^ d`, and
the open ball of a positive radius has the measure of the closed one.  Hence the shell between the
open ball of radius `δ > 0` and the closed ball of radius `δ + η` has measure
`((δ + η) ^ d - δ ^ d) μ (p.closedBall 0 1) ≤ d η (δ + η) ^ (d - 1) μ (p.closedBall 0 1)`, bounded
by a constant times `η` for `0 ≤ η ≤ δ`.  For the norm of `E` the homothety is
`MeasureTheory.Measure.addHaar_closedBall`; here the seminorm need not be the norm of `E` (the
operator norm on a space of matrices carrying a Hilbert–Schmidt inner product, for instance).  A
seminorm on a finite-dimensional space is continuous (it is convex), so its open balls are
measurable; the closed unit ball may still have infinite measure, and the shell bounds assume it
finite.

## Main statements

* `Seminorm.addHaar_closedBall_zero`, `Seminorm.addHaar_ball_zero`: `μ (p.closedBall 0 r)` and
  `μ (p.ball 0 r)` are `r ^ d` times the measure of the unit ball, for `r > 0`.
* `Seminorm.measureReal_closedBall_zero`: the same for the real-valued measure.
* `Seminorm.addHaar_ball_zero_eq_closedBall_zero`: the open and the closed ball of a positive radius
  have the same measure.
* `Seminorm.measureReal_closedBall_sdiff_ball_le`: the shell of width `η` over the radius `δ` has
  measure at most `d η (δ + η) ^ (d - 1)` times the measure of the closed unit ball.
* `Seminorm.measureReal_closedBall_sdiff_ball_le_div`: inside a ball of radius `R ≥ δ + η`, the
  shell has at most the fraction `d η / δ` of its measure.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), the proof of `eq:excess-tests`: the volume of a shell
  `δ ≤ ‖X‖ ≤ δ + η` is at most `C δ ^ (dim 𝔤 - 1) η` "by homogeneity of the norm ball".
-/

@[expose] public section

open MeasureTheory Measure Module Filter Topology

open scoped ENNReal Pointwise

namespace Seminorm

/-! ### Homothety of the balls -/

section Homothety

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) {r : ℝ}

/-- The closed ball of a seminorm of radius `r > 0` is the dilate by `r` of the closed unit ball. -/
theorem closedBall_zero_eq_smul (hr : 0 < r) : p.closedBall 0 r = r • p.closedBall 0 1 := by
  rw [smul_closedBall_zero (by rwa [Real.norm_of_nonneg hr.le]), Real.norm_of_nonneg hr.le,
    mul_one]

/-- The open ball of a seminorm of radius `r > 0` is the dilate by `r` of the open unit ball. -/
theorem ball_zero_eq_smul (hr : 0 < r) : p.ball 0 r = r • p.ball 0 1 := by
  rw [smul_ball_zero hr.ne', Real.norm_of_nonneg hr.le, mul_one]

end Homothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) {r : ℝ}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The measure of a closed ball of a seminorm scales as `r ^ d`**, `d = finrank ℝ E`
(as `MeasureTheory.Measure.addHaar_closedBall` for the norm). -/
theorem addHaar_closedBall_zero (hr : 0 < r) :
    μ (p.closedBall 0 r) = ENNReal.ofReal (r ^ finrank ℝ E) * μ (p.closedBall 0 1) := by
  rw [p.closedBall_zero_eq_smul hr, addHaar_smul_of_nonneg μ hr.le]

/-- `Seminorm.addHaar_closedBall_zero` for the real-valued measure. -/
theorem measureReal_closedBall_zero (hr : 0 < r) :
    μ.real (p.closedBall 0 r) = r ^ finrank ℝ E * μ.real (p.closedBall 0 1) := by
  rw [measureReal_def, p.addHaar_closedBall_zero μ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- **The measure of an open ball of a seminorm scales as `r ^ d`**, `d = finrank ℝ E`
(as `MeasureTheory.Measure.addHaar_ball` for the norm). -/
theorem addHaar_ball_zero (hr : 0 < r) :
    μ (p.ball 0 r) = ENNReal.ofReal (r ^ finrank ℝ E) * μ (p.ball 0 1) := by
  rw [p.ball_zero_eq_smul hr, addHaar_smul_of_nonneg μ hr.le]

/-- **The open and the closed ball of a seminorm of a positive radius have the same measure.**
The closed balls of the radii `t < r` lie in the open ball of radius `r`, and their measures
`t ^ d μ (p.closedBall 0 1)` tend to `r ^ d μ (p.closedBall 0 1)`. -/
theorem addHaar_ball_zero_eq_closedBall_zero (hr : 0 < r) :
    μ (p.ball 0 r) = μ (p.closedBall 0 r) := by
  refine le_antisymm (measure_mono (p.ball_subset_closedBall 0 r)) ?_
  rw [p.addHaar_closedBall_zero μ hr]
  have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t ^ finrank ℝ E) * μ (p.closedBall 0 1))
      (𝓝[<] r) (𝓝 (ENNReal.ofReal (r ^ finrank ℝ E) * μ (p.closedBall 0 1))) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hr _)).ne')
    exact (ENNReal.continuous_ofReal.comp (continuous_pow _)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  rw [← p.addHaar_closedBall_zero μ ht.1]
  exact measure_mono fun x hx ↦ p.mem_ball_zero.2 ((p.mem_closedBall_zero.1 hx).trans_lt ht.2)

/-! ### Thin shells -/

/-- **The shell of width `η` over the radius `δ > 0` of a seminorm**: its measure is
`((δ + η) ^ d - δ ^ d)` times that of the closed unit ball, at most `d η (δ + η) ^ (d - 1)` times
it (Supplement, the proof of `eq:excess-tests`, "by homogeneity of the norm ball"). -/
theorem measureReal_closedBall_sdiff_ball_le (h₁ : μ (p.closedBall 0 1) ≠ ∞) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 ≤ η) :
    μ.real (p.closedBall 0 (δ + η) \ p.ball 0 δ) ≤
      finrank ℝ E * η * (δ + η) ^ (finrank ℝ E - 1) * μ.real (p.closedBall 0 1) := by
  have hδη : 0 < δ + η := by linarith
  have hsub : p.ball 0 δ ⊆ p.closedBall 0 (δ + η) :=
    (p.ball_subset_closedBall 0 δ).trans (closedBall_mono (by linarith))
  have hmeas : MeasurableSet (p.ball 0 δ) := by
    have hp : Continuous p := continuousOn_univ.mp (p.convexOn.continuousOn isOpen_univ)
    rw [ball_zero_eq]
    exact (isOpen_lt hp continuous_const).measurableSet
  rw [measureReal_sdiff hsub hmeas (by rw [p.addHaar_closedBall_zero μ hδη]; finiteness),
    measureReal_def (s := p.ball 0 δ), p.addHaar_ball_zero_eq_closedBall_zero μ hδ,
    ← measureReal_def, p.measureReal_closedBall_zero μ hδη, p.measureReal_closedBall_zero μ hδ,
    ← sub_mul]
  gcongr
  calc (δ + η) ^ finrank ℝ E - δ ^ finrank ℝ E
      ≤ |(δ + η) ^ finrank ℝ E - δ ^ finrank ℝ E| := le_abs_self _
    _ ≤ |δ + η - δ| * finrank ℝ E * max |δ + η| |δ| ^ (finrank ℝ E - 1) := abs_pow_sub_pow_le ..
    _ = finrank ℝ E * η * (δ + η) ^ (finrank ℝ E - 1) := by
      rw [add_sub_cancel_left, abs_of_nonneg hη, abs_of_pos hδη, abs_of_pos hδ,
        max_eq_left (by linarith), mul_comm η]

/-- **The shell of width `η` over the radius `δ > 0` inside the ball of radius `R ≥ δ + η`** has at
most the fraction `d η / δ` of the measure of that ball (Supplement, the proof of
`eq:excess-tests`). -/
theorem measureReal_closedBall_sdiff_ball_le_div (h₁ : μ (p.closedBall 0 1) ≠ ∞) {δ η R : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hR : δ + η ≤ R) :
    μ.real (p.closedBall 0 (δ + η) \ p.ball 0 δ) ≤
      finrank ℝ E * (η / δ) * μ.real (p.closedBall 0 R) := by
  have hR₀ : 0 < R := by linarith
  refine (p.measureReal_closedBall_sdiff_ball_le μ h₁ hδ hη).trans ?_
  rw [p.measureReal_closedBall_zero μ hR₀, ← mul_assoc]
  gcongr ?_ * _
  generalize finrank ℝ E = d
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, mul_assoc, mul_assoc]
    gcongr _ * ?_
    calc η * (δ + η) ^ k = η / δ * (δ * (δ + η) ^ k) := by field_simp
      _ ≤ η / δ * (R * R ^ k) := by gcongr; linarith
      _ = η / δ * R ^ (k + 1) := by ring

end Seminorm
