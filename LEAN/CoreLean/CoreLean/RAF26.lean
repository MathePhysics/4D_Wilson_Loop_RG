module

public import CoreLean.WalkCalculusII
public import Mathlib.Tactic.Monotonicity.Lemmas
public import BakerCampbellHausdorff.AnalyticLog
public import BakerCampbellHausdorff.Dexp
public import BakerCampbellHausdorff.LogExp
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Ring.Action.Pointwise.Finset
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-! # `prop:action-fluctuation`, RAF26: the analytic part of the minimum argument

Proof of `prop:action-fluctuation`, *the last statement*: "the function `f(B)` … has a minimum at `B = 0`, where it
vanishes. … it is the restriction of a holomorphic function of `B` …; so its part of the first order vanishes on the
real subspace, and hence, being complex linear, on the complex one."
* `deriv_zero_of_real_min`: a function `Ψ` with derivative `λ` at `0`, `Ψ(0) = 0`, real with nonnegative values along
  the real line `t ↦ tv` near `0`, has `λv = 0`.
* `hasFDerivAt_zero_of_sq`: a function bounded by `C‖B‖²` near `0` has derivative `0` there.
* `quad_hasFDerivAt_zero`: `b ↦ ½⟨Lb, ΓLb⟩` has derivative `0` at `0`. -/

namespace CoreLean.WalkLocal

open Filter Topology Asymptotics

noncomputable section

/-- **The first-order part of a function with a real minimum on a real line vanishes.** -/
theorem deriv_zero_of_real_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ψ : E → ℂ}
    {ℓ : E →L[ℂ] ℂ} (hΨ : HasFDerivAt Ψ ℓ 0) (h0 : Ψ 0 = 0) (v : E)
    (hmin : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ (Ψ ((t : ℂ) • v)).re ∧ (Ψ ((t : ℂ) • v)).im = 0) : ℓ v = 0 := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ) • v) v 0 := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const v
    simpa using h1
  have hΨ' : HasFDerivAt Ψ (ℓ.restrictScalars ℝ) ((((0 : ℝ) : ℂ)) • v) := by
    simpa using hΨ.restrictScalars ℝ
  have hφ : HasDerivAt (fun t : ℝ => Ψ ((t : ℂ) • v)) (ℓ v) 0 := by
    exact hΨ'.comp_hasDerivAt (0 : ℝ) hc
  have hre : HasDerivAt (fun t : ℝ => (Ψ ((t : ℂ) • v)).re) (ℓ v).re 0 := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ
  have him : HasDerivAt (fun t : ℝ => (Ψ ((t : ℂ) • v)).im) (ℓ v).im 0 := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ
  have hmin' : IsLocalMin (fun t : ℝ => (Ψ ((t : ℂ) • v)).re) 0 := by
    filter_upwards [hmin] with t ht
    simp only [Complex.ofReal_zero, zero_smul, h0, Complex.zero_re]
    exact ht.1
  have h1 : (ℓ v).re = 0 := hmin'.hasDerivAt_eq_zero hre
  have hz : (fun t : ℝ => (Ψ ((t : ℂ) • v)).im) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    hmin.mono fun t ht => ht.2
  have h2 : (ℓ v).im = 0 := him.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz)
  exact Complex.ext h1 h2

/-- **A function bounded by `C‖B‖²` near `0` has derivative `0` there.** -/
theorem hasFDerivAt_zero_of_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {R : E → F} {C : ℝ} (hR : ∀ᶠ B in 𝓝 (0 : E), ‖R B‖ ≤ C * ‖B‖ ^ 2) :
    HasFDerivAt R (0 : E →L[ℂ] F) 0 := by
  have hR0 : R 0 = 0 := by
    have h := hR.self_of_nhds
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
    exact norm_le_zero_iff.1 h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, hR0, sub_zero, zero_apply]
  have hO : (fun B : E => R B) =O[𝓝 0] fun B : E => ‖B‖ ^ 2 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hR] with B hB
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖B‖)] using hB
  exact hO.trans_isLittleO (isLittleO_norm_pow_id (by norm_num : 1 < 2))

/-- **A quadratic form along a linear map has derivative `0` at `0`.** -/
theorem quad_hasFDerivAt_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (Bc : F →L[ℂ] F →L[ℂ] ℂ) (Γc : F →L[ℂ] F) (L : E →L[ℂ] F) :
    HasFDerivAt (fun b => (1 / 2 : ℂ) * Bc (L b) (Γc (L b))) (0 : E →L[ℂ] ℂ) 0 := by
  apply hasFDerivAt_zero_of_sq (C := ‖(1 / 2 : ℂ)‖ * ‖Bc‖ * ‖Γc‖ * ‖L‖ ^ 2)
  refine Filter.Eventually.of_forall fun b => ?_
  rw [norm_mul]
  have h1 : ‖Bc (L b) (Γc (L b))‖ ≤ ‖Bc‖ * ‖L b‖ * ‖Γc (L b)‖ := Bc.le_opNorm₂ _ _
  have h2 : ‖Γc (L b)‖ ≤ ‖Γc‖ * ‖L b‖ := Γc.le_opNorm _
  have h3 : ‖L b‖ ≤ ‖L‖ * ‖b‖ := L.le_opNorm _
  have h0 : 0 ≤ ‖L b‖ := norm_nonneg _
  calc ‖(1 / 2 : ℂ)‖ * ‖Bc (L b) (Γc (L b))‖ ≤ ‖(1 / 2 : ℂ)‖ * (‖Bc‖ * ‖L b‖ * (‖Γc‖ * ‖L b‖)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = ‖(1 / 2 : ℂ)‖ * ‖Bc‖ * ‖Γc‖ * ‖L b‖ ^ 2 := by ring
    _ ≤ ‖(1 / 2 : ℂ)‖ * ‖Bc‖ * ‖Γc‖ * (‖L‖ * ‖b‖) ^ 2 := by gcongr
    _ = ‖(1 / 2 : ℂ)‖ * ‖Bc‖ * ‖Γc‖ * ‖L‖ ^ 2 * ‖b‖ ^ 2 := by ring

end

end CoreLean.WalkLocal
