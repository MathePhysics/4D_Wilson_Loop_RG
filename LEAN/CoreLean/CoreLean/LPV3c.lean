module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import CoreLean.WalkProduct
public import CoreLean.PotentialOrders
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

/-! # `lem:layer-pair`(vi), LPV3c: the numbers

With `t = γ₀ = L³C⁰(α₀+α₁)`, `n' = 2C⁰α₁`, `C = 2L³C⁰`, `M_⋆^{AA} ≤ KM_⋆`, `c'₅ = c'^{AA}_5/K` and `B'₂ = KB'^{AA}_2 + 1`,
the conditions of (vi) give those of `lem:argument-admissible`(ii) (`eq:argument-admissible-step` and
`eq:argument-admissible-family`).
* `vi_numbers`. -/

noncomputable section

namespace CoreLean
namespace RetainedSmallField

theorem vi_numbers {L K C0 s α₁ MA M c5A B2A γ cG w : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hC0 : 0 < C0) (hs : 0 ≤ s)
    (hα₁ : 0 ≤ α₁) (hMA : MA ≤ K * M) (hMA0 : 0 ≤ MA) (hB2A : 0 ≤ B2A) (hw : 1 ≤ w)
    (h1 : M * (2 * L ^ 3 * C0) * s ≤ c5A / K)
    (h2 : 16 * L ^ 3 * w * (2 * L ^ 3 * C0) * s < γ)
    (h3 : 2 * L ^ 2 * (K * B2A + 1) * M * (2 * L ^ 3 * C0) * s + L ^ 2 * w * (2 * L ^ 3 * C0) * α₁ < cG) :
    MA * (L ^ 3 * (C0 * s)) ≤ c5A ∧
    2 * L ^ 2 * B2A * MA * (L ^ 3 * (C0 * s)) + L ^ 2 * w * (2 * (C0 * α₁)) < cG ∧
    16 * L ^ 3 * w * (L ^ 3 * (C0 * s)) < γ := by
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by linarith
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hM0 : 0 ≤ M := by
    have : 0 ≤ K * M := hMA0.trans hMA
    exact (mul_nonneg_iff_of_pos_left hK0).1 this
  have hx : 0 ≤ L ^ 3 * (C0 * s) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- `M_⋆^{AA}t ≤ c'₅`
    have h1' : K * (M * (2 * L ^ 3 * C0) * s) ≤ c5A := by
      have := mul_le_mul_of_nonneg_left h1 hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    calc MA * (L ^ 3 * (C0 * s)) ≤ K * M * (L ^ 3 * (C0 * s)) := mul_le_mul_of_nonneg_right hMA hx
      _ ≤ K * (M * (2 * L ^ 3 * C0) * s) := by
          have : 0 ≤ K * M * (L ^ 3 * (C0 * s)) := by positivity
          nlinarith
      _ ≤ c5A := h1'
  · have hA : 2 * L ^ 2 * B2A * MA * (L ^ 3 * (C0 * s)) ≤
        2 * L ^ 2 * (K * B2A + 1) * M * (2 * L ^ 3 * C0) * s := by
      have e1 : 2 * L ^ 2 * B2A * MA * (L ^ 3 * (C0 * s)) ≤ 2 * L ^ 2 * B2A * (K * M) * (L ^ 3 * (C0 * s)) := by
        have : 0 ≤ 2 * L ^ 2 * B2A := by positivity
        have := mul_le_mul_of_nonneg_left hMA this
        nlinarith
      have e2 : 2 * L ^ 2 * B2A * (K * M) * (L ^ 3 * (C0 * s)) ≤
          2 * L ^ 2 * (K * B2A + 1) * M * (2 * L ^ 3 * C0) * s := by
        have h0 : 0 ≤ L ^ 2 * M * L ^ 3 * C0 * s := by positivity
        have h0' : 0 ≤ L ^ 2 * B2A * K * M * L ^ 3 * C0 * s := by positivity
        nlinarith
      linarith
    have hB : L ^ 2 * w * (2 * (C0 * α₁)) ≤ L ^ 2 * w * (2 * L ^ 3 * C0) * α₁ := by
      have h0 : 0 ≤ L ^ 2 * w * C0 * α₁ := by
        have : 0 ≤ w := by linarith
        positivity
      nlinarith
    linarith
  · have : 16 * L ^ 3 * w * (L ^ 3 * (C0 * s)) ≤ 16 * L ^ 3 * w * (2 * L ^ 3 * C0) * s := by
      have h0 : 0 ≤ L ^ 3 * w * L ^ 3 * C0 * s := by
        have : 0 ≤ w := by linarith
        positivity
      nlinarith
    linarith

end RetainedSmallField
end CoreLean

end
