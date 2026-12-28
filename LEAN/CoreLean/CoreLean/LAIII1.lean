module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import CoreLean.WalkProduct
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
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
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
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Tilted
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

/-! # `prop:localised-action`(iii): the bound of the form `𝒬`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the form `𝒬`": "Since `g‖A‖_∞ < ε^f ⩽ ½r_*` and
`d_n(Y) ⩽ #(Y)`, a spanning tree of the cubes of `Y` with respect to sharing a wall giving a connected set of the length
`(#(Y) − 1)Ma_n` through their centres, `eq:remainder-local-bounds` gives the first bound `eq:localised-action-bounds`
for `C₁₀ ⩾ C_rl e^{640κ₁}` and `q ⩾ 4`, because `κ₁ − 2 ⩾ 4κ`."

* `form_bound_of_rl`: the arithmetic of this step. From the bound `K e^{640κ₁} M⁴ (g‖A‖) e^{−(κ₁−2)#(Y)}` of
  `remainder_local`(iii), with `g‖A‖ ⩽ ε`, `1 ⩽ M`, `4 ⩽ q`, `4κ ⩽ κ₁ − 2`, `0 ⩽ κ` and `d ⩽ #(Y)`, the bound
  `K e^{640κ₁} ε M^q e^{−2κ(d + #(Y))}`.
* `d_n(Y) ⩽ #(Y) − 1` (the spanning tree) is `PairTerms.linearSize_le_card`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

/-- **The arithmetic of the bound of the form `𝒬`** (see the module documentation). -/
theorem form_bound_of_rl {x K κ₁ κ ε gA M d c : ℝ} {q : ℕ} (hK : 0 ≤ K) (hgA0 : 0 ≤ gA) (hgA : gA ≤ ε)
    (hM : 1 ≤ M) (hq : 4 ≤ q) (hκ : 4 * κ ≤ κ₁ - 2) (hκ0 : 0 ≤ κ) (hdc : d ≤ c) (hc0 : 0 ≤ c)
    (h : x ≤ K * Real.exp (640 * κ₁) * M ^ 4 * gA * Real.exp (-(κ₁ - 2) * c)) :
    x ≤ K * Real.exp (640 * κ₁) * ε * M ^ q * Real.exp (-(2 * κ * (d + c))) := by
  have hKe : 0 ≤ K * Real.exp (640 * κ₁) := mul_nonneg hK (Real.exp_pos _).le
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hMq : M ^ 4 ≤ M ^ q := pow_le_pow_right₀ hM hq
  -- `(κ₁ − 2)#(Y) ⩾ 4κ#(Y) ⩾ 2κ(d + #(Y))`, as `d ⩽ #(Y)`
  have hexp : Real.exp (-(κ₁ - 2) * c) ≤ Real.exp (-(2 * κ * (d + c))) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : 4 * κ * c ≤ (κ₁ - 2) * c := mul_le_mul_of_nonneg_right hκ hc0
    have h2 : 2 * κ * d ≤ 2 * κ * c := mul_le_mul_of_nonneg_left hdc (by linarith only [hκ0])
    linarith only [h1, h2]
  have hε0 : 0 ≤ ε := le_trans hgA0 hgA
  calc x ≤ K * Real.exp (640 * κ₁) * M ^ 4 * gA * Real.exp (-(κ₁ - 2) * c) := h
    _ ≤ K * Real.exp (640 * κ₁) * M ^ q * ε * Real.exp (-(2 * κ * (d + c))) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMq hKe) hgA hgA0
          (mul_nonneg hKe (pow_nonneg hM0 q))) hexp (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg hKe (pow_nonneg hM0 q)) hε0)
    _ = K * Real.exp (640 * κ₁) * ε * M ^ q * Real.exp (-(2 * κ * (d + c))) := by ring

end RetainedUnit
end CoreLean
