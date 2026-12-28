module

public import Mathlib.Analysis.Complex.Schwarz
public import CoreLean.OpNorm
public import Mathlib.Tactic.Monotonicity.Lemmas
public import BakerCampbellHausdorff.AnalyticLog
public import BakerCampbellHausdorff.Dexp
public import BakerCampbellHausdorff.ExpBounds
public import BakerCampbellHausdorff.Lie
public import BakerCampbellHausdorff.LogExp
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Action.Pointwise.Finset
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.ODE.ExistUnique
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
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-! # `prop:space-stability`(ii), SS6l: the lemma of Schwarz

Proof of (ii), "The lemma of Schwarz": "The function `φ(λ) ≔ ℓ(P(Rλ) − P(0))/(2C_stε₁(a₀/a_m)²)` is holomorphic on the
unit disc, bounded by `1` there by `eq:stability-crude`, and vanishes at `0`; by the lemma of Schwarz,
`|φ(1/R)| ≤ 1/R`. Taking the supremum over `ℓ`, `|P(1) − P(0)| ≤ (2C_stε₁/R)(a₀/a_m)²` [...] The same argument with the
operator norm in the place of `|·|` gives `a_m³‖I(1) − I(0)‖ ≤ ½λ_mα₀`." A function holomorphic on the disc `|τ| < R`,
`R > 1`, with values of norm at most `b`, maps the disc into the closed ball of radius `2b` about its value at `0`, so
the lemma of Schwarz in the form `Complex.dist_le_div_mul_dist_of_mapsTo_ball` gives `‖f(1) − f(0)‖ ≤ 2b/R`
(`schwarz_diff`; no functionals `ℓ` are needed). For the Hilbert–Schmidt norm, `hs ≤ ‖·‖ ≤ √N hs` gives
`hs(f(1) − f(0)) ≤ 2√Nb/R` (`schwarz_hs`).
* `schwarz_diff`, `schwarz_hs`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The lemma of Schwarz for a bounded holomorphic function on the disc `|τ| < R`.** -/
theorem schwarz_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) {R b : ℝ} (hR : 1 < R)
    (hf : ∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ f τ) (hb : ∀ τ : ℂ, ‖τ‖ < R → ‖f τ‖ ≤ b) :
    ‖f 1 - f 0‖ ≤ 2 * b / R := by
  have hd : DifferentiableOn ℂ f (ball 0 R) := fun τ hτ =>
    (hf τ (mem_ball_zero_iff.1 hτ)).differentiableAt.differentiableWithinAt
  have h0 : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; linarith
  have hmaps : MapsTo f (ball 0 R) (closedBall (f 0) (2 * b)) := fun τ hτ => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hb τ (mem_ball_zero_iff.1 hτ)
    have h2 := hb 0 h0
    have h3 := norm_sub_le (f τ) (f 0)
    linarith only [h1, h2, h3]
  have hz : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h
  exact h

/-- **The lemma of Schwarz for the Hilbert–Schmidt norm.** -/
theorem schwarz_hs (f : ℂ → Mat) {R b : ℝ} (hR : 1 < R) (hf : ∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ f τ)
    (hb : ∀ τ : ℂ, ‖τ‖ < R → hs (f τ) ≤ b) : hs (f 1 - f 0) ≤ 2 * (Real.sqrt N * b) / R := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h := schwarz_diff f hR hf fun τ hτ =>
    (opNorm_le_sqrt_mul_hs (f τ)).trans (mul_le_mul_of_nonneg_left (hb τ hτ) hsq)
  exact (hs_le_opNorm hN _).trans h

end RetainedSmallField
end CoreLean

end
