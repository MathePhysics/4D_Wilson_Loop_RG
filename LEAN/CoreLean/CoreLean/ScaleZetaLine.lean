module

public import CoreLean.StepCubeZeta
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Module.ModuleTopology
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
public import Mathlib.Algebra.Order.Chebyshev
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
public import Mathlib.Analysis.Complex.Schwarz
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
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-! # `lem:scale-partition`(iv): the function `ζ₀` on the line

BALABAN_CORE.tex (`959793639893`), proof of `lem:scale-partition`(iv): "The function `ζ^{(m)}_□` is smooth, with partial
derivatives of the first order of at most `5/(Ma_m)` and of the second order of at most `25/(Ma_m)²` in modulus, by the
bounds of `ζ₀`", with the bounds `K₁`, `K₂` of the derivatives of `ζ₀` in the place of `5` (FINDINGS, `def:step-cubes`,
11 Dec 2026: the bound `5` of `ζ₀''` is impossible).

`zeta0_diff_bounds`: there are `K₁, K₂ ⩾ 0` with `|ζ₀(a) − ζ₀(b)| ⩽ K₁|a − b|` and
`|ζ₀(a + e) − ζ₀(a) − ζ₀(b + e) + ζ₀(b)| ⩽ K₂|e||a − b|`, by the mean value inequality for `ζ₀` and for
`x ↦ ζ₀(x + e) − ζ₀(x)`, whose derivative `ζ₀'(x + e) − ζ₀'(x)` is at most `K₂|e|`. -/

noncomputable section

namespace CoreLean
namespace StepCubes

/-- **The difference bounds of `ζ₀`** (see the module documentation). -/
theorem zeta0_diff_bounds : ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    (∀ a b : ℝ, |zeta0 a - zeta0 b| ≤ K₁ * |a - b|) ∧
    ∀ a b e : ℝ, |zeta0 (a + e) - zeta0 a - (zeta0 (b + e) - zeta0 b)| ≤ K₂ * |e| * |a - b| := by
  obtain ⟨K₁, hK₁, h1⟩ := zeta0_deriv_bound
  obtain ⟨K₂, hK₂, h2⟩ := zeta0_deriv2_bound
  have hd : ∀ x, DifferentiableAt ℝ zeta0 x := fun x => (zeta0_contDiff (n := 1)).differentiable (by norm_num) x
  have hd' : ∀ x, DifferentiableAt ℝ (deriv zeta0) x := fun x =>
    (zeta0_deriv_contDiff.differentiable (by norm_num)) x
  refine ⟨K₁, K₂, hK₁, hK₂, fun a b => ?_, fun a b e => ?_⟩
  · have := Convex.norm_image_sub_le_of_norm_deriv_le (f := zeta0) (s := Set.univ) (C := K₁)
      (fun x _ => hd x) (fun x _ => by rw [Real.norm_eq_abs]; exact h1 x) convex_univ (Set.mem_univ b)
      (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using this
  · -- `ζ₀'` is `K₂`-Lipschitz
    have hlip : ∀ x y : ℝ, |deriv zeta0 x - deriv zeta0 y| ≤ K₂ * |x - y| := fun x y => by
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv zeta0) (s := Set.univ) (C := K₂)
        (fun x _ => hd' x) (fun x _ => by rw [Real.norm_eq_abs]; exact h2 x) convex_univ (Set.mem_univ y)
        (Set.mem_univ x)
      simpa [Real.norm_eq_abs] using this
    -- `g(x) = ζ₀(x + e) − ζ₀(x)` has `|g'| ⩽ K₂|e|`
    set g : ℝ → ℝ := fun x => zeta0 (x + e) - zeta0 x with hg
    have hgd : ∀ x, HasDerivAt g (deriv zeta0 (x + e) - deriv zeta0 x) x := fun x => by
      have h1 : HasDerivAt (fun x => zeta0 (x + e)) (deriv zeta0 (x + e)) x := by
        have := (hd (x + e)).hasDerivAt.comp x ((hasDerivAt_id x).add_const e)
        rwa [mul_one] at this
      exact h1.sub (hd x).hasDerivAt
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.univ) (C := K₂ * |e|)
      (fun x _ => (hgd x).differentiableAt) (fun x _ => by
        rw [(hgd x).deriv, Real.norm_eq_abs]
        have := hlip (x + e) x
        rwa [add_sub_cancel_left] at this) convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [hg, Real.norm_eq_abs] using this

end StepCubes
end CoreLean

end
