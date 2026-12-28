module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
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
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.TorusIntegral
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

/-! # The difference of the old terms as the sum of the constituents

BALABAN_CORE.tex, proof of `prop:localised-action`(i): "Summing over `τ`, and exchanging the finite sums, we find that the
difference of the old terms is the sum of `𝖪_𝔠` at `q_b` and `𝓗_n` over all the constituents".

`old_terms_sum_split`: let `𝒯` be the (finite) set of the old terms, `d_τ` the difference of a term, `D_τ` the sum of its
constituents if it is treated directly, and `s_□(τ)` the summand of `τ` in `𝖪_□`, which vanishes unless `τ ∈ 𝒯` is treated by
its box. If `d_τ = D_τ` for the terms treated directly and `d_τ = Σ_□ s_□(τ)` for the others, then
`Σ_{τ ∈ 𝒯} d_τ = Σ_{τ ∈ 𝒯, direct} D_τ + Σ_□ Σ_τ s_□(τ)`; with `𝖪_□ = Σ_τ s_□(τ)` (`KCube_eq_finsum`) the last sum is
`Σ_□ 𝖪_□`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- **The sum of the differences of the old terms, split into the direct terms and the cubes** (see the module
documentation). -/
theorem old_terms_sum_split {T ι : Type*} [Fintype ι] (𝒯 : Finset T) (box : T → Prop) [DecidablePred box]
    (d D : T → ℂ) (s : ι → T → ℂ) (hs : ∀ i τ, s i τ ≠ 0 → τ ∈ 𝒯 ∧ box τ)
    (hdir : ∀ τ ∈ 𝒯, ¬ box τ → d τ = D τ) (hbox : ∀ τ ∈ 𝒯, box τ → d τ = ∑ i, s i τ) :
    ∑ τ ∈ 𝒯, d τ = ∑ τ ∈ 𝒯, (if box τ then 0 else D τ) + ∑ i, ∑ᶠ τ, s i τ := by
  have hfin : ∀ i, ∑ᶠ τ, s i τ = ∑ τ ∈ 𝒯, s i τ := fun i =>
    finsum_eq_sum_of_support_subset _ fun τ hτ => (hs i τ hτ).1
  simp only [hfin]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  by_cases hb : box τ
  · rw [if_pos hb, zero_add, hbox τ hτ hb]
  · rw [if_neg hb, hdir τ hτ hb]
    have : ∀ i, s i τ = 0 := fun i => by
      by_contra h
      exact hb (hs i τ h).2
    simp [this]

end RetainedSmallField
end CoreLean
