module

public import CoreLean.LAIII4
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
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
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
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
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

/-! # `prop:localised-action`(iii): the sum over the unions `Y₀` of the constituents of the third kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind": "Let `□ ∈ 𝒢_l` and
`Y₀ ⊃ □̂₀` with `Y₀^{∼2} = Y`. The set `□̂₀` consists of at most `12⁴` cubes of `π_n`, and `#(Y) ⩽ 5⁴#(Y₀)`; so
`#(Y₀ ∖ □̂₀) ⩾ 5^{−4}#(Y) − 12⁴`, and there are at most `2^{#(Y)}` unions `Y₀ ⊂ Y`. Since
`κ₁ − 1 ⩾ 5⁴(κ + 1 + log 2)`, `eq:constituent-expansion` gives `Σ_{Y₀}|f_{□,Y₀}| ⩽ e^{12⁴κ₁}e^{−(κ+1)#(Y)}sup_s|f_□(s)|`."

In the generic form of `Vcons` (the enlargement `e`, the centres `C k`, the terms `t k σ`):

* `sum_third_le`: if `Y₀ ⊂ e(Y₀)`, `#(e(Y₀)) ⩽ 5⁴#(Y₀)`, `#(C k) ⩽ b`, and `‖t k σ‖ ⩽ F_k e^{−(κ₁−1)#(σ)}`, then the
  norm of the fourth term `Σ_{Y₀ : e(Y₀) = Y} Σ_{k ∈ K₃, C k ⊂ Y₀} t k (Y₀ ∖ C k)` is at most
  `e^{bκ₁}e^{−(κ+1)#(Y)} Σ_{k ∈ K₃, C k ⊂ Y} F_k`. The two sums are exchanged (a union `Y₀` lies in `e(Y₀) = Y`), and
  for one `k` the unions are at most `#(2^Y) = 2^{#(Y)}` (`third_kind_exp_le`, `third_kind_sum_le`). -/

open Finset

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {α ι M : Type*} [DecidableEq α] [SeminormedAddCommGroup M]

/-- **The sum over the unions `Y₀` of the constituents of the third kind** (see the module documentation). -/
theorem sum_third_le (𝒰 : Finset α) (K₃ : Finset ι) (C : ι → Finset α) (e : Finset α → Finset α)
    (t : ι → Finset α → M) (Y : Finset α) {κ κ₁ b : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hκ₁ : 1 ≤ κ₁)
    (hκκ : 5 ^ 4 * (κ + 1 + Real.log 2) ≤ κ₁ - 1) (he : ∀ Y₀ ⊆ 𝒰, Y₀ ⊆ e Y₀)
    (hcard : ∀ Y₀ ⊆ 𝒰, ((e Y₀).card : ℝ) ≤ 5 ^ 4 * Y₀.card) (hC : ∀ k ∈ K₃, ((C k).card : ℝ) ≤ b)
    (F : ι → ℝ) (ht : ∀ k ∈ K₃, ∀ σ, ‖t k σ‖ ≤ F k * Real.exp (-(κ₁ - 1) * σ.card)) :
    ‖∑ Y₀ ∈ 𝒰.powerset.filter (fun Y₀ => e Y₀ = Y), ∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), t k (Y₀ \ C k)‖ ≤
      Real.exp (b * κ₁) * Real.exp (-((κ + 1) * Y.card)) * ∑ k ∈ K₃.filter (fun k => C k ⊆ Y), F k := by
  set P := 𝒰.powerset.filter (fun Y₀ => e Y₀ = Y) with hP
  -- a union `Y₀` of the sum lies in `e(Y₀) = Y`
  have hPY : ∀ Y₀ ∈ P, Y₀ ⊆ Y := fun Y₀ hY₀ => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hY₀
    exact h2 ▸ he Y₀ (Finset.mem_powerset.1 h1)
  -- the exchange of the two sums
  have hswap : ∑ Y₀ ∈ P, ∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), ‖t k (Y₀ \ C k)‖ =
      ∑ k ∈ K₃.filter (fun k => C k ⊆ Y), ∑ Y₀ ∈ P.filter (fun Y₀ => C k ⊆ Y₀), ‖t k (Y₀ \ C k)‖ := by
    refine Finset.sum_comm' fun Y₀ k => ?_
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hY₀, hk, hkY₀⟩
      exact ⟨⟨hY₀, hkY₀⟩, hk, hkY₀.trans (hPY Y₀ hY₀)⟩
    · rintro ⟨⟨hY₀, hkY₀⟩, hk, -⟩
      exact ⟨hY₀, hk, hkY₀⟩
  -- the bound for one `k`
  have hone : ∀ k ∈ K₃.filter (fun k => C k ⊆ Y),
      ∑ Y₀ ∈ P.filter (fun Y₀ => C k ⊆ Y₀), ‖t k (Y₀ \ C k)‖ ≤
        F k * (Real.exp (b * κ₁) * Real.exp (-((κ + 1) * Y.card))) := by
    intro k hk
    have hk₃ := (Finset.mem_filter.1 hk).1
    have hF : 0 ≤ F k := by
      have h1 := ht k hk₃ ∅
      exact le_trans (norm_nonneg _) (le_trans h1 (by simp))
    have hU : ((P.filter (fun Y₀ => C k ⊆ Y₀)).card : ℝ) ≤ (2 : ℝ) ^ (Y.card : ℝ) := by
      have h1 : (P.filter (fun Y₀ => C k ⊆ Y₀)).card ≤ Y.powerset.card :=
        Finset.card_le_card fun Y₀ hY₀ => Finset.mem_powerset.2 (hPY Y₀ (Finset.mem_filter.1 hY₀).1)
      rw [Finset.card_powerset] at h1
      rw [Real.rpow_natCast]
      exact_mod_cast h1
    have hsum := third_kind_sum_le (P.filter (fun Y₀ => C k ⊆ Y₀)) (κ := κ) (κ₁ := κ₁) (b := b) hU
      (fun Y₀ => Real.exp (-(κ₁ - 1) * ((Y₀ \ C k).card : ℝ))) fun Y₀ hY₀ => by
        obtain ⟨hY₀P, hkY₀⟩ := Finset.mem_filter.1 hY₀
        have hY₀𝒰 : Y₀ ⊆ 𝒰 := Finset.mem_powerset.1 (Finset.mem_filter.1 hY₀P).1
        have heY : e Y₀ = Y := (Finset.mem_filter.1 hY₀P).2
        have hy : (Y.card : ℝ) ≤ 5 ^ 4 * Y₀.card := heY ▸ hcard Y₀ hY₀𝒰
        -- `#(Y₀) − b ⩽ #(Y₀ ∖ C k)`
        have hs : (Y₀.card : ℝ) - b ≤ ((Y₀ \ C k).card : ℝ) := by
          have h1 : (Y₀ \ C k).card + (C k).card = Y₀.card := Finset.card_sdiff_add_card_eq_card hkY₀
          have h2 : ((Y₀ \ C k).card : ℝ) + (C k).card = Y₀.card := by exact_mod_cast h1
          linarith only [h2, hC k hk₃]
        exact third_kind_exp_le hb hκ hκ₁ hκκ hy hs (Nat.cast_nonneg _)
    calc ∑ Y₀ ∈ P.filter (fun Y₀ => C k ⊆ Y₀), ‖t k (Y₀ \ C k)‖
        ≤ ∑ Y₀ ∈ P.filter (fun Y₀ => C k ⊆ Y₀), F k * Real.exp (-(κ₁ - 1) * ((Y₀ \ C k).card : ℝ)) :=
          Finset.sum_le_sum fun Y₀ _ => ht k hk₃ _
      _ = F k * ∑ Y₀ ∈ P.filter (fun Y₀ => C k ⊆ Y₀), Real.exp (-(κ₁ - 1) * ((Y₀ \ C k).card : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ F k * (Real.exp (b * κ₁) * Real.exp (-((κ + 1) * Y.card))) := mul_le_mul_of_nonneg_left hsum hF
  calc ‖∑ Y₀ ∈ P, ∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), t k (Y₀ \ C k)‖
      ≤ ∑ Y₀ ∈ P, ‖∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), t k (Y₀ \ C k)‖ := norm_sum_le _ _
    _ ≤ ∑ Y₀ ∈ P, ∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), ‖t k (Y₀ \ C k)‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ k ∈ K₃.filter (fun k => C k ⊆ Y), ∑ Y₀ ∈ P.filter (fun Y₀ => C k ⊆ Y₀), ‖t k (Y₀ \ C k)‖ := hswap
    _ ≤ ∑ k ∈ K₃.filter (fun k => C k ⊆ Y), F k * (Real.exp (b * κ₁) * Real.exp (-((κ + 1) * Y.card))) :=
        Finset.sum_le_sum hone
    _ = Real.exp (b * κ₁) * Real.exp (-((κ + 1) * Y.card)) * ∑ k ∈ K₃.filter (fun k => C k ⊆ Y), F k := by
        rw [← Finset.sum_mul, mul_comm]

end RetainedUnit
end CoreLean
