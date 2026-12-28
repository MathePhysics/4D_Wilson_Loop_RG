module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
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

/-! # `lem:scale-partition`(iv): the product rule for differences

BALABAN_CORE.tex (`959793639893`), proof of `lem:scale-partition`(iv): "For functions `f₁, …, f_p` with values in
`[0, 1]`, `|∂_μΠ_if_i| ⩽ Σ_i|∂_μf_i|` and `|∂_μ∂_νΠ_if_i| ⩽ Σ_i|∂_μ∂_νf_i| + (Σ_i max_κ|∂_κf_i|)²`", in differences: for
the values `f_i(a), f_i(b), f_i(c), f_i(d)` at the four corners `a = z + δ + ε`, `b = z + δ`, `c = z + ε`, `d = z`,
* `prod_step`: `|Π_if_i(a) − Π_if_i(b)| ⩽ Σ_i|f_i(a) − f_i(b)|`;
* `prod_d2`: if the `δ`-steps `f_i(b) − f_i(d)`, `f_i(a) − f_i(c)` are at most `x_i`, the `ε`-steps `f_i(c) − f_i(d)`,
  `f_i(a) − f_i(b)` at most `y_i`, and the mixed differences at most `z_i`, then the mixed difference of the product is
  at most `Σ_iz_i + (Σ_ix_i)(Σ_iy_i)`, by the identity
  `Δ²(fg) = Δ²f·g(a) + f(c)Δ²g + (f(b) − f(d))(g(a) − g(b)) + (f(c) − f(d))(g(b) − g(d))` and induction. -/

open scoped BigOperators

noncomputable section

namespace CoreLean
namespace StepCubes

variable {ι : Type*} [DecidableEq ι]

/-- **The step of a product.** -/
theorem prod_step (s : Finset ι) (fa fb : ι → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ fa i) (ha1 : ∀ i ∈ s, fa i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ fb i) (hb1 : ∀ i ∈ s, fb i ≤ 1) :
    |∏ i ∈ s, fa i - ∏ i ∈ s, fb i| ≤ ∑ i ∈ s, |fa i - fb i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ih' := ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj)) (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb0 j (Finset.mem_insert_of_mem hj)) (fun j hj => hb1 j (Finset.mem_insert_of_mem hj))
    have hA0 : 0 ≤ ∏ j ∈ s, fa j := Finset.prod_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have hB1 : ∏ j ∈ s, fb j ≤ 1 := Finset.prod_le_one₀ (fun j hj => hb0 j (Finset.mem_insert_of_mem hj))
      fun j hj => hb1 j (Finset.mem_insert_of_mem hj)
    have hB0 : 0 ≤ ∏ j ∈ s, fb j := Finset.prod_nonneg fun j hj => hb0 j (Finset.mem_insert_of_mem hj)
    have hA1 : ∏ j ∈ s, fa j ≤ 1 := Finset.prod_le_one₀ (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      fun j hj => ha1 j (Finset.mem_insert_of_mem hj)
    have e : fa i * ∏ j ∈ s, fa j - fb i * ∏ j ∈ s, fb j =
        (fa i - fb i) * ∏ j ∈ s, fb j + fa i * (∏ j ∈ s, fa j - ∏ j ∈ s, fb j) := by ring
    rw [e]
    have hai0 := ha0 i (Finset.mem_insert_self i s)
    have hai1 := ha1 i (Finset.mem_insert_self i s)
    calc |(fa i - fb i) * ∏ j ∈ s, fb j + fa i * (∏ j ∈ s, fa j - ∏ j ∈ s, fb j)|
        ≤ |fa i - fb i| * |∏ j ∈ s, fb j| + |fa i| * |∏ j ∈ s, fa j - ∏ j ∈ s, fb j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |fa i - fb i| * 1 + 1 * ∑ j ∈ s, |fa j - fb j| := by
          gcongr
          · rw [abs_of_nonneg hB0]; exact hB1
          · rw [abs_of_nonneg hai0]; exact hai1
      _ = _ := by ring

/-- **The mixed second difference of a product** (see the module documentation). -/
theorem prod_d2 (s : Finset ι) (fa fb fc fd x y z : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ fa i ∧ 0 ≤ fb i ∧ 0 ≤ fc i ∧ 0 ≤ fd i)
    (h1 : ∀ i ∈ s, fa i ≤ 1 ∧ fb i ≤ 1 ∧ fc i ≤ 1 ∧ fd i ≤ 1)
    (hx : ∀ i ∈ s, |fb i - fd i| ≤ x i ∧ |fa i - fc i| ≤ x i)
    (hy : ∀ i ∈ s, |fc i - fd i| ≤ y i ∧ |fa i - fb i| ≤ y i)
    (hz : ∀ i ∈ s, |fa i - fb i - (fc i - fd i)| ≤ z i) :
    |∏ i ∈ s, fa i - ∏ i ∈ s, fb i - (∏ i ∈ s, fc i - ∏ i ∈ s, fd i)| ≤
      ∑ i ∈ s, z i + (∑ i ∈ s, x i) * ∑ i ∈ s, y i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have ih' := ih (fun j hj => h0 j (hs j hj)) (fun j hj => h1 j (hs j hj)) (fun j hj => hx j (hs j hj))
      (fun j hj => hy j (hs j hj)) (fun j hj => hz j (hs j hj))
    have hmem := Finset.mem_insert_self i s
    obtain ⟨a0, b0, c0, d0⟩ := h0 i hmem
    obtain ⟨a1, b1, c1, d1⟩ := h1 i hmem
    -- the products of the other factors and their steps
    set A := ∏ j ∈ s, fa j
    set B := ∏ j ∈ s, fb j
    set C := ∏ j ∈ s, fc j
    set D := ∏ j ∈ s, fd j
    have pA : 0 ≤ A ∧ A ≤ 1 := ⟨Finset.prod_nonneg fun j hj => (h0 j (hs j hj)).1,
      Finset.prod_le_one₀ (fun j hj => (h0 j (hs j hj)).1) fun j hj => (h1 j (hs j hj)).1⟩
    have pC : 0 ≤ C ∧ C ≤ 1 := ⟨Finset.prod_nonneg fun j hj => (h0 j (hs j hj)).2.2.1,
      Finset.prod_le_one₀ (fun j hj => (h0 j (hs j hj)).2.2.1) fun j hj => (h1 j (hs j hj)).2.2.1⟩
    have sAB : |A - B| ≤ ∑ j ∈ s, y j := (prod_step s fa fb (fun j hj => (h0 j (hs j hj)).1)
      (fun j hj => (h1 j (hs j hj)).1) (fun j hj => (h0 j (hs j hj)).2.1) (fun j hj => (h1 j (hs j hj)).2.1)).trans
      (Finset.sum_le_sum fun j hj => (hy j (hs j hj)).2)
    have sBD : |B - D| ≤ ∑ j ∈ s, x j := (prod_step s fb fd (fun j hj => (h0 j (hs j hj)).2.1)
      (fun j hj => (h1 j (hs j hj)).2.1) (fun j hj => (h0 j (hs j hj)).2.2.2)
      (fun j hj => (h1 j (hs j hj)).2.2.2)).trans (Finset.sum_le_sum fun j hj => (hx j (hs j hj)).1)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    have e : fa i * A - fb i * B - (fc i * C - fd i * D) =
        (fa i - fb i - (fc i - fd i)) * A + fc i * (A - B - (C - D)) + (fb i - fd i) * (A - B) +
          (fc i - fd i) * (B - D) := by ring
    rw [e]
    have hxi := hx i hmem
    have hyi := hy i hmem
    have hzi := hz i hmem
    have hx0 : 0 ≤ x i := (abs_nonneg _).trans hxi.1
    have hy0 : 0 ≤ y i := (abs_nonneg _).trans hyi.1
    have hX0 : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j hj => (abs_nonneg _).trans (hx j (hs j hj)).1
    have hY0 : 0 ≤ ∑ j ∈ s, y j := Finset.sum_nonneg fun j hj => (abs_nonneg _).trans (hy j (hs j hj)).1
    have t1 : |(fa i - fb i - (fc i - fd i)) * A| ≤ z i := by
      rw [abs_mul, abs_of_nonneg pA.1]
      calc |fa i - fb i - (fc i - fd i)| * A ≤ |fa i - fb i - (fc i - fd i)| * 1 :=
            mul_le_mul_of_nonneg_left pA.2 (abs_nonneg _)
        _ ≤ z i := by rw [mul_one]; exact hzi
    have t2 : |fc i * (A - B - (C - D))| ≤ ∑ j ∈ s, z j + (∑ j ∈ s, x j) * ∑ j ∈ s, y j := by
      rw [abs_mul, abs_of_nonneg c0]
      calc fc i * |A - B - (C - D)| ≤ 1 * |A - B - (C - D)| := mul_le_mul_of_nonneg_right c1 (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact ih'
    have t3 : |(fb i - fd i) * (A - B)| ≤ x i * ∑ j ∈ s, y j := by
      rw [abs_mul]; exact mul_le_mul hxi.1 sAB (abs_nonneg _) hx0
    have t4 : |(fc i - fd i) * (B - D)| ≤ y i * ∑ j ∈ s, x j := by
      rw [abs_mul]; exact mul_le_mul hyi.1 sBD (abs_nonneg _) hy0
    calc |(fa i - fb i - (fc i - fd i)) * A + fc i * (A - B - (C - D)) + (fb i - fd i) * (A - B) +
          (fc i - fd i) * (B - D)|
        ≤ |(fa i - fb i - (fc i - fd i)) * A| + |fc i * (A - B - (C - D))| + |(fb i - fd i) * (A - B)| +
          |(fc i - fd i) * (B - D)| := by
          have q1 := abs_add_le ((fa i - fb i - (fc i - fd i)) * A + fc i * (A - B - (C - D)) +
            (fb i - fd i) * (A - B)) ((fc i - fd i) * (B - D))
          have q2 := abs_add_le ((fa i - fb i - (fc i - fd i)) * A + fc i * (A - B - (C - D)))
            ((fb i - fd i) * (A - B))
          have q3 := abs_add_le ((fa i - fb i - (fc i - fd i)) * A) (fc i * (A - B - (C - D)))
          linarith
      _ ≤ z i + (∑ j ∈ s, z j + (∑ j ∈ s, x j) * ∑ j ∈ s, y j) + x i * ∑ j ∈ s, y j + y i * ∑ j ∈ s, x j := by
          linarith [t1, t2, t3, t4]
      _ ≤ z i + ∑ j ∈ s, z j + (x i + ∑ j ∈ s, x j) * (y i + ∑ j ∈ s, y j) := by
          nlinarith [mul_nonneg hx0 hy0]

end StepCubes
end CoreLean

end
