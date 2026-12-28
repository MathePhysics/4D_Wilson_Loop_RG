module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.Exponential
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
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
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

/-! # The constants of `lem:near-function`: the numbers of the action terms and the sums (b)

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(b)": "`Φ^0_z ≔ C_{nf}M^{10}E₀`, which is at least the
bound `C|β_j|α₂² ⩽ CM^{10}E₀` of the action term"; "this sum is at most a number. The action terms contribute at most
`CM^{10}E₀Σ_ze^{−δ|z − x|_∞/64} ⩽ CM^{14}E₀`"; "the second sum with the factor `e^{2 − 1/(2h)}`".

Pure inequalities between real numbers, with `M ⩾ 2`, a number `C ⩽ 2^k ⩽ M^k` absorbed into a power of `M`:
* `arith_phiz`: `|Nβ|·1600(c₁₅min α)² ⩽ C_{nf}M^{10}E₀` from `|β| ⩽ C₉M⁶D_β` and `C₉ ⩽ C_tK_p²e^{3/2}B_d(c_pM)⁴E₀`;
* `arith_sum1`: the bound of `nf_sum1_of` is at most `C_{nf}M^pE₀`;
* `arith_sum2`: the bound of `nf_sum2_of` is at most `ϑΦ⁰`. -/

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- **The numbers of the action terms.** -/
lemma arith_phiz {N β C9 M Dβ c₁₅ mn Ct C₂₀p Bd cp E₀ Cnf : ℝ} (hN : 0 ≤ N) (hmn : 0 < mn)
    (hDβ : 0 ≤ Dβ) (hE₀ : 0 ≤ E₀) (hβ : |β| ≤ C9 * M ^ 6 * Dβ)
    (hC9 : C9 ≤ Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd * (cp * M) ^ 4 * E₀))
    (hCnf : N * Ct * C₂₀p ^ 2 * Real.exp (3 / 2) * Bd * cp ^ 4 * Dβ * 1600 * c₁₅ ^ 2 ≤ Cnf) :
    |N * β| * (1600 * (c₁₅ * mn) ^ 2) ≤ Cnf * M ^ 10 * E₀ := by
  have hX : 0 ≤ 1600 * (c₁₅ * mn) ^ 2 := by positivity
  have h1 : |N * β| ≤ N * (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd * (cp * M) ^ 4 * E₀) * M ^ 6 * Dβ) := by
    rw [abs_mul, abs_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left (hβ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC9 (by positivity)) hDβ)) hN
  have e : N * (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd * (cp * M) ^ 4 * E₀) * M ^ 6 * Dβ) *
      (1600 * (c₁₅ * mn) ^ 2) =
      (N * Ct * C₂₀p ^ 2 * Real.exp (3 / 2) * Bd * cp ^ 4 * Dβ * 1600 * c₁₅ ^ 2) * (M ^ 10 * E₀) := by
    field_simp
  calc |N * β| * (1600 * (c₁₅ * mn) ^ 2)
      ≤ N * (Ct * ((C₂₀p / mn) ^ 2 * Real.exp (3 / 2) * Bd * (cp * M) ^ 4 * E₀) * M ^ 6 * Dβ) *
          (1600 * (c₁₅ * mn) ^ 2) := mul_le_mul_of_nonneg_right h1 hX
    _ = (N * Ct * C₂₀p ^ 2 * Real.exp (3 / 2) * Bd * cp ^ 4 * Dβ * 1600 * c₁₅ ^ 2) * (M ^ 10 * E₀) := e
    _ ≤ Cnf * (M ^ 10 * E₀) := mul_le_mul_of_nonneg_right hCnf (by positivity)
    _ = Cnf * M ^ 10 * E₀ := by ring

/-- **The first sum.** -/
lemma arith_sum1 {E₀ M Λ F e5 Bd Cnf Φz cA : ℝ} {k p : ℕ} (hM2 : 2 ≤ M) (hE₀ : 0 ≤ E₀) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ cA * M) (hF : 0 ≤ F) (he5 : 0 ≤ e5) (hBd : 0 ≤ Bd)
    (hΦz : Φz ≤ Cnf * M ^ 10 * E₀) (hCnf : 1 ≤ Cnf)
    (hk : 9 ^ 16 * F * e5 * Bd * cA ^ 4 + 44 ^ 16 * Real.exp 1 * cA ^ 4 ≤ 2 ^ k) (hp : 20 + k ≤ p) :
    E₀ * (9 * M) ^ 16 * F * e5 * Bd * Λ ^ 4 + Φz * 44 ^ 16 * Real.exp 1 * Λ ^ 4 ≤ Cnf * M ^ p * E₀ := by
  have hM0 : 0 ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hΛ4 : Λ ^ 4 ≤ cA ^ 4 * M ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΛ0 hΛ 4
  have h1 : E₀ * (9 * M) ^ 16 * F * e5 * Bd * Λ ^ 4 ≤ Cnf * E₀ * M ^ 20 * (9 ^ 16 * F * e5 * Bd * cA ^ 4) := by
    calc E₀ * (9 * M) ^ 16 * F * e5 * Bd * Λ ^ 4 ≤ E₀ * (9 * M) ^ 16 * F * e5 * Bd * (cA ^ 4 * M ^ 4) :=
          mul_le_mul_of_nonneg_left hΛ4 (by positivity)
      _ = 1 * E₀ * M ^ 20 * (9 ^ 16 * F * e5 * Bd * cA ^ 4) := by ring
      _ ≤ Cnf * E₀ * M ^ 20 * (9 ^ 16 * F * e5 * Bd * cA ^ 4) := by gcongr
  have h2 : Φz * 44 ^ 16 * Real.exp 1 * Λ ^ 4 ≤ Cnf * E₀ * M ^ 20 * (44 ^ 16 * Real.exp 1 * cA ^ 4) := by
    have hM14 : M ^ 14 ≤ M ^ 20 := pow_le_pow_right₀ hM1 (by norm_num)
    calc Φz * 44 ^ 16 * Real.exp 1 * Λ ^ 4 ≤ (Cnf * M ^ 10 * E₀) * 44 ^ 16 * Real.exp 1 * (cA ^ 4 * M ^ 4) := by
          gcongr
      _ = Cnf * E₀ * M ^ 14 * (44 ^ 16 * Real.exp 1 * cA ^ 4) := by ring
      _ ≤ Cnf * E₀ * M ^ 20 * (44 ^ 16 * Real.exp 1 * cA ^ 4) := by
          have : 0 ≤ Cnf * E₀ := by positivity
          gcongr
  have hk' : (2 : ℝ) ^ k ≤ M ^ k := pow_le_pow_left₀ (by norm_num) hM2 k
  have hMp : M ^ 20 * M ^ k ≤ M ^ p := by rw [← pow_add]; exact pow_le_pow_right₀ hM1 hp
  calc E₀ * (9 * M) ^ 16 * F * e5 * Bd * Λ ^ 4 + Φz * 44 ^ 16 * Real.exp 1 * Λ ^ 4
      ≤ Cnf * E₀ * M ^ 20 * (9 ^ 16 * F * e5 * Bd * cA ^ 4 + 44 ^ 16 * Real.exp 1 * cA ^ 4) := by
        linarith only [h1, h2]
    _ ≤ Cnf * E₀ * M ^ 20 * M ^ k := by
        have : 0 ≤ Cnf * E₀ * M ^ 20 := by positivity
        exact mul_le_mul_of_nonneg_left (hk.trans hk') this
    _ ≤ Cnf * E₀ * M ^ p := by
        have : 0 ≤ Cnf * E₀ := by positivity
        rw [mul_assoc (Cnf * E₀)]; exact mul_le_mul_of_nonneg_left hMp this
    _ = Cnf * M ^ p * E₀ := by ring

/-- **The second sum.** -/
lemma arith_sum2 {E₀ M Λ F e5 Bd Cnf cA R e₂ : ℝ} {k p : ℕ} (hM2 : 2 ≤ M) (hE₀ : 0 ≤ E₀) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ cA * M) (hF : 0 ≤ F) (he5 : 0 ≤ e5) (hBd : 0 ≤ Bd) (hR : 0 ≤ R) (he₂ : 0 ≤ e₂) (hCnf : 1 ≤ Cnf)
    (hk : Real.exp 2 * (9 ^ 16 * F * e5 * Bd * cA ^ 4) ≤ 2 ^ k) (hp : 20 + k ≤ p) :
    Real.exp (2 - R / (7 * M)) * (E₀ * (9 * M) ^ 16 * F * e5 * Bd * Λ ^ 4) ≤
      Cnf * M ^ p * (Real.exp (-(R / (16 * M))) + e₂) * (Cnf * M ^ p * E₀) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hΛ4 : Λ ^ 4 ≤ cA ^ 4 * M ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΛ0 hΛ 4
  have hexp : Real.exp (2 - R / (7 * M)) ≤ Real.exp 2 * Real.exp (-(R / (16 * M))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : R / (16 * M) ≤ R / (7 * M) := div_le_div_of_nonneg_left hR (by positivity) (by linarith)
    linarith
  have hk' : (2 : ℝ) ^ k ≤ M ^ k := pow_le_pow_left₀ (by norm_num) hM2 k
  have hMp : M ^ 20 * M ^ k ≤ M ^ p := by rw [← pow_add]; exact pow_le_pow_right₀ hM1 hp
  have hMp1 : 1 ≤ M ^ p := one_le_pow₀ hM1
  have hE : 0 ≤ Real.exp (-(R / (16 * M))) := (Real.exp_pos _).le
  calc Real.exp (2 - R / (7 * M)) * (E₀ * (9 * M) ^ 16 * F * e5 * Bd * Λ ^ 4)
      ≤ (Real.exp 2 * Real.exp (-(R / (16 * M)))) * (E₀ * (9 * M) ^ 16 * F * e5 * Bd * (cA ^ 4 * M ^ 4)) := by
        gcongr
    _ = Real.exp (-(R / (16 * M))) * E₀ * M ^ 20 * (Real.exp 2 * (9 ^ 16 * F * e5 * Bd * cA ^ 4)) := by ring
    _ ≤ Real.exp (-(R / (16 * M))) * E₀ * M ^ 20 * M ^ k := by
        have : 0 ≤ Real.exp (-(R / (16 * M))) * E₀ * M ^ 20 := by positivity
        exact mul_le_mul_of_nonneg_left (hk.trans hk') this
    _ ≤ Real.exp (-(R / (16 * M))) * E₀ * M ^ p := by
        have : 0 ≤ Real.exp (-(R / (16 * M))) * E₀ := by positivity
        rw [mul_assoc (Real.exp (-(R / (16 * M))) * E₀)]; exact mul_le_mul_of_nonneg_left hMp this
    _ ≤ (1 * M ^ p * (Real.exp (-(R / (16 * M))) + e₂)) * (1 * 1 * E₀) := by
        nlinarith [mul_nonneg hE hE₀, mul_nonneg (mul_nonneg he₂ hE₀) (by linarith : (0 : ℝ) ≤ M ^ p)]
    _ ≤ Cnf * M ^ p * (Real.exp (-(R / (16 * M))) + e₂) * (Cnf * M ^ p * E₀) := by
        gcongr

end RetainedSmallField
end CoreLean

end
