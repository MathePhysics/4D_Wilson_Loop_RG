module

public import CoreLean.PolTorusMoments
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.PotentialOrders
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
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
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

/-! # The constants of `lem:near-function`: the moments of the torus kernel

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the torus kernel": "the moments of the orders
`0`, `1`, `2` of `K_𝕋` … are … at most `η_m ≔ CM^{17}K₀²E₀e^{−δℓ_ρ/4}` … plus a term of at most
`Cℓ⁷M^{10}K₀²E₀e^{−δ(ℓ/2 − 2)} ⩽ η_m`, since `ℓ⁷e^{−δℓ/4} ⩽ (28/δ)⁷ ⩽ CM⁷`".

* `last_term_le`: `n⁴·2(n/2 + 1)³e^{−δ_K(n/2 − 1)} ⩽ 32·5040(2/δ_K)⁷e^{δ_K}e^{δ_K/2}e^{−δ_Kn/4}` (`poly_exp_le`).
* `eta3_le`: the number `η₃` of `torus_kernel_Z4` is at most `X·H`, `X` an upper bound of the four exponentials
  `e^{−ρn/4}`, `e^{−δ_aq}`, `e^{−ρq'}`, `e^{−δ_Kn/4}`. -/

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- **The last term of `η₃`.** -/
lemma last_term_le {nn δK : ℝ} (hnn : 2 ≤ nn) (hδK : 0 < δK) :
    nn ^ 4 * (2 * (nn / 2 + 1) ^ 3 * Real.exp (-δK * (nn / 2 - 1))) ≤
      32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * Real.exp (-(δK * nn / 4)) := by
  set t := nn / 2 - 1 with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have hnn' : nn = 2 * t + 2 := by rw [ht]; ring
  have hpe := Polarisation.poly_exp_le (δ := 2 * δK) (by positivity) ht0
  have e1 : 4 / (2 * δK) = 2 / δK := by field_simp; norm_num
  have e2 : 2 * δK / 2 = δK := by ring
  rw [e1, e2] at hpe
  have hsplit : Real.exp (-δK * t) = Real.exp (-(2 * δK * t / 4)) * (Real.exp (δK / 2) * Real.exp (-(δK * nn / 4))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hnn']; ring
  have hpoly : nn ^ 4 * (2 * (nn / 2 + 1) ^ 3) ≤ 32 * (t + 2) ^ 7 := by
    have h1 : nn ≤ 2 * (t + 2) := by rw [hnn']; linarith
    have h2 : nn / 2 + 1 = t + 2 := by rw [hnn']; ring
    rw [h2]
    have h3 : nn ^ 4 ≤ (2 * (t + 2)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t + 2) 3, pow_nonneg (by linarith : (0 : ℝ) ≤ t + 2) 7]
  calc nn ^ 4 * (2 * (nn / 2 + 1) ^ 3 * Real.exp (-δK * (nn / 2 - 1)))
      = nn ^ 4 * (2 * (nn / 2 + 1) ^ 3) * Real.exp (-δK * t) := by rw [ht]; ring
    _ ≤ 32 * (t + 2) ^ 7 * Real.exp (-δK * t) := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = 32 * ((t + 2) ^ 7 * Real.exp (-(2 * δK * t / 4))) * (Real.exp (δK / 2) * Real.exp (-(δK * nn / 4))) := by
        rw [hsplit]; ring
    _ ≤ 32 * (5040 * (2 / δK) ^ 7 * Real.exp δK) * (Real.exp (δK / 2) * Real.exp (-(δK * nn / 4))) := by
        gcongr
    _ = 32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * Real.exp (-(δK * nn / 4)) := by ring

/-- **`η₃ ⩽ X·H`.** -/
lemma eta3_le {N β C9 Cac Cs M ρ δK nn X q q' δac : ℝ} (hN : 0 ≤ N) (hC9 : 0 ≤ C9) (hCac : 0 ≤ Cac)
    (hCs : 0 ≤ Cs) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hδK : 0 < δK) (hnn : 2 ≤ nn)
    (hX1 : Real.exp (-(ρ * nn / 4)) ≤ X) (hX2 : Real.exp (-(δac * q)) ≤ X) (hX3 : Real.exp (-ρ * q') ≤ X)
    (hX4 : Real.exp (-(δK * nn / 4)) ≤ X) :
    4 * (N * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 * ρ / 2) * C9 * Real.exp (-(ρ * nn / 4))) +
        |β| * (Cac * Real.exp (-(δac * q))) + 2 * (Cs * M ^ 6 * C9 * Real.exp (-ρ * q')))) +
      nn ^ 4 * (2 * (nn / 2 + 1) ^ 3 * (N * (C9 + |β| * Cac) * Real.exp (-δK * (nn / 2 - 1)))) ≤
    X * (4 * (N * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) + |β| * Cac + 2 * (Cs * M ^ 6 * C9))) +
      32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * (N * (C9 + |β| * Cac))) := by
  have hX0 : 0 ≤ X := le_trans (Real.exp_pos _).le hX1
  have h5 : Real.exp (5 * ρ / 2) ≤ Real.exp (5 / 8) := Real.exp_le_exp.2 (by linarith)
  have hA : 0 ≤ 51 * 5040 * (4 / ρ) ^ 7 * C9 := by positivity
  have hM6 : 0 ≤ M ^ 6 := by positivity
  have t1 : 51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 * ρ / 2) * C9 * Real.exp (-(ρ * nn / 4)) ≤
      X * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) := by
    calc 51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 * ρ / 2) * C9 * Real.exp (-(ρ * nn / 4))
        = (51 * 5040 * (4 / ρ) ^ 7 * C9) * Real.exp (5 * ρ / 2) * Real.exp (-(ρ * nn / 4)) := by ring
      _ ≤ (51 * 5040 * (4 / ρ) ^ 7 * C9) * Real.exp (5 / 8) * X := by gcongr
      _ = X * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) := by ring
  have t2 : |β| * (Cac * Real.exp (-(δac * q))) ≤ X * (|β| * Cac) := by
    calc |β| * (Cac * Real.exp (-(δac * q))) ≤ |β| * (Cac * X) := by gcongr
      _ = X * (|β| * Cac) := by ring
  have t3 : Cs * M ^ 6 * C9 * Real.exp (-ρ * q') ≤ X * (Cs * M ^ 6 * C9) := by
    calc Cs * M ^ 6 * C9 * Real.exp (-ρ * q') ≤ Cs * M ^ 6 * C9 * X := by gcongr
      _ = X * (Cs * M ^ 6 * C9) := by ring
  have t4 : nn ^ 4 * (2 * (nn / 2 + 1) ^ 3 * (N * (C9 + |β| * Cac) * Real.exp (-δK * (nn / 2 - 1)))) ≤
      X * (32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * (N * (C9 + |β| * Cac))) := by
    have hl := last_term_le hnn hδK
    have hNC : 0 ≤ N * (C9 + |β| * Cac) := by positivity
    calc nn ^ 4 * (2 * (nn / 2 + 1) ^ 3 * (N * (C9 + |β| * Cac) * Real.exp (-δK * (nn / 2 - 1))))
        = (nn ^ 4 * (2 * (nn / 2 + 1) ^ 3 * Real.exp (-δK * (nn / 2 - 1)))) * (N * (C9 + |β| * Cac)) := by ring
      _ ≤ (32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * Real.exp (-(δK * nn / 4))) *
          (N * (C9 + |β| * Cac)) := mul_le_mul_of_nonneg_right hl hNC
      _ ≤ (32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * X) * (N * (C9 + |β| * Cac)) := by gcongr
      _ = X * (32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * (N * (C9 + |β| * Cac))) := by ring
  have hsum : N * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 * ρ / 2) * C9 * Real.exp (-(ρ * nn / 4))) +
        |β| * (Cac * Real.exp (-(δac * q))) + 2 * (Cs * M ^ 6 * C9 * Real.exp (-ρ * q'))) ≤
      X * (N * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) + |β| * Cac + 2 * (Cs * M ^ 6 * C9))) := by
    have : 6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 * ρ / 2) * C9 * Real.exp (-(ρ * nn / 4))) +
        |β| * (Cac * Real.exp (-(δac * q))) + 2 * (Cs * M ^ 6 * C9 * Real.exp (-ρ * q')) ≤
        X * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) + |β| * Cac + 2 * (Cs * M ^ 6 * C9)) := by
      nlinarith [t1, t2, t3]
    calc _ ≤ N * (X * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) + |β| * Cac +
          2 * (Cs * M ^ 6 * C9))) := mul_le_mul_of_nonneg_left this hN
      _ = _ := by ring
  nlinarith [hsum, t4]

/-- `e^{20δR}e^{δR/4}e^{−δ₆R} ⩽ e^{−R/(16M)}` for `δ ⩽ 1/(512M)`, `δ₆M ⩾ 1`. -/
lemma exp_far_le {δ δ₆ M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hδ : δ ≤ 1 / (512 * M)) (h₆ : 1 ≤ δ₆ * M) :
    Real.exp (δ * (20 * R)) * Real.exp (δ * R / 4) * Real.exp (-(δ₆ * R)) ≤ Real.exp (-(R / (16 * M))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : δ * R ≤ R / (512 * M) := by
    rw [le_div_iff₀ (by positivity)]; have := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 hδ) hR; nlinarith
  have h2 : R / M ≤ δ₆ * R := by
    rw [div_le_iff₀ hM]; nlinarith
  have e1 : R / (512 * M) = R / M / 512 := by field_simp
  have e2 : R / (16 * M) = R / M / 16 := by field_simp
  rw [e1] at h1; rw [e2]
  nlinarith

/-- **The comparison errors with the factor `e^{20δR}`.** -/
lemma E1_le {τ K₁ K Sφ Φ0 δ δ₆ M R CS Bd ΛF E₀ Bβ Z Λa Cnf : ℝ} (hτ : 0 ≤ τ) (hK₁ : 0 ≤ K₁) (hKK : K₁ ≤ K)
    (hSg0 : 0 ≤ Sφ) (hSg : Sφ ≤ Real.exp (δ * R / 4) * Φ0) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hδ : δ ≤ 1 / (512 * M)) (h₆ : 1 ≤ δ₆ * M) (hCS : 0 ≤ CS) (hBd : 0 ≤ Bd) (hΛF0 : 0 ≤ ΛF)
    (hΛF : ΛF ≤ 34 * M) (hE₀ : 0 ≤ E₀) (hB0 : 0 ≤ Bβ) (hZ0 : 0 ≤ Z) (hY : Bβ * Z ≤ Cnf * M ^ 10 * E₀) :
    τ * (K₁ ^ 2 * Sφ * Real.exp (-δ₆ * R) * (2 * CS + CS ^ 2) +
        K₁ ^ 2 * Real.exp (3 / 2) * Bd * ΛF ^ 4 * E₀ *
          (Real.exp (1 / 2) * Real.exp (-(min δ₆ M⁻¹ / 2) * (R - 1))) +
        Bβ * K₁ ^ 2 * Z * Real.exp (6 * δ₆) * Real.exp (-δ₆ * (R - 1)) * Λa ^ 4) * Real.exp (δ * (20 * R)) ≤
      Real.exp (-(R / (16 * M))) * K ^ 2 * (τ * (2 * CS + CS ^ 2) * Φ0 +
        τ * (Real.exp (5 / 2) * Bd * 34 ^ 4) * (M ^ 4 * E₀) + τ * (Real.exp (7 * δ₆) * Λa ^ 4) * (Cnf * M ^ 10 * E₀)) := by
  have hM0 : 0 < M := by linarith
  have hδ₆ : 0 < δ₆ := by
    by_contra h; push Not at h; nlinarith
  have hmin : min δ₆ M⁻¹ = M⁻¹ := by
    apply min_eq_right; rw [inv_eq_one_div, div_le_iff₀ hM0]; linarith
  rw [hmin]
  have hK2 : K₁ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hK₁ hKK 2
  have hER : Real.exp (-(R / (16 * M))) ≥ 0 := (Real.exp_pos _).le
  -- the first term
  have hfar := exp_far_le (R := R) hM0 (by linarith) hδ h₆
  have hT1 : K₁ ^ 2 * Sφ * Real.exp (-δ₆ * R) * (2 * CS + CS ^ 2) * Real.exp (δ * (20 * R)) ≤
      Real.exp (-(R / (16 * M))) * K ^ 2 * ((2 * CS + CS ^ 2) * Φ0) := by
    have hΦ0 : 0 ≤ Φ0 := (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 (hSg0.trans hSg)
    calc K₁ ^ 2 * Sφ * Real.exp (-δ₆ * R) * (2 * CS + CS ^ 2) * Real.exp (δ * (20 * R))
        ≤ K ^ 2 * (Real.exp (δ * R / 4) * Φ0) * Real.exp (-δ₆ * R) * (2 * CS + CS ^ 2) * Real.exp (δ * (20 * R)) := by
          gcongr
      _ = (Real.exp (δ * (20 * R)) * Real.exp (δ * R / 4) * Real.exp (-(δ₆ * R))) * K ^ 2 * ((2 * CS + CS ^ 2) * Φ0) := by
          rw [neg_mul]; ring
      _ ≤ Real.exp (-(R / (16 * M))) * K ^ 2 * ((2 * CS + CS ^ 2) * Φ0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfar (sq_nonneg K)) (by positivity)
  -- the second term
  have hT2 : K₁ ^ 2 * Real.exp (3 / 2) * Bd * ΛF ^ 4 * E₀ * (Real.exp (1 / 2) * Real.exp (-(M⁻¹ / 2) * (R - 1))) *
      Real.exp (δ * (20 * R)) ≤ Real.exp (-(R / (16 * M))) * K ^ 2 * ((Real.exp (5 / 2) * Bd * 34 ^ 4) * (M ^ 4 * E₀)) := by
    have hexp : Real.exp (1 / 2) * Real.exp (-(M⁻¹ / 2) * (R - 1)) * Real.exp (δ * (20 * R)) ≤
        Real.exp 1 * Real.exp (-(R / (16 * M))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : δ * R ≤ R / M / 512 := by
        have := mul_le_mul_of_nonneg_right hδ (by linarith : (0 : ℝ) ≤ R)
        have e : 1 / (512 * M) * R = R / M / 512 := by field_simp
        linarith
      have e2 : R / (16 * M) = R / M / 16 := by field_simp
      have e3 : -(M⁻¹ / 2) * (R - 1) = -(R / M / 2) + M⁻¹ / 2 := by field_simp; ring
      have hMi : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
      have hRM : 0 ≤ R / M := by positivity
      rw [e2, e3]
      linarith only [h1, hMi, hRM]
    have hΛ4 : ΛF ^ 4 ≤ 34 ^ 4 * M ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΛF0 hΛF 4
    have e15 : Real.exp (3 / 2) * Real.exp 1 = Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
    calc K₁ ^ 2 * Real.exp (3 / 2) * Bd * ΛF ^ 4 * E₀ * (Real.exp (1 / 2) * Real.exp (-(M⁻¹ / 2) * (R - 1))) *
          Real.exp (δ * (20 * R))
        = K₁ ^ 2 * Real.exp (3 / 2) * Bd * ΛF ^ 4 * E₀ *
            (Real.exp (1 / 2) * Real.exp (-(M⁻¹ / 2) * (R - 1)) * Real.exp (δ * (20 * R))) := by ring
      _ ≤ K ^ 2 * Real.exp (3 / 2) * Bd * (34 ^ 4 * M ^ 4) * E₀ * (Real.exp 1 * Real.exp (-(R / (16 * M)))) := by
          gcongr
      _ = Real.exp (-(R / (16 * M))) * K ^ 2 * ((Real.exp (3 / 2) * Real.exp 1 * Bd * 34 ^ 4) * (M ^ 4 * E₀)) := by ring
      _ = Real.exp (-(R / (16 * M))) * K ^ 2 * ((Real.exp (5 / 2) * Bd * 34 ^ 4) * (M ^ 4 * E₀)) := by rw [e15]
  -- the third term
  have hT3 : Bβ * K₁ ^ 2 * Z * Real.exp (6 * δ₆) * Real.exp (-δ₆ * (R - 1)) * Λa ^ 4 * Real.exp (δ * (20 * R)) ≤
      Real.exp (-(R / (16 * M))) * K ^ 2 * ((Real.exp (7 * δ₆) * Λa ^ 4) * (Cnf * M ^ 10 * E₀)) := by
    have hexp : Real.exp (6 * δ₆) * Real.exp (-δ₆ * (R - 1)) * Real.exp (δ * (20 * R)) ≤
        Real.exp (7 * δ₆) * Real.exp (-(R / (16 * M))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : δ * R ≤ R / M / 512 := by
        have := mul_le_mul_of_nonneg_right hδ (by linarith : (0 : ℝ) ≤ R)
        have e : 1 / (512 * M) * R = R / M / 512 := by field_simp
        linarith
      have h2 : R / M ≤ δ₆ * R := by rw [div_le_iff₀ hM0]; nlinarith
      have e2 : R / (16 * M) = R / M / 16 := by field_simp
      have hRM : 0 ≤ R / M := by positivity
      rw [e2]
      linarith only [h1, h2, hRM]
    calc Bβ * K₁ ^ 2 * Z * Real.exp (6 * δ₆) * Real.exp (-δ₆ * (R - 1)) * Λa ^ 4 * Real.exp (δ * (20 * R))
        = (Bβ * Z) * K₁ ^ 2 * Λa ^ 4 * (Real.exp (6 * δ₆) * Real.exp (-δ₆ * (R - 1)) * Real.exp (δ * (20 * R))) := by
          ring
      _ ≤ (Cnf * M ^ 10 * E₀) * K ^ 2 * Λa ^ 4 * (Real.exp (7 * δ₆) * Real.exp (-(R / (16 * M)))) := by
          have hCM : 0 ≤ Cnf * M ^ 10 * E₀ := (mul_nonneg hB0 hZ0).trans hY
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hY hK2 (sq_nonneg _) hCM) (by positivity)) hexp
            (by positivity) (mul_nonneg (mul_nonneg hCM (sq_nonneg K)) (by positivity))
      _ = Real.exp (-(R / (16 * M))) * K ^ 2 * ((Real.exp (7 * δ₆) * Λa ^ 4) * (Cnf * M ^ 10 * E₀)) := by ring
  calc τ * (K₁ ^ 2 * Sφ * Real.exp (-δ₆ * R) * (2 * CS + CS ^ 2) +
        K₁ ^ 2 * Real.exp (3 / 2) * Bd * ΛF ^ 4 * E₀ * (Real.exp (1 / 2) * Real.exp (-(M⁻¹ / 2) * (R - 1))) +
        Bβ * K₁ ^ 2 * Z * Real.exp (6 * δ₆) * Real.exp (-δ₆ * (R - 1)) * Λa ^ 4) * Real.exp (δ * (20 * R))
      = τ * (K₁ ^ 2 * Sφ * Real.exp (-δ₆ * R) * (2 * CS + CS ^ 2) * Real.exp (δ * (20 * R)) +
        K₁ ^ 2 * Real.exp (3 / 2) * Bd * ΛF ^ 4 * E₀ * (Real.exp (1 / 2) * Real.exp (-(M⁻¹ / 2) * (R - 1))) *
          Real.exp (δ * (20 * R)) +
        Bβ * K₁ ^ 2 * Z * Real.exp (6 * δ₆) * Real.exp (-δ₆ * (R - 1)) * Λa ^ 4 * Real.exp (δ * (20 * R))) := by ring
    _ ≤ τ * (Real.exp (-(R / (16 * M))) * K ^ 2 * ((2 * CS + CS ^ 2) * Φ0) +
        Real.exp (-(R / (16 * M))) * K ^ 2 * ((Real.exp (5 / 2) * Bd * 34 ^ 4) * (M ^ 4 * E₀)) +
        Real.exp (-(R / (16 * M))) * K ^ 2 * ((Real.exp (7 * δ₆) * Λa ^ 4) * (Cnf * M ^ 10 * E₀))) := by
        gcongr
    _ = _ := by ring

end RetainedSmallField
end CoreLean

end
