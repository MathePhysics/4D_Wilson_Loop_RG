module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.LinearCombination.Lemmas
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring.Compare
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

/-! # The constants of `lem:near-function`: the polynomial bounds of the kernel

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`: "`‖K_𝕋(x)‖ ⩽ CM^{10}K₀²E₀e^{−δ|n(x)|₁}`" and
"all of them are at most `η_m ≔ CM^{17}K₀²E₀e^{−δℓ_ρ/4}`".

* `CK_H_le`: with `C₉ ⩽ c₉K²M⁴E₀`, `|β| ⩽ C₉M⁶D_β`, `4/ρ ⩽ 16bM`, `2/δ_K ⩽ 2AM`: the number
  `C_K = N(C₉ + |β|C_a)` is at most `K²E₀M^{10}D_C`, and the number `H` of `eta3_le` at most `K²E₀M^{17}D_H`. -/

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- **`C_K ⩽ K²E₀M^{10}D_C` and `H ⩽ K²E₀M^{17}D_H`.** -/
lemma CK_H_le {N β C9 Cac Cs M ρ δK K c9 E₀ Dβ b A : ℝ} (hN : 0 ≤ N) (hC90 : 0 ≤ C9) (hCac : 0 ≤ Cac)
    (hCs : 0 ≤ Cs) (hM1 : 1 ≤ M) (hρ : 0 < ρ) (hδK : 0 < δK) (hδK1 : δK ≤ 1 / 16) (hc9 : 0 ≤ c9) (hE₀ : 0 ≤ E₀)
    (hDβ : 0 ≤ Dβ) (hb : 0 ≤ b) (hA : 0 ≤ A) (hC9 : C9 ≤ c9 * K ^ 2 * M ^ 4 * E₀) (hβ : |β| ≤ C9 * M ^ 6 * Dβ)
    (h4ρ : 4 / ρ ≤ 16 * b * M) (h2δ : 2 / δK ≤ 2 * A * M) :
    N * (C9 + |β| * Cac) ≤ K ^ 2 * E₀ * M ^ 10 * (N * (c9 + c9 * Dβ * Cac)) ∧
    4 * (N * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) + |β| * Cac + 2 * (Cs * M ^ 6 * C9))) +
      32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * (N * (C9 + |β| * Cac)) ≤
    K ^ 2 * E₀ * M ^ 17 * (4 * (N * (6 * (51 * 5040 * (16 * b) ^ 7 * Real.exp (5 / 8) * c9) + c9 * Dβ * Cac +
      2 * (Cs * c9))) + 32 * 5040 * (2 * A) ^ 7 * Real.exp 1 * (N * (c9 + c9 * Dβ * Cac))) := by
  have hM0 : 0 ≤ M := by linarith
  have hKE : 0 ≤ K ^ 2 * E₀ := by positivity
  have hM4 : M ^ 4 ≤ M ^ 10 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM10 : M ^ 10 ≤ M ^ 17 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM11 : M ^ 11 ≤ M ^ 17 := pow_le_pow_right₀ hM1 (by norm_num)
  have hC9' : C9 ≤ c9 * (K ^ 2 * E₀) * M ^ 10 := by
    calc C9 ≤ c9 * K ^ 2 * M ^ 4 * E₀ := hC9
      _ = c9 * (K ^ 2 * E₀) * M ^ 4 := by ring
      _ ≤ c9 * (K ^ 2 * E₀) * M ^ 10 := by gcongr
  have hβ' : |β| ≤ c9 * Dβ * (K ^ 2 * E₀) * M ^ 10 := by
    calc |β| ≤ C9 * M ^ 6 * Dβ := hβ
      _ ≤ (c9 * K ^ 2 * M ^ 4 * E₀) * M ^ 6 * Dβ := by gcongr
      _ = c9 * Dβ * (K ^ 2 * E₀) * M ^ 10 := by ring
  have hCK : N * (C9 + |β| * Cac) ≤ K ^ 2 * E₀ * M ^ 10 * (N * (c9 + c9 * Dβ * Cac)) := by
    calc N * (C9 + |β| * Cac) ≤ N * (c9 * (K ^ 2 * E₀) * M ^ 10 + c9 * Dβ * (K ^ 2 * E₀) * M ^ 10 * Cac) := by
          gcongr
      _ = K ^ 2 * E₀ * M ^ 10 * (N * (c9 + c9 * Dβ * Cac)) := by ring
  refine ⟨hCK, ?_⟩
  have hDC : 0 ≤ N * (c9 + c9 * Dβ * Cac) := by positivity
  have h1 : (4 / ρ) ^ 7 * C9 ≤ (16 * b) ^ 7 * c9 * (K ^ 2 * E₀) * M ^ 17 := by
    calc (4 / ρ) ^ 7 * C9 ≤ (16 * b * M) ^ 7 * (c9 * K ^ 2 * M ^ 4 * E₀) := by gcongr
      _ = (16 * b) ^ 7 * c9 * (K ^ 2 * E₀) * M ^ 11 := by ring
      _ ≤ (16 * b) ^ 7 * c9 * (K ^ 2 * E₀) * M ^ 17 := by gcongr
  have h2 : |β| * Cac ≤ c9 * Dβ * Cac * (K ^ 2 * E₀) * M ^ 17 := by
    calc |β| * Cac ≤ (c9 * Dβ * (K ^ 2 * E₀) * M ^ 10) * Cac := by gcongr
      _ = c9 * Dβ * Cac * (K ^ 2 * E₀) * M ^ 10 := by ring
      _ ≤ c9 * Dβ * Cac * (K ^ 2 * E₀) * M ^ 17 := by gcongr
  have h3 : Cs * M ^ 6 * C9 ≤ Cs * c9 * (K ^ 2 * E₀) * M ^ 17 := by
    calc Cs * M ^ 6 * C9 ≤ Cs * M ^ 6 * (c9 * K ^ 2 * M ^ 4 * E₀) := by gcongr
      _ = Cs * c9 * (K ^ 2 * E₀) * M ^ 10 := by ring
      _ ≤ Cs * c9 * (K ^ 2 * E₀) * M ^ 17 := by gcongr
  have hee : Real.exp δK * Real.exp (δK / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h4 : (2 / δK) ^ 7 * (Real.exp δK * Real.exp (δK / 2)) * (N * (C9 + |β| * Cac)) ≤
      (2 * A) ^ 7 * Real.exp 1 * (N * (c9 + c9 * Dβ * Cac)) * (K ^ 2 * E₀) * M ^ 17 := by
    calc (2 / δK) ^ 7 * (Real.exp δK * Real.exp (δK / 2)) * (N * (C9 + |β| * Cac))
        ≤ (2 * A * M) ^ 7 * Real.exp 1 * (K ^ 2 * E₀ * M ^ 10 * (N * (c9 + c9 * Dβ * Cac))) := by gcongr
      _ = (2 * A) ^ 7 * Real.exp 1 * (N * (c9 + c9 * Dβ * Cac)) * (K ^ 2 * E₀) * M ^ 17 := by ring
  have e : 4 * (N * (6 * (51 * 5040 * (4 / ρ) ^ 7 * Real.exp (5 / 8) * C9) + |β| * Cac + 2 * (Cs * M ^ 6 * C9))) +
      32 * 5040 * (2 / δK) ^ 7 * Real.exp δK * Real.exp (δK / 2) * (N * (C9 + |β| * Cac)) =
      (4 * N * 6 * 51 * 5040 * Real.exp (5 / 8)) * ((4 / ρ) ^ 7 * C9) + (4 * N) * (|β| * Cac) +
        (8 * N) * (Cs * M ^ 6 * C9) +
        (32 * 5040) * ((2 / δK) ^ 7 * (Real.exp δK * Real.exp (δK / 2)) * (N * (C9 + |β| * Cac))) := by ring
  rw [e]
  have c1 : 0 ≤ 4 * N * 6 * 51 * 5040 * Real.exp (5 / 8) := by positivity
  have s1 := mul_le_mul_of_nonneg_left h1 c1
  have s2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * N)
  have s3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * N)
  have s4 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 32 * 5040)
  linear_combination s1 + s2 + s3 + s4

/-- **The two requirements of the kernel** (`nf_kernel_of`): `E₃ ⩽ K²Φ⁰` and `E₁e^{20δR} + E₂ ⩽ ϑK²Φ⁰`. -/
lemma arith_kernel {E1 η₃ H CK X K E₀ M Cnf T1 T2 T3 e12 DH DC R : ℝ} {k p : ℕ} (hM2 : 2 ≤ M) (hE₀ : 0 ≤ E₀)
    (hCnf : 1 ≤ Cnf) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (hT3 : 0 ≤ T3) (hDH : 0 ≤ DH)
    (hDC : 0 ≤ DC) (hH0 : 0 ≤ H)
    (hE1 : E1 ≤ Real.exp (-(R / (16 * M))) * K ^ 2 *
      (T1 * (Cnf * M ^ p * E₀) + T2 * (M ^ 4 * E₀) + T3 * (Cnf * M ^ 10 * E₀)))
    (hη : η₃ ≤ X * H) (hH : H ≤ K ^ 2 * E₀ * M ^ 17 * DH) (hCK : CK ≤ K ^ 2 * E₀ * M ^ 10 * DC)
    (he12 : e12 ≤ Real.exp 1) (he120 : 0 ≤ e12)
    (hk : DC + 2 ^ 16 * 81 * Real.exp 1 * DH + T1 + T2 + T3 ≤ 2 ^ k) (hp : 20 + k ≤ p) :
    CK + 2 ^ 16 * 81 * η₃ * e12 ≤ K ^ 2 * (Cnf * M ^ p * E₀) ∧
    E1 + 2 ^ 16 * 81 * η₃ * e12 ≤ Cnf * M ^ p * (Real.exp (-(R / (16 * M))) + X) * K ^ 2 * (Cnf * M ^ p * E₀) := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hKE : 0 ≤ K ^ 2 * E₀ := by positivity
  have hk' : (2 : ℝ) ^ k ≤ M ^ k := pow_le_pow_left₀ (by norm_num) hM2 k
  have hM17 : M ^ 17 * M ^ k ≤ M ^ p := by rw [← pow_add]; exact pow_le_pow_right₀ hM1 (by omega)
  have hM10 : M ^ 10 ≤ M ^ 17 := pow_le_pow_right₀ hM1 (by norm_num)
  have hMp1 : 1 ≤ M ^ p := one_le_pow₀ hM1
  have hMk : M ^ k ≤ M ^ p := pow_le_pow_right₀ hM1 (by omega)
  have hM4p : M ^ 4 ≤ M ^ p := pow_le_pow_right₀ hM1 (by omega)
  have hM10p : M ^ 10 ≤ M ^ p := pow_le_pow_right₀ hM1 (by omega)
  have hDH' : 0 ≤ 2 ^ 16 * 81 * Real.exp 1 * DH := by positivity
  have hXH : 0 ≤ X * H := mul_nonneg hX0 hH0
  have hD1 : DC + 2 ^ 16 * 81 * Real.exp 1 * DH ≤ M ^ k := by linarith only [hk, hk', hT1, hT2, hT3]
  have hD2 : 2 ^ 16 * 81 * Real.exp 1 * DH ≤ M ^ k := by linarith only [hD1, hDC]
  have hD3 : T1 + T2 + T3 ≤ M ^ p := by linarith only [hk, hk', hMk, hDC, hDH']
  -- `η₃e₁₂ ⩽ X·K²E₀M^{17}·2^{16}81eD_H`
  have hηe : 2 ^ 16 * 81 * η₃ * e12 ≤ X * (K ^ 2 * E₀ * M ^ 17 * (2 ^ 16 * 81 * Real.exp 1 * DH)) := by
    have h1 : η₃ * e12 ≤ X * H * Real.exp 1 :=
      (mul_le_mul_of_nonneg_right hη he120).trans (mul_le_mul_of_nonneg_left he12 hXH)
    have h2 : X * H * Real.exp 1 ≤ X * (K ^ 2 * E₀ * M ^ 17 * DH) * Real.exp 1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hX0) (Real.exp_pos _).le
    calc 2 ^ 16 * 81 * η₃ * e12 = 2 ^ 16 * 81 * (η₃ * e12) := by ring
      _ ≤ 2 ^ 16 * 81 * (X * (K ^ 2 * E₀ * M ^ 17 * DH) * Real.exp 1) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
      _ = X * (K ^ 2 * E₀ * M ^ 17 * (2 ^ 16 * 81 * Real.exp 1 * DH)) := by ring
  have hpow : K ^ 2 * E₀ * M ^ 17 * (2 ^ 16 * 81 * Real.exp 1 * DH) ≤ K ^ 2 * E₀ * M ^ p := by
    rw [mul_assoc (K ^ 2 * E₀)]
    refine mul_le_mul_of_nonneg_left ?_ hKE
    calc M ^ 17 * (2 ^ 16 * 81 * Real.exp 1 * DH) ≤ M ^ 17 * M ^ k :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ ≤ M ^ p := hM17
  have hKEp : K ^ 2 * E₀ * M ^ p ≤ K ^ 2 * (Cnf * M ^ p * E₀) := by
    calc K ^ 2 * E₀ * M ^ p = K ^ 2 * E₀ * M ^ p * 1 := by ring
      _ ≤ K ^ 2 * E₀ * M ^ p * Cnf := mul_le_mul_of_nonneg_left hCnf (by positivity)
      _ = K ^ 2 * (Cnf * M ^ p * E₀) := by ring
  constructor
  · calc CK + 2 ^ 16 * 81 * η₃ * e12
        ≤ K ^ 2 * E₀ * M ^ 10 * DC + X * (K ^ 2 * E₀ * M ^ 17 * (2 ^ 16 * 81 * Real.exp 1 * DH)) :=
          add_le_add hCK hηe
      _ ≤ K ^ 2 * E₀ * M ^ 17 * DC + 1 * (K ^ 2 * E₀ * M ^ 17 * (2 ^ 16 * 81 * Real.exp 1 * DH)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM10 hKE) hDC) ?_
          exact mul_le_mul_of_nonneg_right hX1 (by positivity)
      _ = K ^ 2 * E₀ * (M ^ 17 * (DC + 2 ^ 16 * 81 * Real.exp 1 * DH)) := by ring
      _ ≤ K ^ 2 * E₀ * (M ^ 17 * M ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1 (by positivity)) hKE
      _ ≤ K ^ 2 * E₀ * M ^ p := mul_le_mul_of_nonneg_left hM17 hKE
      _ ≤ K ^ 2 * (Cnf * M ^ p * E₀) := hKEp
  · have hER : 0 ≤ Real.exp (-(R / (16 * M))) := (Real.exp_pos _).le
    have hCE : 0 ≤ Cnf * M ^ p * E₀ := by positivity
    have hsum : T1 * (Cnf * M ^ p * E₀) + T2 * (M ^ 4 * E₀) + T3 * (Cnf * M ^ 10 * E₀) ≤
        Cnf * M ^ p * E₀ * M ^ p := by
      have h2 : M ^ 4 * E₀ ≤ Cnf * M ^ p * E₀ :=
        mul_le_mul_of_nonneg_right (hM4p.trans (le_mul_of_one_le_left (by positivity) hCnf)) hE₀
      have h3 : Cnf * M ^ 10 * E₀ ≤ Cnf * M ^ p * E₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM10p (by positivity)) hE₀
      calc T1 * (Cnf * M ^ p * E₀) + T2 * (M ^ 4 * E₀) + T3 * (Cnf * M ^ 10 * E₀)
          ≤ T1 * (Cnf * M ^ p * E₀) + T2 * (Cnf * M ^ p * E₀) + T3 * (Cnf * M ^ p * E₀) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hT2)) (mul_le_mul_of_nonneg_left h3 hT3)
        _ = (T1 + T2 + T3) * (Cnf * M ^ p * E₀) := by ring
        _ ≤ M ^ p * (Cnf * M ^ p * E₀) := mul_le_mul_of_nonneg_right hD3 hCE
        _ = Cnf * M ^ p * E₀ * M ^ p := by ring
    have hA : E1 ≤ Real.exp (-(R / (16 * M))) * K ^ 2 * (Cnf * M ^ p * E₀ * M ^ p) :=
      hE1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have hc : 1 ≤ Cnf * (Cnf * M ^ p) :=
      one_le_mul_of_one_le_of_one_le hCnf (one_le_mul_of_one_le_of_one_le hCnf hMp1)
    have hXE : X * (K ^ 2 * E₀ * M ^ p) ≤ X * K ^ 2 * (Cnf * M ^ p * E₀) * (Cnf * M ^ p) := by
      calc X * (K ^ 2 * E₀ * M ^ p) = X * (K ^ 2 * E₀ * M ^ p) * 1 := by ring
        _ ≤ X * (K ^ 2 * E₀ * M ^ p) * (Cnf * (Cnf * M ^ p)) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = X * K ^ 2 * (Cnf * M ^ p * E₀) * (Cnf * M ^ p) := by ring
    have hEE : Real.exp (-(R / (16 * M))) * K ^ 2 * (Cnf * M ^ p * E₀ * M ^ p) ≤
        Real.exp (-(R / (16 * M))) * K ^ 2 * (Cnf * M ^ p * E₀) * (Cnf * M ^ p) := by
      have h1 : M ^ p ≤ Cnf * M ^ p := le_mul_of_one_le_left (by positivity) hCnf
      calc Real.exp (-(R / (16 * M))) * K ^ 2 * (Cnf * M ^ p * E₀ * M ^ p)
          = Real.exp (-(R / (16 * M))) * K ^ 2 * (Cnf * M ^ p * E₀) * M ^ p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc E1 + 2 ^ 16 * 81 * η₃ * e12
        ≤ Real.exp (-(R / (16 * M))) * K ^ 2 * (Cnf * M ^ p * E₀ * M ^ p) + X * (K ^ 2 * E₀ * M ^ p) :=
          add_le_add hA (hηe.trans (mul_le_mul_of_nonneg_left hpow hX0))
      _ ≤ Real.exp (-(R / (16 * M))) * K ^ 2 * (Cnf * M ^ p * E₀) * (Cnf * M ^ p) +
            X * K ^ 2 * (Cnf * M ^ p * E₀) * (Cnf * M ^ p) := add_le_add hEE hXE
      _ = Cnf * M ^ p * (Real.exp (-(R / (16 * M))) + X) * K ^ 2 * (Cnf * M ^ p * E₀) := by ring

end RetainedSmallField
end CoreLean

end
