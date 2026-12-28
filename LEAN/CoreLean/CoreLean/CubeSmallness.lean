module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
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

/-! # `prop:cube-gauge`, CG10a: the smallness conditions from `M(α'₀ + α'₁) ≤ c₁₁`

Proof of `prop:cube-gauge`, "The transformation": the constructions on the ball `𝒜` apply "for `M(α'₀ + α'₁) ≤ c₁₁`".
With `ℓ = 12Ma_n/a₀` the side of `□₀`, `r = a₀/a_{n+1}` and `ρ ≔ 2α'₁ + c₁₁/M` (so that `ρ > α'₁` and `Mρ ≤ 3c₁₁`), one has
`ℓr = 12M/L ≤ 12M` and `r ≤ 1`, and every condition of `cube_identity` is a bound `c·M(√Nα'₀ + ρ) ≤ c'`, the bound
`e^{8ℓrρ} ≤ 2` (`8ℓrρ ≤ 288c₁₁ < log 2`), or uses `(1 + t)⁴ − 1 ≤ 15t` for `t = 2rρ ≤ 1` (`one_add_pow_four_sub_le`). The
number `c₁₁` is an explicit minimum of the constants and of `L` (`cube_smallness`).
* `one_add_pow_four_sub_le`, `cube_smallness`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- `(1 + t)⁴ − 1 ≤ 15t` for `0 ≤ t ≤ 1`. -/
theorem one_add_pow_four_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ 4 - 1 ≤ 15 * t := by
  have h2 : t ^ 2 ≤ t := by nlinarith only [h0, h1]
  have h3 : t ^ 3 ≤ t := by nlinarith only [h0, h1, h2]
  have h4 : t ^ 4 ≤ t := by nlinarith only [h0, h1, h3]
  have e : (1 + t) ^ 4 - 1 = 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 := by ring
  rw [e]
  linarith only [h2, h3, h4]

/-- **The smallness conditions of `cube_identity`.** For `L ≥ 1`, positive numbers `m` (the minimum of `c_D` and `c_C`),
`r_G`, `ε` (the radius `C_dε_□`) and `K ≥ 0`, there is `c₀ > 0` such that for every `c₁₁ ∈ (0, c₀]`, `M ≥ 1`, `ℓ ∈ ℕ`, `0 < r ≤ 1` with
`ℓr = 12M/L`, and `α'₀, α'₁ ≥ 0` with `M(α'₀ + α'₁) ≤ c₁₁`, the number `ρ = 2α'₁ + c₁₁/M` satisfies the conditions. -/
theorem cube_smallness (N : ℕ) {L m rG ε K : ℝ} (hL : 1 ≤ L) (hm : 0 < m) (hrG : 0 < rG) (hε : 0 < ε)
    (hK : 0 ≤ K) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
      ∀ {M r α₀ α₁ : ℝ} {ℓ : ℕ}, 1 ≤ M → 0 < r → r ≤ 1 → (ℓ : ℝ) * r = 12 * M / L →
      0 ≤ α₀ → 0 ≤ α₁ → M * (α₀ + α₁) ≤ c₁₁ →
      α₁ < 2 * α₁ + c₁₁ / M ∧ 0 < 2 * α₁ + c₁₁ / M ∧ M * (2 * α₁ + c₁₁ / M) ≤ 3 * c₁₁ ∧ M * α₀ ≤ c₁₁ ∧
      L ^ 2 * α₀ ≤ m ∧ L * (2 * α₁ + c₁₁ / M) ≤ m ∧
      L * (48 * (ℓ : ℝ) * r * (Real.sqrt N * α₀ + 10 * (2 * α₁ + c₁₁ / M))) ≤ m ∧
      Real.sqrt N * α₀ ≤ 1 / 512 ∧ 2 * α₁ + c₁₁ / M ≤ 1 / 512 ∧
      Real.exp (r * (2 * α₁ + c₁₁ / M)) ^ (8 * ℓ) ≤ 2 ∧
      24 * (ℓ : ℝ) * ((Real.sqrt N * α₀ + 10 * (2 * α₁ + c₁₁ / M)) * r ^ 2) ≤ 1 / 2 ∧
      r * (2 * α₁ + c₁₁ / M) ≤ 1 ∧
      24 * (ℓ : ℝ) * (Real.sqrt N * (α₀ * r ^ 2) + ((1 + 2 * (r * (2 * α₁ + c₁₁ / M))) ^ 4 - 1)) ≤ rG ∧
      K * (L * (48 * (ℓ : ℝ) * r * (Real.sqrt N * α₀ + 10 * (2 * α₁ + c₁₁ / M)))) < ε := by
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sqrt N := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsd ▸ Real.sqrt_nonneg _
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = 576 * (s + 90) + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hDd]; nlinarith only [hs0]
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨c₀, hcd⟩ : ∃ c : ℝ, c = min (min (m / (3 * (L ^ 2 + L + D))) (rG / (4 * D)))
      (min (ε / (2 * (K + 1) * D)) (1 / (2048 * D))) := ⟨_, rfl⟩
  have hc00 : 0 < c₀ := by
    rw [hcd]; exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hcm₀ : c₀ ≤ m / (3 * (L ^ 2 + L + D)) := by rw [hcd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcr₀ : c₀ ≤ rG / (4 * D) := by rw [hcd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hce₀ : c₀ ≤ ε / (2 * (K + 1) * D) := by rw [hcd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc5₀ : c₀ ≤ 1 / (2048 * D) := by rw [hcd]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₀, hc00, ?_⟩
  intro c hc0 hcc₀
  have hcm : c ≤ m / (3 * (L ^ 2 + L + D)) := hcc₀.trans hcm₀
  have hcr : c ≤ rG / (4 * D) := hcc₀.trans hcr₀
  have hce : c ≤ ε / (2 * (K + 1) * D) := hcc₀.trans hce₀
  have hc5 : c ≤ 1 / (2048 * D) := hcc₀.trans hc5₀
  -- the products with `c`
  have hLDc : 3 * (L ^ 2 + L + D) * c ≤ m := by
    have h := mul_le_mul_of_nonneg_left hcm (by positivity : (0 : ℝ) ≤ 3 * (L ^ 2 + L + D))
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hrc : 4 * D * c ≤ rG := by
    have h := mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ 4 * D)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hec : 2 * (K + 1) * D * c ≤ ε := by
    have h := mul_le_mul_of_nonneg_left hce (by positivity : (0 : ℝ) ≤ 2 * (K + 1) * D)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have h5c : 2048 * D * c ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hc5 (by positivity : (0 : ℝ) ≤ 2048 * D)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hDc : D * c ≤ 1 / 2048 := by linarith only [h5c]
  have hcD : c ≤ D * c := le_mul_of_one_le_left hc0.le hD1
  intro M r α₀ α₁ ℓ hM hr0 hr1 hℓr hα₀ hα₁ hsm
  rw [← hsd]
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = 2 * α₁ + c / M := ⟨_, rfl⟩
  rw [← hρd]
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hMα₀ : M * α₀ ≤ c := by nlinarith only [hsm, hM0, hα₁]
  have hMα₁ : M * α₁ ≤ c := by nlinarith only [hsm, hM0, hα₀]
  have hcM0 : 0 < c / M := by positivity
  have hMρ : M * ρ ≤ 3 * c := by
    rw [hρd, mul_add, mul_div_cancel₀ _ hM0.ne']
    linarith only [hMα₁]
  have hρ0 : 0 < ρ := by rw [hρd]; positivity
  have hα₀c : α₀ ≤ c := by nlinarith only [hMα₀, hM, hα₀]
  have hρc : ρ ≤ 3 * c := by nlinarith only [hMρ, hM, hρ0]
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hℓr' : (ℓ : ℝ) * r ≤ 12 * M := by
    rw [hℓr, div_le_iff₀ hL0]; nlinarith only [hM0, hL]
  have hℓrρ : (ℓ : ℝ) * r * ρ ≤ 36 * c := by
    calc (ℓ : ℝ) * r * ρ ≤ 12 * M * ρ := mul_le_mul_of_nonneg_right hℓr' hρ0.le
      _ = 12 * (M * ρ) := by ring
      _ ≤ 36 * c := by linarith only [hMρ]
  have hX0 : 0 ≤ s * α₀ + 10 * ρ := by positivity
  -- `ℓr(√Nα'₀ + kρ) ≤ 12(s + 3k)c`
  have hY : ∀ k : ℝ, 0 ≤ k → (ℓ : ℝ) * r * (s * α₀ + k * ρ) ≤ 12 * ((s + 3 * k) * c) := fun k hk => by
    have hX : M * (s * α₀ + k * ρ) ≤ (s + 3 * k) * c := by
      have e : M * (s * α₀ + k * ρ) = s * (M * α₀) + k * (M * ρ) := by ring
      rw [e]; nlinarith only [hMα₀, hMρ, hs0, hk]
    calc (ℓ : ℝ) * r * (s * α₀ + k * ρ) ≤ 12 * M * (s * α₀ + k * ρ) :=
          mul_le_mul_of_nonneg_right hℓr' (by positivity)
      _ = 12 * (M * (s * α₀ + k * ρ)) := by ring
      _ ≤ 12 * ((s + 3 * k) * c) := by linarith only [hX]
  have hLY : L * (48 * (ℓ : ℝ) * r * (s * α₀ + 10 * ρ)) ≤ D * c := by
    have e : L * (48 * (ℓ : ℝ) * r * (s * α₀ + 10 * ρ)) = 48 * ((ℓ * r) * L) * (s * α₀ + 10 * ρ) := by ring
    rw [e, hℓr, show 12 * M / L * L = 12 * M by field_simp]
    have hX : M * (s * α₀ + 10 * ρ) ≤ (s + 30) * c := by
      have e2 : M * (s * α₀ + 10 * ρ) = s * (M * α₀) + 10 * (M * ρ) := by ring
      rw [e2]; nlinarith only [hMα₀, hMρ, hs0]
    rw [hDd]
    nlinarith only [hX, hc0, hs0]
  have hr2 : r ^ 2 ≤ r := by nlinarith only [hr0, hr1]
  refine ⟨?_, hρ0, hMρ, hMα₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρd]; linarith only [hcM0, hα₁]
  · nlinarith only [hα₀c, hLDc, hL, hc0, hD1, hα₀]
  · nlinarith only [hρc, hLDc, hL, hc0, hD1, hρ0]
  · nlinarith only [hLY, hLDc, hL, hc0, hD1]
  · rw [hDd] at hDc; nlinarith only [hα₀c, hDc, hs0, hc0, hα₀]
  · nlinarith only [hρc, hDc, hD1, hc0]
  · -- `e^{8ℓrρ} ≤ 2`
    rw [← Real.exp_nat_mul]
    have h8 : ((8 * ℓ : ℕ) : ℝ) * (r * ρ) ≤ 1 / 2 := by
      push_cast
      have : (8 : ℝ) * ℓ * (r * ρ) = 8 * ((ℓ : ℝ) * r * ρ) := by ring
      rw [this]
      nlinarith only [hℓrρ, hDc, hD1, hc0]
    calc Real.exp (((8 * ℓ : ℕ) : ℝ) * (r * ρ)) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (h8.trans (by linarith only [Real.log_two_gt_d9]))
      _ = 2 := Real.exp_log (by norm_num)
  · have h := hY 10 (by norm_num)
    have e : 24 * (ℓ : ℝ) * ((s * α₀ + 10 * ρ) * r ^ 2) = 24 * ((ℓ : ℝ) * r * (s * α₀ + 10 * ρ)) * r := by ring
    rw [e]
    have h1 : 24 * ((ℓ : ℝ) * r * (s * α₀ + 10 * ρ)) * r ≤ 24 * ((ℓ : ℝ) * r * (s * α₀ + 10 * ρ)) :=
      mul_le_of_le_one_right (by positivity) hr1
    rw [hDd] at hDc
    nlinarith only [h1, h, hDc, hs0, hc0]
  · nlinarith only [hρc, hr1, hr0, hDc, hD1, hc0, hρ0]
  · -- `(1 + 2rρ)⁴ − 1 ≤ 30rρ`
    have ht0 : 0 ≤ 2 * (r * ρ) := by positivity
    have ht1 : 2 * (r * ρ) ≤ 1 := by nlinarith only [hρc, hr1, hr0, hDc, hD1, hc0, hρ0]
    have h4 := one_add_pow_four_sub_le ht0 ht1
    have hsα : s * (α₀ * r ^ 2) ≤ s * (α₀ * r) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr2 hα₀) hs0
    have h := hY 30 (by norm_num)
    calc 24 * (ℓ : ℝ) * (s * (α₀ * r ^ 2) + ((1 + 2 * (r * ρ)) ^ 4 - 1))
        ≤ 24 * (ℓ : ℝ) * (s * (α₀ * r) + 15 * (2 * (r * ρ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hsα, h4]
      _ = 24 * ((ℓ : ℝ) * r * (s * α₀ + 30 * ρ)) := by ring
      _ ≤ 24 * (12 * ((s + 3 * 30) * c)) := by linarith only [h]
      _ ≤ rG := by rw [hDd] at hrc; nlinarith only [hrc, hc0, hs0]
  · have h1 : K * (L * (48 * (ℓ : ℝ) * r * (s * α₀ + 10 * ρ))) ≤ K * (D * c) := mul_le_mul_of_nonneg_left hLY hK
    have hDc0 : 0 < D * c := mul_pos hD0 hc0
    have hKDc : 0 ≤ K * (D * c) := mul_nonneg hK hDc0.le
    have h2 : K * (D * c) < 2 * (K + 1) * D * c := by nlinarith only [hKDc, hDc0]
    linarith only [h1, h2, hec]

end RetainedSmallField
end CoreLean

end
