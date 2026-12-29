module

public import CoreLean.WilsonLoop.Core.BoxGaussianBounds
public import CoreLean.WilsonLoop.Core.BoxIntegralSmallness

/-!
# The choice of the constants for the integral of the box

Core `prop:box-denominator`: "The exponent" gives numbers which depend on `L` and `G` only, and
"The integral" chooses `M` large, `M₀ A₀` large if `p₀ = 0`, and then the couplings small.

## Main definitions

* `CoreLean.WilsonLoop.BoxExpansionNumbers`: the numbers of the expansion of the exponent.
* `CoreLean.WilsonLoop.BoxExpansionNumbers.IntegralConditions`: the conditions under which the
  integral is estimated with these numbers, at one order of a system of parameters.

## Main statements

* `CoreLean.WilsonLoop.BoxExpansionNumbers.exists_integralConditions`: the conditions hold at every
  order of every admissible system, for `M`, `M₀ A₀` and the couplings as in the Core.

## References

* Core, `prop:box-denominator` ("The exponent", "The integral"), `def:admissible`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **The numbers of the expansion of the exponent** (Core `prop:box-denominator`, "The exponent"),
chosen before `M`: the radius `r` of the polydisc (the Core's `r_⋆`), the constant `A` of the size
`α = A M⁶ ε_n` of the base (the Core's `10 B₃ B₈`), the constants `C_G` and `C₀` of the gradients of
`Φ` and `Φ_{1-ζ}`, the rate `δ₂` in the factor `e^{-3δ₂ M R_n}`, and the upper bound `C_H` of
`H₂`. -/
structure BoxExpansionNumbers where
  (r A C_G C₀ δ₂ C_H : ℝ)
  r_pos : 0 < r
  r_le : r ≤ 1 / 2
  A_nonneg : 0 ≤ A
  C₀_nonneg : 0 ≤ C₀
  C₀_le : C₀ ≤ C_G
  δ₂_pos : 0 < δ₂

namespace BoxExpansionNumbers

/-- The bound `C₀ e^{-3δ₂ M R}` of the gradient of `Φ_{1-ζ}` is at most the bound `C_G`. -/
theorem C₀_mul_exp_le (E : BoxExpansionNumbers) (M R : ℕ) :
    E.C₀ * Real.exp (-(3 * E.δ₂ * (M * R))) ≤ E.C_G :=
  (mul_le_of_le_one_right E.C₀_nonneg (Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg (mul_nonneg zero_le_three E.δ₂_pos.le) (by positivity))))).trans E.C₀_le

/-- **The conditions for the estimate of the integral** (Core `prop:box-denominator`, "The
integral") at the order `n` of the system `S`, with `D` bonds, `d = dim 𝔤`, the multiplier `M₀` of
the cut-offs, and the constant `Cσ` and the radius `rσ` of the bound of the Haar density. -/
structure IntegralConditions (E : BoxExpansionNumbers) (N d : ℕ) (Cσ rσ M₀ : ℝ)
    (S : ParameterSystem) (n D : ℕ) : Prop where
  /-- `α + r ≤ 1`. -/
  size_add_radius_le : E.A * (S.M : ℝ) ^ 6 * S.ε n + E.r ≤ 1
  /-- The cut-offs lie in the polydisc of radius `r / 2`, where the cubic remainder is bounded. -/
  four_mul_cutoff_le : 4 * (M₀ * S.ε n) ≤ E.r
  /-- The cut-offs lie in the chart of the Haar measure. -/
  two_mul_cutoff_lt : 2 * (M₀ * S.ε n) < Real.log 2
  cutoff_le : M₀ * S.ε n ≤ rσ
  /-- `η_E ≤ 1/4`. -/
  error_le : 2 * E.C₀ * (E.A * (S.M : ℝ) ^ 6 * S.ε n) *
        Real.exp (-(3 * E.δ₂ * (S.M * S.R n))) * D * (M₀ * S.ε n / S.coupling n) / S.coupling n +
      32 * E.C_G * D * (M₀ * S.ε n) ^ 3 / (S.coupling n ^ 2 * E.r ^ 2) +
      Cσ * D * (M₀ * S.ε n) ^ 2 ≤ 1 / 4
  /-- The Gaussian mass outside the plateau of the cut-offs is at most `1/2`. -/
  tail_le : 2 * (d : ℝ) * D * Real.exp (-((8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ *
      (M₀ * S.ε n / S.coupling n) ^ 2 / (2 * N * d))) ≤ 1 / 2
  /-- The logarithm of the Gaussian integral, with the unit for the error, is at most `M⁵`. -/
  cost_le : 1 / 2 * (d : ℝ) * D * (Real.log (2 * Real.pi) +
      max |Real.log (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹| |Real.log E.C_H|) + 1 ≤ (S.M : ℝ) ^ 5

/-- **The choice of the constants** (Core `prop:box-denominator`, "The integral"): first `M` large,
then `M₀ A₀` large in terms of `M` if `p₀ = 0`, then the reference couplings small.  The conditions
hold for every number of bonds up to `5ℓ⁴`, `ℓ = 1600 M`. -/
theorem exists_integralConditions (E : BoxExpansionNumbers) {N : ℕ} (hN : 0 < N) (d : ℕ)
    {Cσ rσ : ℝ} (hCσ : 0 ≤ Cσ) (hrσ : 0 < rσ) :
    ∃ (Mmin : ℕ) (ρmin : ℕ → ℝ), 0 < Mmin ∧ ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ),
      ∀ a : AdmissibleConstants, 0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ →
      ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.M = M →
        S.κs ≤ 1 / 4 → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, ∀ D : ℕ, D ≤ 5 * (1600 * M) ^ 4 →
          E.IntegralConditions N d Cσ rσ M₀ S n D := by
  obtain ⟨M₁, hM₁, hcost⟩ := exists_box_gaussian_log_cost_le d E.C_H one_pos
  obtain ⟨M₂, ρmin, -, htail⟩ := exists_box_gaussian_tail_le hN d (1 / 2) one_half_pos 1 one_pos
  have hA := E.A_nonneg
  have hC₀ := E.C₀_nonneg
  refine ⟨max M₁ M₂, ρmin, lt_max_of_lt_left hM₁, fun M hM M₀ hM₀ a ha ↦ ?_⟩
  have hM' : 0 < M := hM₁.trans_le ((le_max_left _ _).trans hM)
  obtain ⟨γ₁, hγ₁, h₁⟩ := htail M ((le_max_right _ _).trans hM) M₀ hM₀ a ha
  obtain ⟨γ₂, hγ₂, h₂⟩ := a.exists_box_integral_error_le hM' (C := 2 * E.C₀ * (E.A * (M : ℝ) ^ 6))
    E.r hM₀.le (by positivity) (hC₀.trans E.C₀_le) hCσ E.δ₂_pos (η := 1 / 4) (by norm_num)
  -- one radius for the size of the base and the cut-offs
  obtain ⟨γ₃, hγ₃, h₃⟩ := a.exists_box_chart_radius (M₀ := E.A * (M : ℝ) ^ 6 + M₀) (by positivity)
    (lt_min (lt_min (div_pos E.r_pos four_pos) hrσ) (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  rintro S ĝ hS rfl hκ hg n hn D hD
  have hε := S.ε_pos n hn
  have hα : 0 ≤ E.A * (S.M : ℝ) ^ 6 * S.ε n := by positivity
  have hc : 0 < M₀ * S.ε n := by positivity
  have hr₃ : E.A * (S.M : ℝ) ^ 6 * S.ε n + M₀ * S.ε n ≤ min (min (E.r / 4) rσ) (1 / 4) := by
    refine le_trans ?_ (h₃ hS hκ (hg.trans ((min_le_right _ _).trans (min_le_right _ _))) n hn)
    rw [← add_mul]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right S.κs_pos.le)
  obtain ⟨⟨hr₄, hr₅⟩, hr₆⟩ := le_min_iff.1 hr₃ |>.imp_left le_min_iff.1
  have hr := E.r_le
  refine
    { size_add_radius_le := by linarith
      four_mul_cutoff_le := by linarith
      two_mul_cutoff_lt := by linarith [Real.log_two_gt_d9]
      cutoff_le := by linarith
      error_le := ?_
      tail_le := ?_
      cost_le := ?_ }
  · refine le_of_eq_of_le ?_ (h₂ hS (hg.trans ((min_le_right _ _).trans (min_le_left _ _))) n hn D
      hD)
    rw [← mul_assoc (3 * E.δ₂)]
    ring
  · simpa only [div_one] using h₁ hS (hg.trans (min_le_left _ _)) n hn D hD
  · have h1 : 1 ≤ 8 * (1600 * (S.M : ℝ)) ^ 5 := by
      have : (1 : ℝ) ≤ S.M := by exact_mod_cast hM'
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
    rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
    simpa only [one_mul] using hcost S.M ((le_max_left _ _).trans hM) D hD

end BoxExpansionNumbers

end CoreLean.WilsonLoop
