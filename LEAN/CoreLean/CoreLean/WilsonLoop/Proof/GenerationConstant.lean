module

public import CoreLean.WilsonLoop.Proof.CarriedStepBounds

/-!
# The generation constant — [WL] `prop:carried-sup`

`GenerationParams.generationTerm` includes the growth allowed by `eq:rho-ratio`.
Before that growth, `generationFactor` pays for the cover by earlier traversals.
`exp_mul_excessFactor_le` compares the two size weights per unit of production size.
The eventual majorant in `summable_generationTerm` is a geometric series times its index.
-/

@[expose] public section

open Real Filter

noncomputable section

namespace CoreLean.WilsonLoop

/-- The step-independent inputs of [WL] `eq:generation-constant`. Use `U = u_⋆ M`,
`μ = min (1/2) (c_F M / c_G)`, `cpl = max 2 (8 c_G / (c_F L))` and
`Kf = carriedRadiusConstant λ_r B_♯ c_F c_𝖿`. Only their signs matter here. -/
structure GenerationParams where
  β₀ : ℝ
  Kf : ℝ
  U : ℝ
  μ : ℝ
  cpl : ℝ
  beta_nonneg : 0 ≤ β₀
  radius_nonneg : 0 ≤ Kf
  unit_pos : 0 < U
  mu_pos : 0 < μ
  plain_nonneg : 0 ≤ cpl

namespace GenerationParams

variable (p : GenerationParams) (L : ℕ) (ν : ℝ)

/-- Coefficient of the covariant estimate after spending the size reserve
([WL] `eq:generation-constant`). -/
def covariantCost : ℝ := 1280 * p.U / (exp 1 * ν * p.μ) + 13

/-- The cost of one generation before the change of ρ ([WL] `eq:generation-production`). -/
def generationFactor (m : ℕ) : ℝ :=
  if m < generationThreshold L p.β₀ p.Kf then (L : ℝ) ^ m else
    p.Kf * carriedKappa p.β₀ m * (((L : ℝ) ^ m)⁻¹ * p.covariantCost ν +
      p.cpl * exp (-(ν * p.μ / (32 * p.U) * (L : ℝ) ^ m)))

/-- The summand of [WL] `eq:generation-constant`, including the change of ρ. -/
def generationTerm (m : ℕ) : ℝ :=
  (1 + p.β₀) ^ (6 * m) * p.generationFactor L ν m

/-- The constant Ĉ in [WL] `eq:generation-constant`, starting at generation one. -/
def generationConstant : ℝ := ∑' i, p.generationTerm L ν (i + 1)

/-- The constant C_c of [WL] `eq:sup-constant`, with `CS = C_{S'}`. -/
def supConstant (CS : ℝ) : ℝ := 1 + 2 * (1 + p.generationConstant L ν) * CS

/-- The excess ε divided by the production norm in the three cases of [WL]
`prop:one-carried`, used multiplicatively also when that norm is zero. -/
def excessFactor (m : ℕ) (σ δ : ℝ) : ℝ :=
  if m < generationThreshold L p.β₀ p.Kf then 1 else
    carriedRadiusFactor L p.β₀ p.Kf m 1 *
      if δ ≤ p.μ then (40 * δ / p.μ + 13 * ((L : ℝ) ^ m)⁻¹) * exp (ν * σ / 8192)
      else p.cpl

variable {L ν} {σ δ : ℝ}

theorem covariantCost_nonneg (hν : 0 < ν) : 0 ≤ p.covariantCost ν := by
  have := p.unit_pos
  have := p.mu_pos
  unfold covariantCost
  positivity

theorem generationFactor_nonneg (hν : 0 < ν) (m : ℕ) : 0 ≤ p.generationFactor L ν m := by
  have := p.covariantCost_nonneg hν
  have := p.radius_nonneg
  have := p.plain_nonneg
  have := carriedKappa_nonneg p.β₀ m
  unfold generationFactor
  split <;> positivity

theorem generationTerm_nonneg (hν : 0 < ν) (m : ℕ) : 0 ≤ p.generationTerm L ν m := by
  have := p.beta_nonneg
  exact mul_nonneg (by positivity) (p.generationFactor_nonneg hν m)

theorem generationConstant_nonneg (hν : 0 < ν) : 0 ≤ p.generationConstant L ν := by
  exact tsum_nonneg fun _ ↦ p.generationTerm_nonneg hν _

/-- Finiteness in [WL] `eq:generation-constant`. Bound the exponential by the reciprocal
of its argument and compare the tail with `m ((1 + β₀)^6 / L)^m`. -/
theorem summable_generationTerm (hν : 0 < ν) (hL : (1 + p.β₀) ^ 6 < L) :
    Summable (p.generationTerm L ν) := by
  have hb := p.beta_nonneg
  have hK := p.radius_nonneg
  have hc := p.plain_nonneg
  have hu := p.unit_pos
  have hμ := p.mu_pos
  have hpos : 0 < (L : ℝ) := lt_trans (by positivity) hL
  let a := ν * p.μ / (32 * p.U)
  have ha : 0 < a := by unfold a; positivity
  have hq : ‖(1 + p.β₀) ^ 6 / L‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hpos]
    exact hL
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left
    (p.Kf * (1 + p.β₀) ^ 2 * (p.covariantCost ν + p.cpl * a⁻¹))).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (generationThreshold L p.β₀ p.Kf),
    eventually_ge_atTop 1] with m hm hm'
  have hs : √(m : ℝ) ≤ m := sqrt_le_self_iff.2 (.inr (by exact_mod_cast hm'))
  have he : exp (-(a * (L : ℝ) ^ m)) ≤ a⁻¹ * ((L : ℝ) ^ m)⁻¹ := by
    rw [exp_neg, ← mul_inv]
    exact inv_anti₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [Real.norm_of_nonneg (p.generationTerm_nonneg hν m), generationTerm, generationFactor,
    ite_eq_right hm.not_gt, carriedKappa, pow_one, div_pow, ← pow_mul]
  have := p.covariantCost_nonneg hν
  calc
    _ ≤ (1 + p.β₀) ^ (6 * m) * (p.Kf * ((1 + p.β₀) ^ 2 * m) *
        (((L : ℝ) ^ m)⁻¹ * p.covariantCost ν + p.cpl * (a⁻¹ * ((L : ℝ) ^ m)⁻¹))) := by
      gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The exact loss of size exponent in [WL] `eq:excess-covariant`. -/
theorem supSizeRate_add (ν : ℝ) : supSizeRate * ν + ν / 8192 = 15 / 16 * ν := by
  unfold supSizeRate
  ring

/-- The unused size weight for [WL] `prop:one-carried`(iii). -/
theorem exp_supSizeRate_le (hν : 0 < ν) (hσ : 0 ≤ σ) :
    exp (supSizeRate * ν * σ) ≤ exp (ν * σ) := by
  apply exp_le_exp.mpr
  unfold supSizeRate
  nlinarith [mul_nonneg hν.le hσ]

/-- Absorb the linear loss of [WL] `eq:carried-sizes`, including σ = 0. -/
theorem size_mul_exp_le (hν : 0 < ν) (σ : ℝ) :
    σ * exp (-(ν * σ / 16)) ≤ 16 / (exp 1 * ν) := by
  have h := mul_exp_neg_le_exp_neg_one (ν * σ / 16)
  rw [exp_neg 1] at h
  field_simp at h ⊢
  nlinarith

/-- The covariant case of [WL] `prop:carried-sup`, after factoring out the common
radius factor and production size. -/
theorem covariant_le (hν : 0 < ν) (hσ : 0 ≤ σ) {r : ℝ} (hr : 0 ≤ r)
    (hδ : δ ≤ 2 * p.U * r * σ) :
    exp (supSizeRate * ν * σ) * ((40 * δ / p.μ + 13 * r) * exp (ν * σ / 8192)) ≤
      exp (ν * σ) * (r * p.covariantCost ν) := by
  have hu := p.unit_pos
  have hμ := p.mu_pos
  have hrate : supSizeRate * ν * σ + ν * σ / 8192 = ν * σ + -(ν * σ / 16) := by
    linarith [congrArg (· * σ) (supSizeRate_add ν)]
  rw [mul_comm (40 * δ / p.μ + _), ← mul_assoc, ← exp_add, hrate, exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_add]
  calc
    _ ≤ 80 * p.U * r / p.μ * (σ * exp (-(ν * σ / 16))) + 13 * r := by
      apply add_le_add
      · rw [show 80 * p.U * r / p.μ * (σ * exp (-(ν * σ / 16))) =
          exp (-(ν * σ / 16)) * (40 * (2 * p.U * r * σ) / p.μ) by ring]
        gcongr
      · exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 (by
          exact neg_nonpos.mpr (by positivity)))
    _ ≤ 80 * p.U * r / p.μ * (16 / (exp 1 * ν)) + 13 * r := by
      gcongr
      exact size_mul_exp_le hν _
    _ = _ := by unfold covariantCost; ring

/-- The plain case of [WL] `prop:carried-sup`. A large δ forces a large size. -/
theorem plain_le (hν : 0 < ν) {x : ℝ} (hx : 0 < x)
    (hδ : δ ≤ 2 * p.U * x⁻¹ * σ) (hμ : p.μ < δ) :
    p.μ * x / (2 * p.U) < σ ∧
      exp (supSizeRate * ν * σ) ≤ exp (ν * σ) * exp (-(ν * p.μ / (32 * p.U) * x)) := by
  have hu := p.unit_pos
  have hμ' := p.mu_pos
  have hs : p.μ * x / (2 * p.U) < σ := by
    have := hμ.trans_le hδ
    field_simp at this ⊢
    linarith
  refine ⟨hs, ?_⟩
  have hσ : 0 < σ := lt_trans (by positivity) hs
  rw [← exp_add, exp_le_exp, supSizeRate]
  have h := mul_lt_mul_of_pos_left hs hν
  field_simp at h ⊢
  nlinarith [mul_pos (mul_pos hν hσ) hu]

/-- All cases of the weighted excess of [WL] `eq:carried-pointwise`, per unit of
production size. The denominator cancels the traversal count in `eq:generation-production`. -/
theorem exp_mul_excessFactor_le (hν : 0 < ν) (hL : 0 < (L : ℝ)) (m : ℕ) (hσ : 0 ≤ σ)
    (hδ : δ ≤ 2 * p.U * ((L : ℝ) ^ m)⁻¹ * σ) :
    exp (supSizeRate * ν * σ) * p.excessFactor L ν m σ δ ≤
      exp (ν * σ) * (p.generationFactor L ν m / (L : ℝ) ^ m) := by
  have hK := p.radius_nonneg
  have hc := p.plain_nonneg
  have hκ := carriedKappa_nonneg p.β₀ m
  have ha := p.covariantCost_nonneg hν
  unfold generationFactor excessFactor
  split
  · rw [mul_one, div_self (by positivity), mul_one]
    exact exp_supSizeRate_le hν hσ
  rw [carriedRadiusFactor, pow_one, div_eq_mul_inv _ ((L : ℝ) ^ m), mul_left_comm,
    mul_right_comm (p.Kf * _) (_ + _) _, mul_left_comm (exp (ν * σ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · exact (p.covariant_le hν hσ (by positivity) hδ).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le)
  next h =>
    have he := (p.plain_le hν (pow_pos hL m) hδ (lt_of_not_ge h)).2
    refine (mul_le_mul_of_nonneg_right he hc).trans ?_
    rw [mul_assoc, mul_comm _ p.cpl]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (exp_pos _).le

end GenerationParams

end CoreLean.WilsonLoop
