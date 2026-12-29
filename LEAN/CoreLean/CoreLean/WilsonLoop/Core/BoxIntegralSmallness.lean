module

public import CoreLean.WilsonLoop.Core.LastTestsConditions

/-!
# The error in the real box integral — Core §14

## Main statements

* `AdmissibleConstants.exists_box_integral_error_le` makes the error `η_E` in
  `prop:box-denominator` arbitrarily small at every order of every admissible system.
* `AdmissibleConstants.eventually_box_linear_le`, `eventually_box_cubic_le` and
  `eventually_box_haar_le` give the three estimates separately.

## Implementation notes

The exponential estimate of `lem:last-tests-conditions` with coefficient one turns
the linear error into a multiple of `ε³/g²`. This also controls the cubic error.
Since `ĝ ≤ g`, replacing the denominator by `ĝ²` leaves a single coupling threshold
with logarithmic exponent `3p₀`. The argument works for every real `p₀`.

## References

* Core `def:admissible`, `lem:last-tests-conditions`, `prop:box-denominator`
  (“The exponent” and “The integral”).
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.AdmissibleConstants

variable (a : AdmissibleConstants) {η : ℝ}

/-- The common small factor `ε³/g²` of the linear and cubic errors in
Core `prop:box-denominator`, with an arbitrary fixed nonnegative coefficient. -/
theorem eventually_mul_cube_div_sq_le {b : ℝ} (hb : 0 ≤ b) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, b * S.ε n ^ 3 / S.coupling n ^ 2 ≤ η := by
  have ht := tendsto_couplingThreshold (b * a.A₀ ^ 3) (a.p₀ * 3)
  have hu : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [a.eventually_forall_ref (hu.and
    (ht.eventually (ge_mem_nhds hη)))] with γ hγ S ĝ h hg n hn
  obtain ⟨hx, hle⟩ := hγ h hg n hn
  have hε := S.ε_pos n hn
  calc b * S.ε n ^ 3 / S.coupling n ^ 2
      ≤ b * S.ε n ^ 3 / ĝ n ^ 2 := by
        have hp := h.ref_pos hn
        gcongr
        exact h.ref_le_coupling n hn
    _ = couplingThreshold (b * a.A₀ ^ 3) (a.p₀ * 3) (ĝ n) := by
        rw [h.ε_eq n hn, couplingThreshold, couplingThreshold,
          Real.rpow_mul (Real.log_zpow_neg_two_pos hx.1 hx.2).le, Real.rpow_ofNat]
        field_simp [hx.1.ne']
    _ ≤ η := hle

/-- The linear error in Core `prop:box-denominator`. Apply the exponential estimate
of `prop:box-background`(ii) with rate `δ = 3 δ₂ M` and with coefficient one. -/
theorem eventually_box_linear_le (B : ℕ) {C M₀ δ : ℝ}
    (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ D : ℕ, D ≤ B →
        C * (S.ε n / S.coupling n) * Real.exp (-(δ * S.R n)) * D *
          (M₀ * S.ε n / S.coupling n) ≤ η := by
  have he := eventually_mul_exp_le_couplingThreshold 1 a.p₀ a.A₀_pos hδ
    (one_lt_two.trans_le a.two_le_r)
  filter_upwards [a.eventually_forall_ref he,
    a.eventually_mul_cube_div_sq_le (b := C * B * M₀) (by positivity) hη]
    with γ hγ hsmall S ĝ h hg n hn D hD
  have hR := hγ h hg n hn _ (h.log_rpow_le_R hn)
  rw [one_mul, ← h.ε_eq n hn] at hR
  have hε := S.ε_pos n hn
  have hc := h.coupling_pos hn
  refine le_trans ?_ (hsmall h hg n hn)
  calc
    _ ≤ C * (S.ε n / S.coupling n) * S.ε n * B * (M₀ * S.ε n / S.coupling n) := by gcongr
    _ = _ := by ring

/-- The cubic Taylor error on the support of the cut-off, with the factor `32`
of Core `prop:box-denominator`. -/
theorem eventually_box_cubic_le (B : ℕ) {C_G M₀ : ℝ} (r : ℝ)
    (hC : 0 ≤ C_G) (hM₀ : 0 ≤ M₀) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ D : ℕ, D ≤ B →
        32 * C_G * D * (M₀ * S.ε n) ^ 3 / (S.coupling n ^ 2 * r ^ 2) ≤ η := by
  filter_upwards [a.eventually_mul_cube_div_sq_le (b := 32 * C_G * B * M₀ ^ 3 / r ^ 2)
    (by positivity) hη] with γ hγ S ĝ h hg n hn D hD
  have hε := S.ε_pos n hn
  refine le_trans ?_ (hγ h hg n hn)
  calc
    _ ≤ 32 * C_G * B * (M₀ * S.ε n) ^ 3 / (S.coupling n ^ 2 * r ^ 2) := by gcongr
    _ = _ := by ring

/-- The quadratic error of the Haar density in Core `prop:box-denominator`. -/
theorem eventually_box_haar_le (B : ℕ) {C : ℝ} (M₀ : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ D : ℕ, D ≤ B →
        C * D * (M₀ * S.ε n) ^ 2 ≤ η := by
  have ht := (((tendsto_couplingThreshold a.A₀ a.p₀).const_mul M₀).pow 2).const_mul
    (C * B)
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at ht
  filter_upwards [a.eventually_forall_ref (ht.eventually (ge_mem_nhds hη))]
    with γ hγ S ĝ h hg n hn D hD
  rw [h.ε_eq n hn]
  exact le_trans (by gcongr) (hγ h hg n hn)

/-- **Uniform smallness of `η_E` in Core `prop:box-denominator`.** Fix the block size,
cut-off multiplier and constants of the estimates before choosing the last reference
coupling. The same bound works for every admissible system, order and number of free
bonds up to `5 (1600 M)⁴`. The coefficients of the linear and Haar errors may differ. -/
theorem exists_box_integral_error_le {M : ℕ} (hM : 0 < M)
    {M₀ C C_G Cσ δ₂ : ℝ} (r : ℝ) (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C) (hG : 0 ≤ C_G)
    (hσ : 0 ≤ Cσ) (hδ : 0 < δ₂) (hη : 0 < η) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, ∀ D : ℕ, D ≤ 5 * (1600 * M) ^ 4 →
        C * (S.ε n / S.coupling n) * Real.exp (-(3 * δ₂ * M * S.R n)) * D *
            (M₀ * S.ε n / S.coupling n) +
          32 * C_G * D * (M₀ * S.ε n) ^ 3 / (S.coupling n ^ 2 * r ^ 2) +
          Cσ * D * (M₀ * S.ε n) ^ 2 ≤ η := by
  let B := 5 * (1600 * M) ^ 4
  have he : 0 < η / 3 := by positivity
  obtain ⟨γ, hγ, h₁, h₂, h₃⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_box_linear_le B hC hM₀ (δ := 3 * δ₂ * M) (by positivity) he).and
    ((a.eventually_box_cubic_le B r hG hM₀ he).and (a.eventually_box_haar_le B M₀ hσ he)))).exists
  refine ⟨γ, hγ, ?_⟩
  intro S ĝ h hg n hn D hD
  exact (add_le_add (add_le_add (h₁ h hg n hn D hD) (h₂ h hg n hn D hD))
    (h₃ h hg n hn D hD)).trans (by linarith)

end CoreLean.WilsonLoop.AdmissibleConstants
