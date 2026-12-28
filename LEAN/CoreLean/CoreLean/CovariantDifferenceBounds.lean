module

public import CoreLean.Differences

/-!
# Bounds on covariant differences

A difference is `a⁻¹` times the difference of a transported value and a value. So if the transport
`Ad_{U(b)}` multiplies the operator norms by at most `C`, then `‖a‖` times the difference is at most
`C` times the norm of the value which is transported plus the norm of the value at the point. -/

@[expose] public section

namespace CoreLean

variable {N n : ℕ}

open scoped Matrix.Norms.L2Operator

variable {a : ℂ} {U : Config N n} {μ : Fin 4} {x : Site n} {C : ℝ}

/-- `‖(D_{U,μ} λ)(x)‖ ≤ |a|⁻¹ (C ‖λ(x + ae_μ)‖ + ‖λ(x)‖)` if the transport `Ad_{U(x, x + ae_μ)}`
multiplies the norms by at most `C`. -/
theorem norm_Dfw_le_of_norm_Ad_le (hU : ∀ Z, ‖Ad (U μ x) Z‖ ≤ C * ‖Z‖) (l : Form0 N n) :
    ‖Dfw a U μ l x‖ ≤ ‖a‖⁻¹ * (C * ‖l (x + unit n μ)‖ + ‖l x‖) := by
  simp only [Dfw, norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hU _) le_rfl))
    (inv_nonneg.2 (norm_nonneg _))

/-- `‖(D^*_{U,μ} λ)(x)‖ ≤ |a|⁻¹ (C ‖λ(x - ae_μ)‖ + ‖λ(x)‖)` if the transport `Ad_{U(x, x - ae_μ)}`
multiplies the norms by at most `C`. -/
theorem norm_Dbw_le_of_norm_Ad_le (hU : ∀ Z, ‖Ad (U.val ⟨x, μ, false⟩) Z‖ ≤ C * ‖Z‖)
    (l : Form0 N n) : ‖Dbw a U μ l x‖ ≤ ‖a‖⁻¹ * (C * ‖l (x - unit n μ)‖ + ‖l x‖) := by
  simp only [Dbw, norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hU _) le_rfl))
    (inv_nonneg.2 (norm_nonneg _))

/-- `|a| ‖(D_{U,μ} λ)(x)‖ ≤ C ‖λ(x + ae_μ)‖ + ‖λ(x)‖` if the transport `Ad_{U(x, x + ae_μ)}`
multiplies the norms by at most `C`. -/
theorem norm_mul_norm_Dfw_le_of_norm_Ad_le (ha : a ≠ 0) (hU : ∀ Z, ‖Ad (U μ x) Z‖ ≤ C * ‖Z‖)
    (l : Form0 N n) : ‖a‖ * ‖Dfw a U μ l x‖ ≤ C * ‖l (x + unit n μ)‖ + ‖l x‖ := by
  have h := mul_le_mul_of_nonneg_left (norm_Dfw_le_of_norm_Ad_le (a := a) hU l) (norm_nonneg a)
  rwa [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 ha)] at h

/-- `|a| ‖(D^*_{U,μ} λ)(x)‖ ≤ C ‖λ(x - ae_μ)‖ + ‖λ(x)‖` if the transport `Ad_{U(x, x - ae_μ)}`
multiplies the norms by at most `C`. -/
theorem norm_mul_norm_Dbw_le_of_norm_Ad_le (ha : a ≠ 0)
    (hU : ∀ Z, ‖Ad (U.val ⟨x, μ, false⟩) Z‖ ≤ C * ‖Z‖) (l : Form0 N n) :
    ‖a‖ * ‖Dbw a U μ l x‖ ≤ C * ‖l (x - unit n μ)‖ + ‖l x‖ := by
  have h := mul_le_mul_of_nonneg_left (norm_Dbw_le_of_norm_Ad_le (a := a) hU l) (norm_nonneg a)
  rwa [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 ha)] at h

end CoreLean
