module

public import CoreLean.TacticBase
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

/-! # A linear functional of the second order vanishes

`def:fluctuation-remainder`, before `eq:fluctuation-weight`: "by `⟨H₁B, J⟩ = 0` for `Q̃B = 0`". `prop:action-fluctuation`
(its last statement, RAF34) gives `|⟨H₁𝔟(B̃), J⟩| ≤ C‖B̃‖²` with `𝔟(B̃) = Λ(CB̃ − hD̃(CB̃))`, and `|⟨H₁ΛhD̃(CB̃), J⟩| ≤
C'‖B̃‖²` (`rem_bound`); so the linear part `B̃ ↦ ⟨H₁ΛCB̃, J⟩` is bounded by `C''‖B̃‖²` near `0`, hence vanishes:
a linear functional `ℓ` with `|ℓ(x)| ≤ C‖x‖²` for `‖x‖ ≤ r` on a set closed under real scaling vanishes on it.
* `linear_zero_of_sq`. -/

namespace CoreLean
namespace RemainderLocal

/-- **A linear functional bounded by `C‖x‖²` near `0` vanishes** on every set which is closed under the multiplication
by real numbers. -/
theorem linear_zero_of_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ℓ : E →ₗ[ℂ] ℂ)
    (P : E → Prop) (hP : ∀ x, P x → ∀ t : ℝ, P ((t : ℂ) • x)) {r C : ℝ} (hr : 0 < r)
    (hb : ∀ x, P x → ‖x‖ ≤ r → ‖ℓ x‖ ≤ C * ‖x‖ ^ 2) (x : E) (hx : P x) : ℓ x = 0 := by
  by_contra hne
  have hpos : 0 < ‖ℓ x‖ := norm_pos_iff.2 hne
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hne (map_zero ℓ)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  -- at `t x` with `t > 0` small: `t‖ℓ x‖ ≤ C t²‖x‖²`
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set t : ℝ := min (r / ‖x‖) (‖ℓ x‖ / (2 * C' * ‖x‖ ^ 2)) with ht
  have ht0 : 0 < t := lt_min (div_pos hr hxn) (div_pos hpos (by positivity))
  have htr : ‖(t : ℂ) • x‖ ≤ r := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖x‖ ≤ r / ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hxn.le
      _ = r := div_mul_cancel₀ r hxn.ne'
  have h := hb _ (hP x hx t) htr
  rw [map_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at h
  -- `‖ℓ x‖ ≤ C t ‖x‖² ≤ ‖ℓ x‖/2`
  have h1 : ‖ℓ x‖ ≤ C * t * ‖x‖ ^ 2 := by
    have := h
    have e : C * (t * ‖x‖) ^ 2 = t * (C * t * ‖x‖ ^ 2) := by ring
    rw [e] at this
    exact le_of_mul_le_mul_left this ht0
  have h2 : C * t * ‖x‖ ^ 2 ≤ C' * t * ‖x‖ ^ 2 := by
    have := le_max_left C 1
    have h0 : 0 ≤ t * ‖x‖ ^ 2 := by positivity
    nlinarith
  have h3 : C' * t * ‖x‖ ^ 2 ≤ ‖ℓ x‖ / 2 := by
    have htle : t ≤ ‖ℓ x‖ / (2 * C' * ‖x‖ ^ 2) := min_le_right _ _
    have hd : 0 < 2 * C' * ‖x‖ ^ 2 := by positivity
    rw [le_div_iff₀ hd] at htle
    nlinarith
  linarith
