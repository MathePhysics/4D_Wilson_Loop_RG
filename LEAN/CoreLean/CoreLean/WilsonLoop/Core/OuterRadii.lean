module

public import CoreLean.WilsonLoop.Core.CentreOuterRadii

/-!
# Radii for the family outside the old region

Core, `def:evaluation-pairs`, `eq:layer-factor-plus`, `lem:base-current`: the forms of the current of a base exist pointwise, and a holomorphic family of such forms has bounds which are larger by a factor `1 + η`. This factor is taken from the room between the radii `θρ` and `ρ⁺`:
the radii `ρ.outer n` have the smaller factors `(1 + η)θc_{n,i}`, and their larger factors do not exceed those of the radii `ρ.narrow (1/2)`.

## Main statements

* `StepRadii.outer`, `StepRadii.IsValid.outer`: the radii, and that they are valid.
* `StepRadii.IsValid.outer_strict`, `.outer_large`: the factors.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- The number `η = ϰ2^{-n}/8`. -/
def StepRadii.loss (ρ : StepRadii) (n : ℕ) : ℝ := ρ.room * 2⁻¹ ^ n / 8

/-- **The radii for a holomorphic family of forms** over the radii `ρ`. -/
def StepRadii.outer (ρ : StepRadii) (n : ℕ) : StepRadii :=
  { ρ.narrow (1 / 4) with θ := (1 + ρ.loss n) * (ρ.narrow (1 / 4)).θ }

namespace StepRadii.IsValid

variable {ρ : StepRadii} {N L : ℕ}

theorem loss_pos (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (n : ℕ) : 0 < ρ.loss n :=
  div_pos (mul_pos (hρ.room_pos hβ) (pow_pos (by norm_num) n)) (by norm_num)

theorem loss_le (hρ : ρ.IsValid N L) (n i : ℕ) : ρ.loss n ≤ ρ.room * 2⁻¹ ^ (n - i) / 8 :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le n i)) hρ.room_nonneg) (by norm_num)

/-- `(1 + η)θ' < 1` for the number `θ'` of the narrower radii. -/
private theorem outer_lt_one (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (n : ℕ) : (1 + ρ.loss n) * (ρ.narrow (1 / 4)).θ < 1 := by
  have hθ : 0 < ρ.θ := by linarith only [hρ.half_le]
  have hc : 0 < ρ.narrowScale (1 / 4) := hθ.trans (hρ.narrowScale_mem hβ (by norm_num) (by norm_num)).1
  have h₁ : ρ.loss n ≤ ρ.room / 8 := by
    have h := hρ.loss_le n n
    rwa [Nat.sub_self, pow_zero, mul_one] at h
  have h₂ : ρ.loss n * ρ.θ ≤ ρ.room / 8 := (mul_le_of_le_one_right (hρ.loss_pos hβ n).le hρ.lt_one.le).trans h₁
  have h₃ : 1 / 4 * ρ.room ≤ 1 / 4 * ρ.room / (1 - ρ.β) :=
    (le_div_iff₀ (by linarith only [hρ.β_le])).2 (mul_le_of_le_one_right (mul_nonneg (by norm_num) hρ.room_nonneg) (by linarith only [hρ.β_nonneg]))
  have h₄ : ρ.narrowScale (1 / 4) = ρ.θ + 1 / 4 * ρ.room / (1 - ρ.β) := rfl
  change (1 + ρ.loss n) * (ρ.θ / ρ.narrowScale (1 / 4)) < 1
  rw [← mul_div_assoc, div_lt_one hc, h₄]
  linarith only [h₂, h₃, hρ.room_pos hβ]

/-- The radii are valid. -/
theorem outer (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (n : ℕ) : (ρ.outer n).IsValid N L := by
  have h := hρ.narrow hβ (σ := 1 / 4) (by norm_num) (by norm_num)
  have h₁ : (ρ.narrow (1 / 4)).θ ≤ (1 + ρ.loss n) * (ρ.narrow (1 / 4)).θ := le_mul_of_one_le_left (by linarith only [h.half_le]) (by linarith only [hρ.loss_pos hβ n])
  exact { h with
    half_le := h.half_le.trans h₁
    lt_one := hρ.outer_lt_one hβ n
    step := h.step.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ h.β_nonneg) (by norm_num)) }

/-- The smaller factors with the radii are those of `ρ` times `1 + η`. -/
theorem outer_strict (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (n i : ℕ) (r : ℝ) :
    (ρ.outer n).θ * layerFactor (ρ.outer n).β n i * (ρ.narrowScale (1 / 4) * r) = (1 + ρ.loss n) * (ρ.θ * layerFactor ρ.β n i) * r := by
  have h := hρ.narrow_strict hβ (σ := 1 / 4) (by norm_num) (by norm_num) n i r
  change (1 + ρ.loss n) * (ρ.narrow (1 / 4)).θ * layerFactor (ρ.narrow (1 / 4)).β n i * (ρ.narrowScale (1 / 4) * r) = _
  linear_combination (1 + ρ.loss n) * h

/-- **The larger factors with the radii do not exceed those of the radii `ρ.narrow (1/2)`.** -/
theorem outer_large (hρ : ρ.IsValid N L) (hβ : 0 < ρ.β) (n i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (ρ.outer n).factor .large n i * (ρ.narrowScale (1 / 4) * r) ≤ (ρ.narrow (1 / 2)).factor .large n i * (ρ.narrowScale (1 / 2) * r) := by
  have hθ : 0 < ρ.θ := by linarith only [hρ.half_le]
  have hc : 0 < ρ.narrowScale (1 / 4) := hθ.trans (hρ.narrowScale_mem hβ (by norm_num) (by norm_num)).1
  have h₁ := hρ.narrow_large hβ (σ := 1 / 4) (by norm_num) (by norm_num) n i r
  have h₂ := hρ.narrow_large hβ (σ := 1 / 2) (by norm_num) (by norm_num) n i r
  have hη := hρ.loss_pos hβ n
  obtain ⟨t, ht⟩ : ∃ t, t = (ρ.narrow (1 / 4)).θ := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := by rw [ht]; exact div_nonneg hθ.le hc.le
  have htc : t * ρ.narrowScale (1 / 4) = ρ.θ := by rw [ht]; exact div_mul_cancel₀ _ hc.ne'
  have hp₀ : (0 : ℝ) ≤ 2⁻¹ ^ (n - i) := pow_nonneg (by norm_num) _
  have hp₁ : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl : layerFactor ρ.β n i ≤ 1 := layerFactor_le_one hρ.β_nonneg n i
  -- the larger factors grow by at most `2ηθ'`
  have h₃ : (ρ.outer n).factor .large n i ≤ (ρ.narrow (1 / 4)).factor .large n i + 2 * (ρ.loss n * t) := by
    change (1 + ρ.loss n) * (ρ.narrow (1 / 4)).θ * layerFactor ρ.β n i + min (ρ.β * ((1 + ρ.loss n) * (ρ.narrow (1 / 4)).θ) / 2) ((1 - (1 + ρ.loss n) * (ρ.narrow (1 / 4)).θ) * (1 - ρ.β)) * 2⁻¹ ^ (n - i) ≤
      (ρ.narrow (1 / 4)).θ * layerFactor ρ.β n i + min (ρ.β * (ρ.narrow (1 / 4)).θ / 2) ((1 - (ρ.narrow (1 / 4)).θ) * (1 - ρ.β)) * 2⁻¹ ^ (n - i) + 2 * (ρ.loss n * t)
    rw [← ht]
    have hηt : 0 ≤ ρ.loss n * t := mul_nonneg hη.le ht₀
    have hηβ : ρ.β * (ρ.loss n * t) ≤ ρ.loss n * t := mul_le_of_le_one_left hηt (by linarith only [hρ.β_le])
    have hηb : 0 ≤ ρ.loss n * t * (1 - ρ.β) := mul_nonneg hηt (by linarith only [hρ.β_le])
    have h₄ : min (ρ.β * ((1 + ρ.loss n) * t) / 2) ((1 - (1 + ρ.loss n) * t) * (1 - ρ.β)) ≤ min (ρ.β * t / 2) ((1 - t) * (1 - ρ.β)) + ρ.loss n * t := by
      rw [← min_add_add_right]
      refine min_le_min ?_ ?_
      · linarith only [hηβ, hηt]
      · linarith only [hηb, hηt]
    have h₅ := mul_le_mul_of_nonneg_right h₄ hp₀
    have h₆ : ρ.loss n * t * 2⁻¹ ^ (n - i) ≤ ρ.loss n * t := mul_le_of_le_one_right hηt hp₁
    have h₇ : ρ.loss n * t * layerFactor ρ.β n i ≤ ρ.loss n * t := mul_le_of_le_one_right hηt hl
    linarith only [h₅, h₆, h₇]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hc.le hr)
  have h₅ : ρ.loss n * ρ.θ * r ≤ ρ.room * 2⁻¹ ^ (n - i) / 8 * r :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hη.le hρ.lt_one.le).trans (hρ.loss_le n i)) hr
  have h₆ : 2 * (ρ.loss n * t) * (ρ.narrowScale (1 / 4) * r) = 2 * (ρ.loss n * ρ.θ * r) := by
    rw [← htc]
    ring
  rw [h₂]
  rw [add_mul, h₁, h₆] at h₄
  linarith only [h₄, h₅]

end StepRadii.IsValid

end CoreLean.WilsonLoop

end
