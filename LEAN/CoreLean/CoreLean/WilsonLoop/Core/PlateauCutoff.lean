module

public import CoreLean.WilsonLoop.Core.PointCutoff

/-!
# The cut-off function which is one near a site

The function `χ_y(x) = ∏_μ χ₁((x_μ - y_μ)/ℓ)` on the torus, with the profile `χ₁` of `LocalCutoff` which is `1`
on `|t| ≤ 1/6` and `0` for `|t| ≥ 1/2`. In the proof of Core, `lem:collar-response`, the affine field is cut
off in the unit of a site; the cut-off is `1` at the neighbours of the site, so that the field and its affine
part have the same first differences there. `pointCutoff` has the value `1` at the site only.

## Main definitions

* `CoreLean.WilsonLoop.plateauCutoff ℓ y`: the function `χ_y` with the unit `ℓ`.

## Main statements

* `CoreLean.WilsonLoop.plateauCutoff_eq_one`, `CoreLean.WilsonLoop.plateauCutoff_eq_zero`.
* `CoreLean.WilsonLoop.abs_plateauCutoff_add_unit_sub_le`: the first differences are at most `9/(2ℓ)`.
* `CoreLean.WilsonLoop.abs_plateauCutoff_second_diff_le`: the second differences are at most `54/ℓ²`.

## References

* Core, `lem:collar-response`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks InteriorSchauder LocalLaplacian

variable {n ℓ : ℕ}

/-- **The cut-off with a plateau about the site `y`** in the unit `ℓ`. -/
def plateauCutoff (ℓ : ℕ) (y x : Site n) : ℝ := ∏ μ, chiR (1 / 6) ((cd (x μ - y μ) : ℝ) / ℓ)

theorem plateauCutoff_nonneg (ℓ : ℕ) (y x : Site n) : 0 ≤ plateauCutoff ℓ y x :=
  prod_nonneg fun _ _ ↦ chiR_nonneg _ _

theorem plateauCutoff_le_one (ℓ : ℕ) (y x : Site n) : plateauCutoff ℓ y x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ chiR_nonneg _ _) fun _ _ ↦ chiR_le_one _ _

/-- The cut-off is `1` at the sites with `|x - y|_∞ ≤ ℓ/6`. -/
theorem plateauCutoff_eq_one [NeZero n] (hℓ : 0 < ℓ) {y x : Site n} (hx : 6 * dinf x y ≤ ℓ) :
    plateauCutoff ℓ y x = 1 := by
  refine prod_eq_one fun μ _ ↦ chiR_eq_one ?_
  have h₁ : 6 * cd (x μ - y μ) ≤ ℓ := (Nat.mul_le_mul_left 6 (cd_le_dinf x y μ)).trans hx
  have h₂ : (6 : ℝ) * cd (x μ - y μ) ≤ ℓ := by exact_mod_cast h₁
  have h₃ : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ h₃ (by norm_num)]
  linarith only [h₂]

/-- The cut-off vanishes at the sites with `|x - y|_∞ ≥ ℓ/2`. -/
theorem plateauCutoff_eq_zero (hℓ : 0 < ℓ) {y x : Site n} (hx : ℓ ≤ 2 * dinf x y) :
    plateauCutoff ℓ y x = 0 := by
  obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ univ_nonempty fun ν ↦ cd (x ν - y ν)
  change dinf x y = cd (x μ - y μ) at hμ
  refine prod_eq_zero (mem_univ μ) (chiR_eq_zero ?_)
  rw [hμ] at hx
  have h₂ : (ℓ : ℝ) ≤ 2 * cd (x μ - y μ) := by exact_mod_cast hx
  have h₃ : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [abs_of_nonneg (by positivity), le_div_iff₀ h₃]
  linarith only [h₂]

/-- The profile on the circle, read at an integer which is not too close to a nonzero multiple of the length
`n` of the circle. -/
theorem chiR_plateau_cd_intCast [NeZero n] (hℓ : 0 < ℓ) (hn : 4 * ℓ ≤ n) {t : ℤ}
    (ht : 2 * t.natAbs + ℓ ≤ 2 * n) :
    chiR (1 / 6) ((cd (t : ZMod n) : ℝ) / ℓ) = chiR (1 / 6) ((ℓ : ℝ)⁻¹ * t) := by
  have h₄ : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have e : |(ℓ : ℝ)⁻¹ * t| = (t.natAbs : ℝ) / ℓ := by
    rw [abs_mul, abs_of_nonneg (by positivity), Nat.cast_natAbs, Int.cast_abs, div_eq_inv_mul]
  by_cases h : 2 * t.natAbs ≤ n - 1
  · rw [cd_intCast_eq h, chiR, chiR, e, abs_of_nonneg (by positivity)]
  · have hcd : ℓ ≤ 2 * cd (t : ZMod n) := by
      by_contra hc
      obtain ⟨c, hc'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((t : ZMod n).valMinAbs) t n).1
        (ZMod.coe_valMinAbs _)
      unfold cd at hc
      have h0 : c = 0 := by
        by_contra h0
        have h1 : n ≤ ((n : ℤ) * c).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 h0)
        rw [← hc'] at h1
        omega
      rw [h0] at hc'
      omega
    have hcd' : (ℓ : ℝ) ≤ 2 * cd (t : ZMod n) := by exact_mod_cast hcd
    have ht' : (ℓ : ℝ) ≤ 2 * t.natAbs := by exact_mod_cast (by omega : ℓ ≤ 2 * t.natAbs)
    rw [chiR_eq_zero, chiR_eq_zero]
    · rw [e, le_div_iff₀ h₄]
      linarith only [ht']
    · rw [abs_of_nonneg (by positivity), le_div_iff₀ h₄]
      linarith only [hcd']

/-- The cut-off read on the covering space `ℤ⁴`. -/
theorem plateauCutoff_eq_chiL [NeZero n] (hℓ : 0 < ℓ) (hn : 4 * ℓ ≤ n) {y x : Site n} {t : Fin 4 → ℤ}
    (hx : ∀ μ, x μ - y μ = (t μ : ZMod n)) (ht : ∀ μ, 2 * (t μ).natAbs + ℓ ≤ 2 * n) :
    plateauCutoff ℓ y x = chiL (ℓ : ℝ)⁻¹ (1 / 6) 0 t :=
  prod_congr rfl fun μ _ ↦ by
    rw [hx, chiR_plateau_cd_intCast hℓ hn (ht μ), tc, Pi.zero_apply, sub_zero]

/-- The cut-off at `x`, at two neighbours and at the corner opposite to `x`, read on the covering space at one
lift of `x`. -/
theorem exists_plateauCutoff_eq_chiL [NeZero n] (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n) (y x : Site n) :
    ∃ t : Fin 4 → ℤ, plateauCutoff ℓ y x = chiL (ℓ : ℝ)⁻¹ (1 / 6) 0 t ∧
      (∀ μ, plateauCutoff ℓ y (x + unit n μ) = chiL (ℓ : ℝ)⁻¹ (1 / 6) 0 (t + e4 μ)) ∧
      ∀ μ ν, plateauCutoff ℓ y (x + unit n μ + unit n ν) =
        chiL (ℓ : ℝ)⁻¹ (1 / 6) 0 (t + e4 μ + e4 ν) := by
  have hℓ' : 0 < ℓ := by omega
  obtain ⟨t, ht⟩ : ∃ t : Fin 4 → ℤ, t = fun κ ↦ (x κ - y κ).valMinAbs := ⟨_, rfl⟩
  have h0 (κ : Fin 4) : (t κ).natAbs ≤ n / 2 := by rw [ht]; exact ZMod.natAbs_valMinAbs_le _
  have hu (μ κ : Fin 4) : (unit n μ κ : ZMod n) = ((e4 μ κ : ℤ) : ZMod n) := by
    by_cases h : κ = μ
    · subst h; simp [unit]
    · simp [unit, h]
  have he (μ κ : Fin 4) : (e4 μ κ).natAbs ≤ 1 := by
    by_cases h : κ = μ
    · subst h; simp
    · simp [h]
  refine ⟨t, plateauCutoff_eq_chiL hℓ' hn (fun κ ↦ ?_)
    fun κ ↦ ?_, fun μ ↦ plateauCutoff_eq_chiL hℓ' hn (fun κ ↦ ?_) fun κ ↦ ?_,
    fun μ ν ↦ plateauCutoff_eq_chiL hℓ' hn (fun κ ↦ ?_) fun κ ↦ ?_⟩
  · simp only [ht, ZMod.coe_valMinAbs]
  · have := h0 κ
    omega
  · simp only [Pi.add_apply, Int.cast_add, ht, ZMod.coe_valMinAbs, hu]
    ring
  · have := h0 κ
    have := he μ κ
    simp only [Pi.add_apply]
    omega
  · simp only [Pi.add_apply, Int.cast_add, ht, ZMod.coe_valMinAbs, hu]
    ring
  · have := h0 κ
    have := he μ κ
    have := he ν κ
    simp only [Pi.add_apply]
    omega

/-- **The first differences of the cut-off** are at most `9/2` in the unit `ℓ`. -/
theorem abs_plateauCutoff_add_unit_sub_le [NeZero n] (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n) (y x : Site n)
    (μ : Fin 4) : |plateauCutoff ℓ y (x + unit n μ) - plateauCutoff ℓ y x| ≤ 9 / 2 * (ℓ : ℝ)⁻¹ := by
  obtain ⟨t, h0, h1, -⟩ := exists_plateauCutoff_eq_chiL hℓ hn y x
  have hε : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < ℓ))
  have h := abs_dfw_chiL (r := 1 / 6) (n₀ := 0) hε (by norm_num) t μ
  rw [dfw, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε] at h
  rw [h0, h1]
  linarith only [h]

/-- **The second differences of the cut-off**, in two directions which may agree, are at most `54` in the unit
`ℓ`. -/
theorem abs_plateauCutoff_second_diff_le [NeZero n] (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n) (y x : Site n)
    (μ ν : Fin 4) :
    |plateauCutoff ℓ y (x + unit n μ + unit n ν) - plateauCutoff ℓ y (x + unit n μ) -
      (plateauCutoff ℓ y (x + unit n ν) - plateauCutoff ℓ y x)| ≤ 54 * ((ℓ : ℝ)⁻¹) ^ 2 := by
  obtain ⟨t, h0, h1, h2⟩ := exists_plateauCutoff_eq_chiL hℓ hn y x
  have hε : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < ℓ))
  have h := dfw_chiL_lip (r := 1 / 6) (n₀ := 0) hε (by norm_num) (t + e4 μ) t ν
  have hl : l1 (t + e4 μ - t) = 1 := by
    rw [add_sub_cancel_left, l1, sum_eq_single μ (fun κ _ hκ ↦ by simp [hκ]) (by simp)]
    simp
  rw [hl, mul_one, dfw, dfw, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε] at h
  rw [h0, h1, h1, h2]
  linarith only [h]

end WilsonLoop

end CoreLean
