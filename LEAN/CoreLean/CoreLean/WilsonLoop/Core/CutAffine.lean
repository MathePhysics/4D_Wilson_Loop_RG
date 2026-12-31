module

public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.PlateauCutoff
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# An affine function, cut off in the unit of a site

In the proof of Core, `lem:collar-response`, a form is compared near a site with its affine part, which is cut
off in the unit `a = ℓa₀` of the site. This file bounds the values and the first and second differences of the
affine function which is cut off, and the second covariant differences of a function for a gauge field
`U = e^{iX}`.

## Main definitions

* `CoreLean.WilsonLoop.cutAffine ℓ o B D`: the function `χ(z)(B + ∑_ν (z_ν - o_ν)D_ν)`.

## Main statements

* `CoreLean.WilsonLoop.norm_cutAffine_le`, `CoreLean.WilsonLoop.norm_cutAffine_add_unit_sub_le`,
  `CoreLean.WilsonLoop.norm_cutAffine_second_diff_le`: the bounds `5F`, `24F/ℓ` and `280F/ℓ²`.
* `CoreLean.WilsonLoop.norm_transported_second_diff_le`: the second covariant difference.

## References

* Core, `lem:collar-response`, `eq:gauge-maps`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N n ℓ : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The coordinate about `o` increases by one along a bond which is not half-way round the torus. -/
theorem crdAt_add_unit_apply [NeZero n] {o z : Site n} (hz : 2 * (dinf z o + 1) < n) (μ ν : Fin 4) :
    crdAt o (z + unit n μ) ν = crdAt o z ν + if ν = μ then 1 else 0 := by
  have hc : (crdAt o z ν).natAbs ≤ dinf z o := cd_le_dinf z o ν
  unfold crdAt at hc ⊢
  rw [ZMod.valMinAbs_spec]
  constructor
  · rw [Int.cast_add, ZMod.coe_valMinAbs]
    by_cases h : ν = μ
    · subst h; simp [unit]; ring
    · simp [unit, h]
  · rw [Set.mem_Ioc]
    split_ifs <;> constructor <;> omega

/-- **The affine function with the value `B` and the slopes `D` at `o`, cut off in the unit `ℓ`.** -/
def cutAffine (ℓ : ℕ) (o : Site n) (B : Matrix (Fin N) (Fin N) ℂ) (D : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (z : Site n) : Matrix (Fin N) (Fin N) ℂ :=
  (plateauCutoff ℓ o z : ℂ) • (B + ∑ ν, (crdAt o z ν : ℂ) • D ν)

variable [NeZero n] {o z : Site n} {B : Matrix (Fin N) (Fin N) ℂ} {D : Fin 4 → Matrix (Fin N) (Fin N) ℂ}
  {F : ℝ}

/-- The function vanishes at the sites with `|z - o|_∞ ≥ ℓ/2`. -/
theorem cutAffine_eq_zero (hℓ : 0 < ℓ) (hz : ℓ ≤ 2 * dinf z o) : cutAffine ℓ o B D z = 0 := by
  rw [cutAffine, plateauCutoff_eq_zero hℓ hz, Complex.ofReal_zero, zero_smul]

/-- The function has the value `B` at `o`. -/
theorem cutAffine_self (hℓ : 0 < ℓ) : cutAffine ℓ o B D o = B := by
  rw [cutAffine, plateauCutoff_eq_one hℓ (by simp)]
  simp [crdAt]

/-- The function has the value `B + D_μ` at the neighbour of `o` in the direction `μ`. -/
theorem cutAffine_add_unit (hℓ : 6 ≤ ℓ) (hn : 4 * ℓ ≤ n) (μ : Fin 4) :
    cutAffine ℓ o B D (o + unit n μ) = B + D μ := by
  have h₁ : dinf (o + unit n μ) o ≤ 1 := dinf_add_unit o μ
  have h₂ : dinf o o = 0 := dinf_self o
  have hcrd : ∀ ν : Fin 4, crdAt o (o + unit n μ) ν = if ν = μ then 1 else 0 := fun ν ↦ by
    rw [crdAt_add_unit_apply (by omega) μ ν]
    simp [crdAt]
  rw [cutAffine, plateauCutoff_eq_one (by omega) (by omega), Complex.ofReal_one, one_smul]
  simp only [hcrd, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_smul, one_smul, zero_smul,
    sum_ite_eq', mem_univ, ite_true]

/-- The affine function is at most `5F` at the sites with `|z - o|_∞ ≤ ℓ`. -/
theorem norm_affine_le (hB : ‖B‖ ≤ F) (hD : ∀ ν, ℓ * ‖D ν‖ ≤ F) (hz : dinf z o ≤ ℓ) :
    ‖B + ∑ ν, (crdAt o z ν : ℂ) • D ν‖ ≤ 5 * F := by
  have hterm : ∀ ν ∈ (univ : Finset (Fin 4)), ‖(crdAt o z ν : ℂ) • D ν‖ ≤ F := fun ν _ ↦ by
    have h₁ : (crdAt o z ν).natAbs ≤ ℓ := (cd_le_dinf z o ν).trans hz
    have h₂ : ‖(crdAt o z ν : ℂ)‖ ≤ (ℓ : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h₁
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans (hD ν)
  have hsum := norm_sum_le_of_le (univ : Finset (Fin 4)) hterm
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  refine (norm_add_le _ _).trans ?_
  push_cast at hsum
  linarith only [hB, hsum]

/-- The values of the function are at most `5F`. -/
theorem norm_cutAffine_le (hℓ : 0 < ℓ) (hB : ‖B‖ ≤ F) (hD : ∀ ν, ℓ * ‖D ν‖ ≤ F) (z : Site n) :
    ‖cutAffine ℓ o B D z‖ ≤ 5 * F := by
  have hF : 0 ≤ F := (norm_nonneg B).trans hB
  rcases le_or_gt ℓ (2 * dinf z o) with hz | hz
  · rw [cutAffine_eq_zero hℓ hz, norm_zero]
    positivity
  · rw [cutAffine, norm_smul, Complex.norm_real, Real.norm_of_nonneg (plateauCutoff_nonneg ℓ o z)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (plateauCutoff_le_one ℓ o z)).trans
      (norm_affine_le hB hD (by omega))

/-- The step of the affine function along a bond. -/
theorem affine_add_unit (hz : 2 * (dinf z o + 1) < n) (μ : Fin 4) :
    B + ∑ ν, (crdAt o (z + unit n μ) ν : ℂ) • D ν = (B + ∑ ν, (crdAt o z ν : ℂ) • D ν) + D μ := by
  simp only [crdAt_add_unit_apply hz, Int.cast_add, add_smul, sum_add_distrib, Int.cast_ite, Int.cast_one,
    Int.cast_zero, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, add_assoc]

/-- **The first differences of the function** are at most `24F/ℓ`. -/
theorem norm_cutAffine_add_unit_sub_le (hℓ : 4 ≤ ℓ) (hn : 4 * ℓ ≤ n) (hB : ‖B‖ ≤ F)
    (hD : ∀ ν, ℓ * ‖D ν‖ ≤ F) (z : Site n) (μ : Fin 4) :
    ‖cutAffine ℓ o B D (z + unit n μ) - cutAffine ℓ o B D z‖ ≤ 24 * F * (ℓ : ℝ)⁻¹ := by
  have hF : 0 ≤ F := (norm_nonneg B).trans hB
  have hℓ₀ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have h₁ : dinf z o ≤ dinf (z + unit n μ) o + 1 := by
    have h := dinf_triangle z (z + unit n μ) o
    have h' := dinf_add_unit z μ
    rw [dinf_comm] at h'
    omega
  rcases le_or_gt (ℓ + 2) (2 * dinf z o) with hz | hz
  · rw [cutAffine_eq_zero (by omega) (by omega), cutAffine_eq_zero (by omega) (by omega), sub_zero, norm_zero]
    positivity
  · have hDμ : ‖D μ‖ ≤ F * (ℓ : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀' hℓ₀]; exact hD μ
    have hχ := abs_plateauCutoff_add_unit_sub_le (by omega) hn o z μ
    have hg := norm_affine_le (ℓ := ℓ) (o := o) (z := z) hB hD (by omega)
    have hsplit : cutAffine ℓ o B D (z + unit n μ) - cutAffine ℓ o B D z =
        ((plateauCutoff ℓ o (z + unit n μ) - plateauCutoff ℓ o z : ℝ) : ℂ) •
          (B + ∑ ν, (crdAt o z ν : ℂ) • D ν) + (plateauCutoff ℓ o (z + unit n μ) : ℂ) • D μ := by
      rw [cutAffine, cutAffine, affine_add_unit (by omega) μ, Complex.ofReal_sub, sub_smul, smul_add]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (plateauCutoff_nonneg ℓ o _)]
    calc _ ≤ 9 / 2 * (ℓ : ℝ)⁻¹ * (5 * F) + 1 * (F * (ℓ : ℝ)⁻¹) :=
          add_le_add (mul_le_mul hχ hg (norm_nonneg _) (by positivity))
            (mul_le_mul (plateauCutoff_le_one ℓ o _) hDμ (norm_nonneg _) zero_le_one)
      _ ≤ 24 * F * (ℓ : ℝ)⁻¹ := by
          have := mul_nonneg hF (inv_nonneg.2 hℓ₀.le)
          linarith only [this]

/-- **The second differences of the function** are at most `280F/ℓ²`. -/
theorem norm_cutAffine_second_diff_le (hℓ : 4 ≤ ℓ) (hn : 4 * ℓ ≤ n) (hB : ‖B‖ ≤ F)
    (hD : ∀ ν, ℓ * ‖D ν‖ ≤ F) (z : Site n) (μ ν : Fin 4) :
    ‖cutAffine ℓ o B D (z + unit n μ + unit n ν) - cutAffine ℓ o B D (z + unit n μ) -
      (cutAffine ℓ o B D (z + unit n ν) - cutAffine ℓ o B D z)‖ ≤ 280 * F * ((ℓ : ℝ)⁻¹) ^ 2 := by
  have hF : 0 ≤ F := (norm_nonneg B).trans hB
  have hℓ₀ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hstep : ∀ (w : Site n) (κ : Fin 4), dinf w o ≤ dinf (w + unit n κ) o + 1 ∧
      dinf (w + unit n κ) o ≤ dinf w o + 1 := fun w κ ↦ by
    have h := dinf_triangle w (w + unit n κ) o
    have h₂ := dinf_triangle (w + unit n κ) w o
    have h' := dinf_add_unit w κ
    have h'' := h'
    rw [dinf_comm] at h''
    omega
  have h₁ := hstep z μ
  have h₂ := hstep z ν
  have h₃ := hstep (z + unit n μ) ν
  rcases le_or_gt (ℓ + 4) (2 * dinf z o) with hz | hz
  · rw [cutAffine_eq_zero (by omega) (by omega), cutAffine_eq_zero (by omega) (by omega),
      cutAffine_eq_zero (by omega) (by omega), cutAffine_eq_zero (by omega) (by omega), sub_zero, sub_zero,
      norm_zero]
    positivity
  · have hDκ : ∀ κ, ‖D κ‖ ≤ F * (ℓ : ℝ)⁻¹ := fun κ ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀' hℓ₀]; exact hD κ
    have hχ := abs_plateauCutoff_second_diff_le (by omega) hn o z μ ν
    have hχν := abs_plateauCutoff_add_unit_sub_le (by omega) hn o (z + unit n μ) ν
    have hχμ := abs_plateauCutoff_add_unit_sub_le (by omega) hn o (z + unit n ν) μ
    rw [add_right_comm z (unit n ν) (unit n μ)] at hχμ
    have hg := norm_affine_le (ℓ := ℓ) (o := o) (z := z) hB hD (by omega)
    have hsplit : cutAffine ℓ o B D (z + unit n μ + unit n ν) - cutAffine ℓ o B D (z + unit n μ) -
        (cutAffine ℓ o B D (z + unit n ν) - cutAffine ℓ o B D z) =
        ((plateauCutoff ℓ o (z + unit n μ + unit n ν) - plateauCutoff ℓ o (z + unit n μ) -
          (plateauCutoff ℓ o (z + unit n ν) - plateauCutoff ℓ o z) : ℝ) : ℂ) •
            (B + ∑ κ, (crdAt o z κ : ℂ) • D κ) +
          ((plateauCutoff ℓ o (z + unit n μ + unit n ν) - plateauCutoff ℓ o (z + unit n μ) : ℝ) : ℂ) • D μ +
          ((plateauCutoff ℓ o (z + unit n μ + unit n ν) - plateauCutoff ℓ o (z + unit n ν) : ℝ) : ℂ) •
            D ν := by
      rw [cutAffine, cutAffine, cutAffine, cutAffine, affine_add_unit (z := z + unit n μ) (by omega) ν,
        affine_add_unit (z := z) (by omega) μ, affine_add_unit (z := z) (by omega) ν]
      simp only [Complex.ofReal_sub, sub_smul, smul_add]
      abel
    rw [hsplit]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ 54 * ((ℓ : ℝ)⁻¹) ^ 2 * (5 * F) + 9 / 2 * (ℓ : ℝ)⁻¹ * (F * (ℓ : ℝ)⁻¹) +
          9 / 2 * (ℓ : ℝ)⁻¹ * (F * (ℓ : ℝ)⁻¹) :=
          add_le_add (add_le_add (mul_le_mul hχ hg (norm_nonneg _) (by positivity))
            (mul_le_mul hχν (hDκ μ) (norm_nonneg _) (by positivity)))
            (mul_le_mul hχμ (hDκ ν) (norm_nonneg _) (by positivity))
      _ ≤ 280 * F * ((ℓ : ℝ)⁻¹) ^ 2 := by
          have := mul_nonneg hF (sq_nonneg (ℓ : ℝ)⁻¹)
          linarith only [this]

/-- **The second covariant difference for transports `e^{iX}`** (Core, `eq:gauge-maps`): `V` is the transport
in the first direction, `W` and `W'` are those in the second direction at the two sites, and `f, f₁, f₂, f₁₂`
are the values at the corners. -/
theorem norm_transported_second_diff_le {X Y Y' : Matrix (Fin N) (Fin N) ℂ} (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) (hY' : IsSelfAdjoint Y') (f f₁ f₂ f₁₂ : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad (expU (Complex.I • X)) (Ad (expU (Complex.I • Y')) f₁₂ - f₂) -
        (Ad (expU (Complex.I • Y)) f₁ - f)‖ ≤
      ‖f₁₂ - f₂ - (f₁ - f)‖ + 2 * ‖X‖ * ‖f₁₂ - f₂‖ + 2 * ‖Y‖ * ‖f₁₂ - f₁‖ +
        (4 * (‖X‖ * ‖Y'‖) + 2 * ‖Y' - Y‖) * ‖f₁₂‖ := by
  have hsplit : Ad (expU (Complex.I • X)) (Ad (expU (Complex.I • Y')) f₁₂ - f₂) -
        (Ad (expU (Complex.I • Y)) f₁ - f) =
      (f₁₂ - f₂ - (f₁ - f)) + (Ad (expU (Complex.I • X)) (f₁₂ - f₂) - (f₁₂ - f₂)) +
        (Ad (expU (Complex.I • Y)) (f₁₂ - f₁) - (f₁₂ - f₁)) +
        ((Ad (expU (Complex.I • X)) (Ad (expU (Complex.I • Y')) f₁₂ - f₁₂) -
          (Ad (expU (Complex.I • Y')) f₁₂ - f₁₂)) +
          (Ad (expU (Complex.I • Y')) f₁₂ - Ad (expU (Complex.I • Y)) f₁₂)) := by
    simp only [Ad_sub]
    abel
  have h₁ := norm_Ad_expU_sub_le hX (f₁₂ - f₂)
  have h₂ := norm_Ad_expU_sub_le hY (f₁₂ - f₁)
  have h₃ := (norm_Ad_expU_sub_le hX (Ad (expU (Complex.I • Y')) f₁₂ - f₁₂)).trans
    (mul_le_mul_of_nonneg_left (norm_Ad_expU_sub_le hY' f₁₂) (by positivity))
  have h₄ := norm_Ad_expU_sub_Ad_expU_le hY' hY f₁₂
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add₃_le) (norm_add_le _ _)).trans ?_)
  linarith only [h₁, h₂, h₃, h₄]

end CoreLean.WilsonLoop
