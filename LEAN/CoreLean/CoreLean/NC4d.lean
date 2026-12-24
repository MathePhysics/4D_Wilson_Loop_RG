module

public import CoreLean.NC4c

@[expose] public section

/-! # `lem:near-cancellation`, Step 4 (part 4): the polynomial `𝗽_x` and its coefficients

Proof of `lem:near-cancellation`, Step 4: "`N(c) = 𝗽_x(n, ν) + ρ(c)` [...] where `𝗽_x(n, ν) ≔ φ₁ + φ₂ + ψ₀ + ψ₁` is a
polynomial of the degree at most two in `n` whose coefficients have norms at most `Ch²α²`, the coefficients of `L_n` and of
`ℓ(c)` being at most `hα` and `h²α`." With `L_n = Σ_κn_κY_κ` and `ℓ_n = Σ_κn_κD_κ`, the four terms of `phi_expansion` are
`Σ_κ n_κa_κ + Σ_{κ,κ'} n_κn_κ'A_{κκ'}` (`poly_eq`) with `a_κ = DR(0)[Y_κ] + G(0, D_κ)` and
`A_{κκ'} = ½D²R(0)[Y_κ, Y_κ'] + D_LG(0, D_κ')[Y_κ]` (multilinearity; `G(·, v)` is linear in `v`). Cauchy's estimate
(`cauchy_coeff`, `R` bounded by `24‖Y₀‖` and `G(·, v)` by `26‖v‖` on `‖L‖ ≤ 1/64`) and polarization
(`D²R(0)` is symmetric, `iteratedFDeriv_perm`) give `‖a_κ‖ ≤ 1536‖Y₀‖(‖Y_κ‖ + ‖D_κ‖)` and
`‖A_{κκ'}‖ ≤ 2^{17}‖Y₀‖(‖Y_κ‖ + ‖Y_κ'‖)² + 1664‖D_κ'‖‖Y_κ‖` (`coeff_a_bound`, `coeff_A_bound`).
* `Lsum`, `coeffA1`, `coeffA2`, `poly_eq`, `fderiv_Rf_bound`, `D2_Rf_bound`, `coeff_a_bound`, `coeff_A_bound`. -/

open Metric Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `Σ_κ n_κY_κ`. -/
def Lsum (Y : Fin 4 → Mat) (n : Z4) : Mat := ∑ κ, ((n κ : ℤ) : ℂ) • Y κ

/-- The bilinear coefficient of `½D²R(0)`. -/
def coeffA1 (Y₀ u v : Mat) : Mat := (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (Rf Y₀)) 0 u v

/-- The bilinear coefficient of `D_LG(0, ·)[·]`. -/
def coeffA2 (Y₀ u v : Mat) : Mat := fderiv ℂ (fun L' => Gd Y₀ L' v) 0 u

/-- **The four terms of the expansion are a polynomial of the degree two in `n`.** -/
theorem poly_eq {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (Y D : Fin 4 → Mat) (n : Z4) :
    fderiv ℂ (Rf Y₀) 0 (Lsum Y n) + (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (Rf Y₀) 0 ![Lsum Y n, Lsum Y n] +
        Gd Y₀ 0 (Lsum D n) + fderiv ℂ (fun L' => Gd Y₀ L' (Lsum D n)) 0 (Lsum Y n) =
      ∑ κ, ((n κ : ℤ) : ℂ) • (fderiv ℂ (Rf Y₀) 0 (Y κ) + Gd Y₀ 0 (D κ)) +
        ∑ κ, ∑ κ', (((n κ : ℤ) : ℂ) * ((n κ' : ℤ) : ℂ)) • (coeffA1 Y₀ (Y κ) (Y κ') + coeffA2 Y₀ (Y κ) (D κ')) := by
  -- `G(·, Σ_κ'n_κ'D_κ') = Σ_κ' n_κ'G(·, D_κ')`
  have hGlin : (fun L' => Gd Y₀ L' (Lsum D n)) = fun L' => ∑ κ', ((n κ' : ℤ) : ℂ) • Gd Y₀ L' (D κ') := by
    funext L'
    unfold Gd Lsum
    rw [map_sum]
    simp only [map_smul]
  have hdiff : ∀ κ', DifferentiableAt ℂ (fun L' => ((n κ' : ℤ) : ℂ) • Gd Y₀ L' (D κ')) 0 := fun κ' =>
    ((Gd_analyticOnNhd hY (D κ') 0 (by simp)).differentiableAt).fun_const_smul _
  have hfG : fderiv ℂ (fun L' => Gd Y₀ L' (Lsum D n)) 0 =
      ∑ κ', ((n κ' : ℤ) : ℂ) • fderiv ℂ (fun L' => Gd Y₀ L' (D κ')) 0 := by
    rw [hGlin, fderiv_fun_sum (fun κ' _ => hdiff κ')]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    exact fderiv_const_smul (c := ((n κ' : ℤ) : ℂ)) ((Gd_analyticOnNhd hY (D κ') 0 (by simp)).differentiableAt)
  have hG0 : Gd Y₀ 0 (Lsum D n) = ∑ κ, ((n κ : ℤ) : ℂ) • Gd Y₀ 0 (D κ) := by
    unfold Gd Lsum
    rw [map_sum]
    simp only [map_smul]
  rw [hfG, hG0, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Lsum, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, coeffA1, coeffA2, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun x x_1 => ((2 : ℂ)⁻¹ * (((n x : ℤ) : ℂ) * ((n x_1 : ℤ) : ℂ))) •
    fderiv ℂ (fderiv ℂ (Rf Y₀)) 0 (Y x_1) (Y x))]
  simp only [mul_comm, mul_assoc]
  abel


/-- `R` is bounded by `24‖Y₀‖` on `‖L‖ ≤ 1/64`. -/
theorem Rf_bound {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (L : Mat) (hL : ‖L‖ ≤ 1 / 64) : ‖Rf Y₀ L‖ ≤ 24 * ‖Y₀‖ := by
  have := Phi_zero_bound hY hL
  have hm : 1536 * ‖L‖ * ‖Y₀‖ ≤ 1536 * (1 / 64) * ‖Y₀‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (norm_nonneg _)
  unfold Rf; linarith only [this, hm]

/-- **`‖DR(0)[u]‖ ≤ 1536‖Y₀‖‖u‖`**. -/
theorem fderiv_Rf_bound {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (u : Mat) :
    ‖fderiv ℂ (Rf Y₀) 0 u‖ ≤ 1536 * ‖Y₀‖ * ‖u‖ := by
  have h := cauchy_coeff (f := Rf Y₀) (ρ := 1 / 64) (ρ₂ := 1 / 32) (M := 24 * ‖Y₀‖) (by norm_num) (by norm_num)
    (Rf_analytic hY) (Rf_bound hY) 1 u
  rw [iteratedFDeriv_one_apply] at h
  refine h.trans_eq ?_
  simp only [Nat.factorial_one, Nat.cast_one, pow_one]
  ring

/-- **The polarization bound**: `‖D²R(0)[u, v]‖ ≤ 98304‖Y₀‖(‖u‖ + ‖v‖)²`. -/
theorem D2_Rf_bound {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (u v : Mat) :
    ‖fderiv ℂ (fderiv ℂ (Rf Y₀)) 0 u v‖ ≤ 98304 * ‖Y₀‖ * (‖u‖ + ‖v‖) ^ 2 := by
  have hc : ∀ w : Mat, ‖fderiv ℂ (fderiv ℂ (Rf Y₀)) 0 w w‖ ≤ 196608 * ‖Y₀‖ * ‖w‖ ^ 2 := fun w => by
    have h := cauchy_coeff (f := Rf Y₀) (ρ := 1 / 64) (ρ₂ := 1 / 32) (M := 24 * ‖Y₀‖) (by norm_num) (by norm_num)
      (Rf_analytic hY) (Rf_bound hY) 2 w
    rw [iteratedFDeriv_two_apply] at h
    refine h.trans_eq ?_
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  -- the symmetry of `D²R(0)`
  have hsymm : fderiv ℂ (fderiv ℂ (Rf Y₀)) 0 v u = fderiv ℂ (fderiv ℂ (Rf Y₀)) 0 u v := by
    have h := iteratedFDeriv_perm (f := Rf Y₀) isOpen_ball (Rf_analytic hY) (x := 0) (by simp) ![u, v]
      (Equiv.swap 0 1)
    have e : (![u, v] ∘ Equiv.swap 0 1 : Fin 2 → Mat) = ![v, u] := by funext i; fin_cases i <;> rfl
    rw [e, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h
    simpa using h
  set B := fderiv ℂ (fderiv ℂ (Rf Y₀)) 0 with hB
  have hpol : B (u + v) (u + v) - B (u - v) (u - v) = (4 : ℂ) • B u v := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, hsymm]
    rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul, two_smul]
    abel
  have h4 : ‖(4 : ℂ) • B u v‖ ≤ 196608 * ‖Y₀‖ * ‖u + v‖ ^ 2 + 196608 * ‖Y₀‖ * ‖u - v‖ ^ 2 := by
    rw [← hpol]
    exact (norm_sub_le _ _).trans (add_le_add (hc _) (hc _))
  rw [norm_smul, show ‖(4 : ℂ)‖ = 4 by norm_num] at h4
  have e1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
  have e2 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
  have s1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
  have s2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  have hY0 := norm_nonneg Y₀
  have m1 := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 196608 * ‖Y₀‖)
  have m2 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 196608 * ‖Y₀‖)
  nlinarith only [h4, m1, m2]

/-- **The linear coefficients**: `‖DR(0)[Y] + G(0, D)‖ ≤ 1536‖Y₀‖(‖Y‖ + ‖D‖)`. -/
theorem coeff_a_bound {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (Y D : Mat) :
    ‖fderiv ℂ (Rf Y₀) 0 Y + Gd Y₀ 0 D‖ ≤ 1536 * ‖Y₀‖ * (‖Y‖ + ‖D‖) := by
  have h1 := fderiv_Rf_bound hY Y
  have h2 := Gd_bound hY (L := 0) (by simp) D
  rw [norm_zero, zero_add] at h2
  have := norm_add_le (fderiv ℂ (Rf Y₀) 0 Y) (Gd Y₀ 0 D)
  nlinarith only [h1, h2, this]

/-- **The quadratic coefficients**: `‖A1(u, u') + A2(u, v)‖ ≤ 49152‖Y₀‖(‖u‖ + ‖u'‖)² + 1664‖v‖‖u‖`. -/
theorem coeff_A_bound {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (u u' v : Mat) :
    ‖coeffA1 Y₀ u u' + coeffA2 Y₀ u v‖ ≤ 49152 * ‖Y₀‖ * (‖u‖ + ‖u'‖) ^ 2 + 1664 * ‖v‖ * ‖u‖ := by
  have h1 := D2_Rf_bound hY u u'
  have h2 := cauchy_coeff (f := fun L' => Gd Y₀ L' v) (ρ := 1 / 64) (ρ₂ := 1 / 32) (M := 26 * ‖v‖) (by norm_num)
    (by norm_num) (Gd_analyticOnNhd hY v) (fun L' hL' => by
      have := Gd_bound hY hL' v
      have hm : 1536 * (‖L'‖ + ‖Y₀‖) * ‖v‖ ≤ 26 * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith only [hL', hY]
      exact this.trans hm) 1 u
  rw [iteratedFDeriv_one_apply] at h2
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at h2
  have h1' : ‖coeffA1 Y₀ u u'‖ ≤ 49152 * ‖Y₀‖ * (‖u‖ + ‖u'‖) ^ 2 := by
    unfold coeffA1
    rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith only [h1]
  have h2' : ‖coeffA2 Y₀ u v‖ ≤ 1664 * ‖v‖ * ‖u‖ := by
    unfold coeffA2
    refine h2.trans_eq ?_
    ring
  exact (norm_add_le _ _).trans (add_le_add h1' h2')

end RetainedNear
end CoreLean

end
