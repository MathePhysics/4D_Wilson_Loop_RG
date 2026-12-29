module

public import CoreLean.WilsonLoop.Core.FluctuationFactor
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.PiNormSq

/-!
# The cubes with a large fluctuation

Let a function `A` on a finite set of bonds be large at a bond of each of the cubes of a set `F`,
where a bond belongs to at most two cubes.  Then at least half as many bonds as there are cubes in
`F` carry a large value, and the Gaussian weight of `A` is at most a small factor for each cube of
`F` times a Gaussian weight of half the rate, whose integral is a constant for each bond (Core, the
proof of `lem:step-component-factor`, "the failed tests of the fluctuation").

## Main statements

* `CoreLean.GaugeGroup.LieSpace.card_mul_sq_le`: `#F t² ≤ 2N ∑_b |A(b)|²`.
* `CoreLean.GaugeGroup.LieSpace.exp_neg_sum_sq_le`: the bound of the Gaussian weight.
* `CoreLean.GaugeGroup.LieSpace.lintegral_exp_neg_sum_sq`: the integral which remains.

## Implementation notes

* The Core expands the indicator of the set of cubes into a sum over the choices of a bond for each
  cube, which costs a factor `8(LMR_{n+1})⁴` for each cube.  The bound here holds at each function
  `A`, so that no such sum occurs.

## References

* Core, `lem:step-component-factor`, `lem:fluctuation-factor`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {B ι : Type*} [Fintype B] [DecidableEq ι]

/-- **The cubes with a large value are few**: if each cube of `F` contains an end of a bond `b` with
`‖A(b)‖ ≥ t`, and a bond has its ends in at most two cubes, then `#F t² ≤ 2N ∑_b |A(b)|²`. -/
theorem card_mul_sq_le (A : B → LieSpace hG) {t : ℝ} (ht : 0 ≤ t) (F : Finset ι)
    (ends : B → Finset ι) (hends : ∀ b, #(ends b) ≤ 2)
    (h : ∀ q ∈ F, ∃ b, q ∈ ends b ∧ t ≤ ‖val (A b)‖) :
    (#F : ℝ) * t ^ 2 ≤ 2 * N * ∑ b, ‖A b‖ ^ 2 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · rw [card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun b _ ↦ sq_nonneg _)
  haveI : Nonempty B := ⟨(h q₀ hq₀).choose⟩
  choose! β hβ hβt using h
  have h1 : #F ≤ 2 * #(F.image β) := card_le_mul_card_image F 2 fun b _ ↦
    (card_le_card fun q hq ↦ by
      obtain ⟨hq1, rfl⟩ := mem_filter.1 hq
      exact hβ q hq1).trans (hends b)
  have h2 : ∀ b ∈ F.image β, t ^ 2 ≤ N * ‖A b‖ ^ 2 := fun b hb ↦ by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
    calc t ^ 2 ≤ (Real.sqrt N * ‖A (β q)‖) ^ 2 :=
          pow_le_pow_left₀ ht ((hβt q hq).trans (norm_val_le _)) 2
      _ = N * ‖A (β q)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt N.cast_nonneg]
  have h3 : (#(F.image β) : ℝ) * t ^ 2 ≤ N * ∑ b, ‖A b‖ ^ 2 := by
    rw [← nsmul_eq_mul, mul_sum]
    exact (card_nsmul_le_sum _ _ _ h2).trans
      (sum_le_univ_sum_of_nonneg fun b ↦ mul_nonneg N.cast_nonneg (sq_nonneg _))
  calc (#F : ℝ) * t ^ 2 ≤ (2 * #(F.image β) : ℕ) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) (sq_nonneg t)
    _ = 2 * (#(F.image β) * t ^ 2) := by push_cast; ring
    _ ≤ 2 * (N * ∑ b, ‖A b‖ ^ 2) := mul_le_mul_of_nonneg_left h3 zero_le_two
    _ = 2 * N * ∑ b, ‖A b‖ ^ 2 := by ring

/-- **The Gaussian weight at a function with large values in the cubes of `F`**:
`e^{-γ/4 ∑_b |A(b)|²} ≤ e^{-γ t² #F/(16N)} e^{-γ/8 ∑_b |A(b)|²}`. -/
theorem exp_neg_sum_sq_le [NeZero N] (A : B → LieSpace hG) {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (F : Finset ι) (ends : B → Finset ι) (hends : ∀ b, #(ends b) ≤ 2)
    (h : ∀ q ∈ F, ∃ b, q ∈ ends b ∧ t ≤ ‖val (A b)‖) :
    Real.exp (-(γ / 4 * ∑ b, ‖A b‖ ^ 2)) ≤
      Real.exp (-(γ * t ^ 2 / (16 * N) * #F)) * Real.exp (-(γ / 8) * ∑ b, ‖A b‖ ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 := mul_le_mul_of_nonneg_left (card_mul_sq_le A ht F ends hends h)
    (div_nonneg hγ (by positivity : (0 : ℝ) ≤ 16 * N))
  have h2 : γ / (16 * N) * (2 * N * ∑ b, ‖A b‖ ^ 2) = γ / 8 * ∑ b, ‖A b‖ ^ 2 := by
    field_simp
    ring
  have h3 : γ / (16 * N) * (#F * t ^ 2) = γ * t ^ 2 / (16 * N) * #F := by ring
  rw [h2, h3] at h1
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith only [h1])

/-- **The integral of the remaining Gaussian weight** is `√(8π/γ)^{dim 𝔤 · #B}`. -/
theorem lintegral_exp_neg_sum_sq {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ A : B → LieSpace hG, ENNReal.ofReal (Real.exp (-(γ / 8) * ∑ b, ‖A b‖ ^ 2)) =
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / γ) ^
        (Module.finrank ℝ (LieSpace hG) * Fintype.card B)) := by
  rw [GaussianFourier.lintegral_ofReal_rexp_neg_mul_sum_sq_norm (div_pos hγ (by norm_num)),
    div_div_eq_mul_div, mul_comm Real.pi 8]

end CoreLean.GaugeGroup.LieSpace

end

end
