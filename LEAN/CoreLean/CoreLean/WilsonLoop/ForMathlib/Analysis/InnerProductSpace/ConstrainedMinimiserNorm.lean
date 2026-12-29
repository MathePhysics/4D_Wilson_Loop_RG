module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.RegularisedSchur

/-!
# The norm of the minimiser of a form under a linear constraint

## Main statements

* `LinearMap.IsPositive.inner_constrainedMinimiser`: the form at the minimiser is the form of
  `(Q T⁻¹ Q^*)⁻¹`.
* `LinearMap.IsPositive.sq_norm_constrainedMinimiser_le`: lower bounds of `T` and of `Q T⁻¹ Q^*`
  bound the minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹`.
* `LinearMap.norm_regularisedSchurComplement_one_le`: the regularised projection
  `1 - D (DᵀD + P)⁻¹ Dᵀ` is a contraction.
-/

@[expose] public section

open Function
open scoped InnerProductSpace RealInnerProductSpace Ring

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T : E →ₗ[ℝ] E} {Q : E →ₗ[ℝ] F}

/-- The form of `T` at the constrained minimiser of `z` is the form of `(Q T⁻¹ Q^*)⁻¹` at `z`. -/
theorem IsPositive.inner_constrainedMinimiser (hT : T.IsPositive) (hTu : IsUnit T)
    (hQ : Surjective Q) (z : F) :
    ⟪constrainedMinimiser T Q z, T (constrainedMinimiser T Q z)⟫ =
      ⟪z, T.blockFormInverse Q z⟫ := by
  rw [← comp_apply T, self_comp_constrainedMinimiser hTu, comp_apply, adjoint_inner_right,
    ← comp_apply Q, hT.comp_constrainedMinimiser hTu hQ, id_apply]

/-- **The norm of the constrained minimiser**: if `‖x‖² ≤ a ⟪x, T x⟫` and
`‖z‖² ≤ b ⟪z, Q T⁻¹ Q^* z⟫`, then `‖A‖² ≤ a b ‖z‖²` for the minimiser `A` of `⟪x, T x⟫` on
`Q x = z`. -/
theorem IsPositive.sq_norm_constrainedMinimiser_le (hT : T.IsPositive) (hTu : IsUnit T)
    (hQ : Surjective Q) {a b : ℝ} (ha : 0 ≤ a) (h : ∀ x, ‖x‖ ^ 2 ≤ a * ⟪x, T x⟫)
    (h' : ∀ z, ‖z‖ ^ 2 ≤ b * ⟪z, T.averageCovariance Q z⟫) (z : F) :
    ‖constrainedMinimiser T Q z‖ ^ 2 ≤ a * b * ‖z‖ ^ 2 := by
  set y := T.blockFormInverse Q z
  have hy : T.averageCovariance Q y = z :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel _ (hT.isUnit_averageCovariance hTu hQ)) z
  have h₁ := h' y
  rw [hy] at h₁
  have h₂ := real_inner_le_norm y z
  rcases (norm_nonneg y).eq_or_lt with hy₀ | hy₀
  · rw [← hy, norm_eq_zero.1 hy₀.symm]
    simp
  · have hyz : 0 ≤ ⟪y, z⟫ := by
      rw [← hy]
      exact (hT.averageCovariance Q).inner_nonneg_right y
    have hb : 0 ≤ b := by
      by_contra! hb
      nlinarith [pow_pos hy₀ 2, mul_nonneg (neg_nonneg.2 hb.le) hyz]
    have h₄ : ‖y‖ ≤ b * ‖z‖ := by
      refine le_of_mul_le_mul_left ?_ hy₀
      nlinarith [mul_le_mul_of_nonneg_left h₂ hb]
    calc _ ≤ a * ⟪z, y⟫ := (h _).trans_eq (by rw [hT.inner_constrainedMinimiser hTu hQ])
      _ ≤ a * (‖z‖ * (b * ‖z‖)) := mul_le_mul_of_nonneg_left
        ((real_inner_le_norm z y).trans (mul_le_mul_of_nonneg_left h₄ (norm_nonneg z))) ha
      _ = _ := by ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {D : V →ₗ[ℝ] E} {P : V →ₗ[ℝ] V}

/-- **The regularised projection is a contraction**: `‖(1 - D (DᵀD + P)⁻¹ Dᵀ) g‖ ≤ ‖g‖` for a
positive `P`. -/
theorem norm_regularisedSchurComplement_one_le (hP : P.IsPositive)
    (hu : IsUnit (D.adjoint ∘ₗ D + P)) (g : E) : ‖regularisedSchurComplement 1 D P g‖ ≤ ‖g‖ := by
  have h := inner_regularisedSchurComplement_apply_self (M := 1) (D := D) (P := P)
    IsSymmetric.one hu g
  have h₁ : ‖regularisedSchurComplement 1 D P g‖ ^ 2 ≤ ⟪g, regularisedSchurComplement 1 D P g⟫ := by
    rw [h, ← real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (hP.inner_nonneg_right _)
  have h₂ := h₁.trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (regularisedSchurComplement 1 D P g)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg g
  · exact le_of_mul_le_mul_right (by rwa [sq] at h₂) h0


end LinearMap
