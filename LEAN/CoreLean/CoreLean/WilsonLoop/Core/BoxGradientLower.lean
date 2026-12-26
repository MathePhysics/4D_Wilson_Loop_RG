module

public import CoreLean.WilsonLoop.Core.BoxCurvatureSymbol
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.LevelUnitSymbols
public import CoreLean.WilsonLoop.Core.SingularFactorTwist
public import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.Lipschitz

/-!
# The lower bound of the symbol of the gradient on a box

The gradient of the `0`-forms at the momentum `p`, read on a box of side `s`, is injective off the
period lattice, and its norm is at least `(2/π) d(p) / (s a)`, `a` the spacing.  So its left
inverses, such as the gauge parameter `(∂^T ∂)⁻¹ ∂^T`, are singular factors of the degree `1` of the
one-loop integrands (Supplement `S-prop:current-terms`(d)): "singular factors
`φ = (∂^T ∂)⁻¹ ∂^T`".  The twisted shift `S_μ` by the unit vector `e_μ` is an isometry of `ℓ²` of
the box with `S_μ^s = e^{ip_μ}`, so that `|e^{ip_μ} - 1| ‖f‖ ≤ s ‖S_μ f - f‖`.

## Main statements

* `norm_cellL_boxShift_apply`: the twisted shifts are isometries.
* `mul_momentumDist_mul_norm_le_boxGradientSymbol`: the lower bound.
* `isSingularFactor_pinv_boxGradientSymbol`, `isSingularFactor_comp_pinv_boxGradientSymbol`: the
  gauge parameter `φ` is a singular factor of the degree `1`, and `∂ φ` one of the degree `0`.

## References

Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols", "Bloch norms").
-/

@[expose] public section

open Finset CoreLean.MomentumSymbols
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℂ V] (e : RealForm E V)

section Shift

variable {d s : ℕ} [NeZero s]

/-- The points of the box are permuted by the shift by `v`. -/
theorem bijective_boxMod_add (v : Fin d → ℤ) :
    Function.Bijective fun t : Fin d → Fin s ↦ boxMod s ((fun μ ↦ (t μ : ℤ)) + v) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective
    (g := fun t ↦ boxMod s ((fun μ ↦ (t μ : ℤ)) + -v)) fun t ↦ ?_)
  beta_reduce
  rw [(boxDiv_add_boxDiv_boxMod_add _ _).2, add_neg_cancel_right, boxMod_natCast]

/-- **The twisted shifts are isometries** of `ℓ²` of the box. -/
theorem norm_cellL_boxShift_apply (p : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℤ)
    (f : PiLp 2 fun _ : Fin d → Fin s ↦ e.WithInner) : ‖e.cellL e (boxShift s V p v) f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_bijective _ (bijective_boxMod_add v) _ _ fun t ↦ ?_
  rw [RealForm.cellL_apply, RealForm.cellEquiv_apply, boxShift_apply, map_smul, norm_smul, intPhase,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  rfl

/-- `|e^{ip_μ} - 1| ‖f‖ ≤ s ‖S_μ f - f‖` for the twisted shift `S_μ` by `e_μ`. -/
theorem norm_exp_sub_one_mul_norm_le (p : EuclideanSpace ℝ (Fin d)) (μ : Fin d)
    (f : PiLp 2 fun _ : Fin d → Fin s ↦ e.WithInner) :
    ‖Complex.exp (Complex.I * p μ) - 1‖ * ‖f‖ ≤
      s * ‖e.cellL e (boxShift s V p (Pi.single μ 1)) f - f‖ := by
  set S := e.cellL e (boxShift s V p (Pi.single μ 1))
  have hS : LipschitzWith 1 S := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, ← map_sub, norm_cellL_boxShift_apply, NNReal.coe_one, one_mul, dist_eq_norm]
  have hpow : S^[s] f = Complex.exp (Complex.I * p μ) • f := by
    have h (k : ℕ) (f) : S^[k] f = e.cellL e (boxShift s V p (Pi.single μ 1) ^ k) f := by
      induction k with
      | zero => rw [pow_zero, Function.iterate_zero_apply, Module.End.one_eq_id, e.cellL_id]; rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_eq_comp, e.cellL_comp e e]
        rfl
    rw [h, boxShift_pow, ← natCast_zsmul, boxShift_zsmul, intPhase_single, map_smul,
      Module.End.one_eq_id, e.cellL_id]
    simp
  have h := hS.dist_iterate_le f s
  rw [hpow, dist_comm, dist_comm f, dist_eq_norm, dist_eq_norm] at h
  rwa [← norm_smul, sub_smul, one_smul]

end Shift

variable {s : ℕ} [NeZero s]

/-- **The lower bound of the gradient on a box** (Supplement `S-prop:current-terms`(d)). -/
theorem mul_momentumDist_mul_norm_le_boxGradientSymbol {a : ℝ} (ha : a ≠ 0)
    (p : EuclideanSpace ℝ (Fin 4)) (f : PiLp 2 fun _ : Fin 4 → Fin s ↦ e.WithInner) :
    2 / π * momentumDist p * ‖f‖ ≤
      s * |a| * ‖e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _) f‖ := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set g := e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _) f with hg
  -- the norm of the gradient in terms of the twisted shifts
  have hnorm : (|a| * ‖g‖) ^ 2 =
      ∑ μ, ‖e.cellL e (boxShift s V p (Pi.single μ 1)) f - f‖ ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    have h : g (μ, t) = (a : ℂ)⁻¹ • (e.cellL e (boxShift s V p (Pi.single μ 1)) f - f) t := by
      rw [hg, RealForm.cellL_apply, RealForm.cellEquiv_apply, boxGradientSymbol_apply_eq_boxDiff,
        boxDiff_apply, map_smul, map_sub]
      rfl
    rw [h, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ (abs_ne_zero.2 ha), one_pow, one_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (2 / π * momentumDist p * ‖f‖) ^ 2
      = 4 / π ^ 2 * momentumDist p ^ 2 * ‖f‖ ^ 2 := by ring
    _ ≤ Del0 p.ofLp * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right
        (four_div_pi_sq_mul_momentumDist_sq_le_Del0_ofLp p) (sq_nonneg _)
    _ = ∑ μ, (‖Complex.exp (Complex.I * p μ) - 1‖ * ‖f‖) ^ 2 := by
        rw [Del0, sum_mul]
        exact sum_congr rfl fun μ _ ↦ (mul_pow _ _ _).symm
    _ ≤ ∑ μ, (s * ‖e.cellL e (boxShift s V p (Pi.single μ 1)) f - f‖) ^ 2 :=
        sum_le_sum fun μ _ ↦ pow_le_pow_left₀ (by positivity)
          (norm_exp_sub_one_mul_norm_le e p μ f) 2
    _ = (s * |a| * ‖g‖) ^ 2 := by
        simp only [mul_pow]
        rw [← mul_sum, ← hnorm]
        ring

/-! ### The gauge parameter of the gradient -/

theorem momentumPeriodic_cellL_boxGradientSymbol (a : ℂ) :
    MomentumPeriodic fun p ↦ e.cellL e (boxGradientSymbol s a p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _) :=
  fun ℓ hℓ p ↦ by
    refine congrArg _ (LinearMap.ext fun w ↦ funext fun b ↦ ?_)
    simp only [boxGradientSymbol_apply_eq_boxDiff, boxDiff_apply, boxShift_apply,
      intPhase_add_of_mem_cubicLattice _ hℓ]

omit [NeZero s] in
theorem norm_boxPosition_le_two (t : Fin 4 → Fin s) : ‖boxPosition s t‖ ≤ 2 :=
  (norm_boxPosition_le s t).trans_eq (by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])

theorem hasFDerivBound_phaseTwist_boxGradientSymbol (a : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivBound (phaseTwist (fun b : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s b.2) (boxPosition s)
      fun p ↦ e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _))
      (8 * |a|⁻¹ / s) p :=
  .of_forall_norm_le (by positivity) (differentiable_phaseTwist_boxGradientSymbol e a p)
    fun u ↦ norm_fderiv_phaseTwist_boxGradientSymbol_le e a p u

variable {a : ℝ} (ha : a ≠ 0)
include ha

/-- **The gauge parameter `(∂^T ∂)⁻¹ ∂^T` of a box is a singular factor of the degree `1`**
(Supplement `S-prop:current-terms`(d)), with a constant proportional to the side `s a` of the
box. -/
theorem isSingularFactor_pinv_boxGradientSymbol :
    IsSingularFactor 1 (5 * (π / 2 + 4 * π ^ 2) * (s * |a|)) fun p ↦
      (e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _)).pinv := by
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have ha' := abs_pos.2 ha
  refine (isSingularFactor_pinv (momentumPeriodic_cellL_boxGradientSymbol e (a : ℂ)) zero_le_two
    zero_le_two norm_boxPosition_le_two (fun d ↦ norm_boxPosition_le_two d.2)
    (c := 2 / π / (s * |a|)) (by positivity) (fun q f ↦ ?_)
    fun q ↦ hasFDerivBound_phaseTwist_boxGradientSymbol e a q).mono ?_
  · have h := mul_momentumDist_mul_norm_le_boxGradientSymbol e ha q f
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
    exact h
  · refine le_of_eq ?_
    field_simp
    ring

/-- **The projection onto the gradients of a box is a singular factor of the degree `0`**, with an
absolute constant. -/
theorem isSingularFactor_comp_pinv_boxGradientSymbol :
    IsSingularFactor 0 (5 * (1 + 8 * π)) fun p ↦
      e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _) ∘L
        (e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _)).pinv := by
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have ha' := abs_pos.2 ha
  refine (isSingularFactor_comp_pinv (momentumPeriodic_cellL_boxGradientSymbol e (a : ℂ))
    zero_le_two (fun d ↦ norm_boxPosition_le_two d.2) (c := 2 / π / (s * |a|))
    (by positivity) (fun q f ↦ ?_)
    fun q ↦ hasFDerivBound_phaseTwist_boxGradientSymbol e a q).mono ?_
  · have h := mul_momentumDist_mul_norm_le_boxGradientSymbol e ha q f
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
    exact h
  · refine le_of_eq ?_
    field_simp
    ring

end CoreLean.WilsonLoop
