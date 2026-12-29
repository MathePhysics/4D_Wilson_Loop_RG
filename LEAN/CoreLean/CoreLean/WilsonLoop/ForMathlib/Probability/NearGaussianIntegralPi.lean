module

public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormPiLp

/-!
# Nearly Gaussian integrals on a finite product

## Main statements

* `abs_log_integral_exp_neg_half_pi_le` estimates the Gaussian normalisation.
* `integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le` gives positivity and
  the logarithmic bound with the perturbation and the tail explicit.
* `integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le_add_one` is the bound when these
  two errors add up to at most one.

## Implementation notes

Upstream's `CoreLean.GaussDet.gauss_coords` computes a coordinate integral by a
determinant. Here the two bounds on the form suffice. Transfer only the normalisation
to the Hilbert product. The cut-off, perturbation and tail estimate stay on the space
of functions, with the product of the canonical volumes.

## References

* Core `prop:box-denominator`, “The integral”, and `eq:box-denominator`.
-/

@[expose] public section

open MeasureTheory Module Real

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Q : QuadraticForm ℝ (ι → E)} {κ C : ℝ} (hκ : 0 < κ)
  (hl : ∀ x, κ * (∑ i, ‖x i‖ ^ 2) ≤ Q x) (hu : ∀ x, Q x ≤ C * ∑ i, ‖x i‖ ^ 2)

include hκ hl hu

/-- The Gaussian part of the logarithmic bound in Core `prop:box-denominator`, with
coercivity and boundedness in the sum of squared norms. -/
theorem abs_log_integral_exp_neg_half_pi_le :
    |log (∫ x, exp (-Q x / 2))| ≤
      1 / 2 * (finrank ℝ E : ℝ) * Fintype.card ι * (log (2 * π) + max |log κ| |log C|) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)
  have h := abs_log_integral_exp_neg_half_sub_le (Q := Q.comp L.toLinearMap) hκ
    (PiLp.forall_norm_sq_iff (p := fun s x ↦ κ * s ≤ Q x).mpr hl)
    (PiLp.forall_norm_sq_iff (p := fun s x ↦ Q x ≤ C * s).mpr hu)
  have hd : finrank ℝ (PiLp 2 fun _ : ι ↦ E) = finrank ℝ E * Fintype.card ι := by
    rw [L.toLinearEquiv.finrank_eq, finrank_pi_fintype]
    simp [mul_comm]
  rw [hd, Nat.cast_mul, mul_div_right_comm, div_eq_inv_mul, ← one_div] at h
  rw [PiLp.integral_eq_integral_ofLp, mul_add]
  have hp : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.two_le_pi])
  rw [add_comm]
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans_eq ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) hp)]

variable {k e : (ι → E) → ℝ} {A : Set (ι → E)} {η δ : ℝ}
  (hk : Measurable k) (he : Measurable e) (hA : MeasurableSet A)
  (hk₀ : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) (hkA : ∀ x ∈ A, k x = 1)
  (hη : ∀ x, k x ≠ 0 → |e x| ≤ η) (htail : (gaussianOfForm Q).real Aᶜ ≤ δ) (hδ : δ < 1)

include hk he hA hk₀ hkA hη htail hδ

/-- The estimate of Core `prop:box-denominator` before choosing the scales. The error
is at most one as soon as `η - log (1 - δ) ≤ 1`, where `δ` bounds the Gaussian mass
outside the plateau of the cut-off. -/
theorem integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le :
    0 < ∫ x, k x * exp (-Q x / 2 + e x) ∧
    |log (∫ x, k x * exp (-Q x / 2 + e x))| ≤
      1 / 2 * (finrank ℝ E : ℝ) * Fintype.card ι * (log (2 * π) + max |log κ| |log C|) +
        (η - log (1 - δ)) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)
  -- Pull back positive definiteness along the inverse identification.
  have hQ : Q.PosDef := by
    have hp := QuadraticMap.posDef_of_mul_norm_sq_le (Q := Q.comp L.toLinearMap) hκ
      (PiLp.forall_norm_sq_iff (p := fun s x ↦ κ * s ≤ Q x).mpr hl)
    exact hp.comp_of_injective (f := L.symm.toLinearMap) L.symm.injective
  have := isProbabilityMeasure_gaussianOfForm hQ
  rw [probReal_compl_eq_one_sub hA] at htail
  have hm : 1 - δ ≤ (gaussianOfForm Q).real A := sub_le_comm.mp htail
  have hp := (sub_pos.mpr hδ).trans_le hm
  have hJ := integral_cutoff_mul_exp_neg_half_add_pos hQ hk he hA hk₀ hkA hη hp
  have hr := abs_log_integral_cutoff_mul_exp_neg_half_add_div_le hQ hk he hA hk₀ hkA hη hp
  rw [log_div hJ.ne' (hQ.integral_exp_neg_half_pos volume).ne'] at hr
  refine ⟨hJ, ?_⟩
  rw [add_comm _ (η - _)]
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans
    (add_le_add (hr.trans (sub_le_sub_left (log_le_log (sub_pos.mpr hδ) hm) _))
      (abs_log_integral_exp_neg_half_pi_le hκ hl hu))

/-- **The integral** in Core `prop:box-denominator`, where the perturbation and the tail together
cost at most one: `|log 𝒥| ≤ ½ d D (log 2π + max{|log κ|, |log C|}) + 1`. The bound has the form
of `exists_box_gaussian_log_cost_le`. -/
theorem integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le_add_one
    (hsmall : η - log (1 - δ) ≤ 1) :
    0 < ∫ x, k x * exp (-Q x / 2 + e x) ∧
    |log (∫ x, k x * exp (-Q x / 2 + e x))| ≤
      1 / 2 * (finrank ℝ E : ℝ) * Fintype.card ι *
        (log (2 * π) + max |log κ| |log C|) + 1 :=
  (integral_cutoff_mul_exp_neg_half_add_pi_pos_and_abs_log_le
    hκ hl hu hk he hA hk₀ hkA hη htail hδ).imp_right fun h ↦ h.trans (by gcongr)

end ProbabilityTheory
