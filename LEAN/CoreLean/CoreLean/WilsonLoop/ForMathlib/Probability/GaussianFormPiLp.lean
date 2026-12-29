module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiLp
public import CoreLean.WilsonLoop.ForMathlib.Probability.NearGaussianIntegral

/-!
# Gaussian tails on finite products of Euclidean spaces

## Main statements

* `PiLp.forall_norm_sq_iff` reads a condition on `‖x‖ ^ 2` in `PiLp 2 E` as one on
  `∑ i, ‖x i‖ ^ 2`, such as a lower or an upper bound of a quadratic form.
* `ProbabilityTheory.measureReal_compl_forall_le_gaussianOfForm_le` bounds the Gaussian
  mass outside a product cut-off in terms of the dimension of each factor, and
  `ProbabilityTheory.measureReal_compl_forall_le_gaussianOfForm_pi_le` is the same bound for a
  form on the functions `ι → E`.

## Implementation notes

Use `Pi.orthonormalBasis` and `OrthonormalBasis.norm_le_card_mul_iSup_norm_inner` to pass
from the cut-off to the coordinate tail. Only the dimension of one factor enters the
exponent. Mathlib's Fernique bounds control the norm of the whole vector and do not
give these constants for a coordinate cut-off. `map_gaussianOfForm` carries the bound from the
Hilbert product to the functions.

## References

* Core `prop:box-denominator`, “The integral”.
-/

@[expose] public section

open MeasureTheory Module Real WithLp
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- A condition on the square of the norm of `PiLp 2 E` is a condition on the sum of the squares
of the norms.  With `p s x := κ * s ≤ Q x` and `p s x := Q x ≤ C * s` it pulls back the two bounds
of a quadratic form `Q`. -/
theorem PiLp.forall_norm_sq_iff {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {p : ℝ → (∀ i, E i) → Prop} :
    (∀ x : PiLp 2 E, p (‖x‖ ^ 2) x.ofLp) ↔ ∀ x, p (∑ i, ‖x i‖ ^ 2) x := by
  simp only [PiLp.norm_sq_eq_of_L2]
  exact (WithLp.equiv 2 (∀ i, E i)).forall_congr_left

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {κ c ρ : ℝ} {u : E → ℝ}

/-- Gaussian mass outside a product cut-off for any size function dominated by a multiple of
the norm. The covariance can couple the factors, and the index type and the orthonormal basis
may be empty. -/
theorem measureReal_compl_forall_le_gaussianOfForm_le
    {Q : QuadraticForm ℝ (PiLp 2 fun _ : ι ↦ E)} (hκ : 0 < κ) (hl : ∀ x, κ * ‖x‖ ^ 2 ≤ Q x)
    (hc : 0 ≤ c) (hu : ∀ y, u y ≤ c * ‖y‖) (hρ : 0 ≤ ρ) :
    (gaussianOfForm Q).real {x | ∀ i, u (x i) ≤ ρ}ᶜ ≤
      2 * finrank ℝ E * Fintype.card ι * exp (-(κ * ρ ^ 2 / (2 * c ^ 2 * finrank ℝ E))) := by
  have := isProbabilityMeasure_gaussianOfForm (QuadraticMap.posDef_of_mul_norm_sq_le hκ hl)
  let d := finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let B := Pi.orthonormalBasis (fun _ : ι ↦ b)
  let t := ρ / (c * √d)
  have ht : 0 ≤ t := by
    unfold t
    positivity
  -- No cancellation is needed when the dimension or the norm bound vanishes.
  have hscale : c * (√d * t) ≤ ρ := by
    rw [← mul_assoc]
    rcases eq_or_ne (c * √d) 0 with h | h
    · rwa [h, zero_mul]
    · exact (mul_div_cancel₀ ρ h).le
  refine le_trans (b := (gaussianOfForm Q).real {x | ∃ j, t < |⟪B j, x⟫|})
    (measureReal_mono ?_) ?_
  · intro x hx
    change ∃ j, t < |⟪B j, x⟫|
    by_contra! h
    apply hx
    intro i
    refine (hu (x i)).trans (le_trans ?_ hscale)
    refine mul_le_mul_of_nonneg_left ((b.norm_le_card_mul_iSup_norm_inner (x i)).trans ?_) hc
    rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Real.iSup_le (fun j ↦ ?_) ht) (Real.sqrt_nonneg _)
    -- The (i, j) coordinate in the product basis is the j coordinate of x i.
    have hj := h ⟨i, j⟩
    rw [← B.repr_apply_apply] at hj
    rw [← b.repr_apply_apply, Real.norm_eq_abs]
    exact hj
  · refine (measureReal_exists_lt_abs_inner_gaussianOfForm_le B hκ hl ht).trans_eq ?_
    have ht₂ : t ^ 2 = ρ ^ 2 / (c ^ 2 * d) := by
      unfold t
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [ht₂, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    push_cast
    dsimp [d]
    rw [show -κ * (ρ ^ 2 / (c ^ 2 * finrank ℝ E)) / 2 =
      -(κ * ρ ^ 2 / (2 * c ^ 2 * finrank ℝ E)) by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring]
    ring

/-- Gaussian mass outside a product cut-off, for a form on the functions `ι → E` which is bounded
below by the sum of the squares of the norms. -/
theorem measureReal_compl_forall_le_gaussianOfForm_pi_le {Q : QuadraticForm ℝ (ι → E)}
    (hκ : 0 < κ) (hl : ∀ x, κ * (∑ i, ‖x i‖ ^ 2) ≤ Q x) (hc : 0 ≤ c)
    (hu : ∀ y, u y ≤ c * ‖y‖) (hρ : 0 ≤ ρ) :
    (gaussianOfForm Q).real {x | ∀ i, u (x i) ≤ ρ}ᶜ ≤
      2 * finrank ℝ E * Fintype.card ι * exp (-(κ * ρ ^ 2 / (2 * c ^ 2 * finrank ℝ E))) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)
  have ht := measureReal_compl_forall_le_gaussianOfForm_le (Q := Q.comp e.toLinearMap) hκ
    (PiLp.forall_norm_sq_iff (p := fun s x ↦ κ * s ≤ Q x).mpr hl) hc hu hρ
  have hm : (gaussianOfForm Q).map e.symm = gaussianOfForm (Q.comp e.toLinearMap) :=
    map_gaussianOfForm Q e.symm
  have he : MeasurableEmbedding e.symm := e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rwa [← hm, Measure.real, he.map_apply] at ht

end ProbabilityTheory
