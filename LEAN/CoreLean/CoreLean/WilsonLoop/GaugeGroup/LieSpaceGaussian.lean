module

public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormPiLp
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The Gaussian tail for the operator norm cut-off on free bonds

## Main statements

* `LieSpace.measureReal_compl_forall_norm_val_le_gaussianOfForm_le` bounds the probability
  that a bond exceeds the cut-off in Core `prop:box-denominator`.

## Implementation notes

This is `measureReal_compl_forall_le_gaussianOfForm_pi_le` for the operator norm. The scalar
product on each factor gives the normalised Hilbert–Schmidt norm (`LieSpace.norm_eq_hs`), so
`LieSpace.norm_val_le` gives the constant `√N` in the comparison of the norms. The bound is in
the form which `exists_box_gaussian_tail_le` makes small.

## References

* Core `prop:box-denominator`, “The integral”, and `def:group`(ii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

/-- Outside the plateau of the cut-off the Gaussian mass is at most
`2 d D exp(-κ ρ² / (2 N d))`, with `D` bonds and `d = dim 𝔤` (Core `prop:box-denominator`).
The lower bound uses the sum of squared Hilbert–Schmidt norms, without a volume factor, as
`def:norms`(iv) prescribes for a function on a finite set of bonds. -/
theorem measureReal_compl_forall_norm_val_le_gaussianOfForm_le
    {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {ι : Type*} [Fintype ι]
    {Q : QuadraticForm ℝ (ι → LieSpace hG)} {κ ρ : ℝ} (hκ : 0 < κ)
    (hl : ∀ x, κ * (∑ i, ‖x i‖ ^ 2) ≤ Q x) (hρ : 0 ≤ ρ) :
    (gaussianOfForm Q).real {x | ∀ i, ‖val (x i)‖ ≤ ρ}ᶜ ≤
      2 * finrank ℝ (LieSpace hG) * Fintype.card ι *
        Real.exp (-(κ * ρ ^ 2 / (2 * N * finrank ℝ (LieSpace hG)))) := by
  simpa only [Real.sq_sqrt (Nat.cast_nonneg N)] using!
    measureReal_compl_forall_le_gaussianOfForm_pi_le hκ hl (Real.sqrt_nonneg N) norm_val_le hρ

end CoreLean.GaugeGroup.LieSpace
