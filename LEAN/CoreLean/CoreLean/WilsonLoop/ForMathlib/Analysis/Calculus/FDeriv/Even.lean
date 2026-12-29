module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder

/-!
# Quadratic decay at zero of a locally even function

## Main statements

* `fderiv_eq_zero_of_eventually_even` gives the vanishing derivative at the origin.
* `DifferentiableAt.isBigO_sub_of_eventually_even`: a locally even function `f` that is twice
  differentiable at the origin satisfies `f x - f 0 = O(‖x‖²)`.

## Implementation notes

`ContDiffAt.isBigO_norm_sub_sq` assumes continuous second differentiability. Here the
derivative need only be differentiable at zero, and the same mean value estimate
`Convex.isBigO_pow_succ` applies.

## References

* Core `prop:box-denominator`, “The integral”, applied to the density of `lem:haar-density`.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- Local evenness at zero forces the derivative there to vanish. -/
theorem fderiv_eq_zero_of_eventually_even (he : ∀ᶠ x in 𝓝 0, f (-x) = f x) :
    fderiv ℝ f 0 = 0 := by
  have h : (fun x ↦ f ((-1 : ℝ) • x)) =ᶠ[𝓝 0] f := by simpa [EventuallyEq] using he
  have h' := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, smul_zero, neg_one_smul] at h'
  have hz : (2 : ℝ) • fderiv ℝ f 0 = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h'
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

/-- A locally even function that is twice differentiable at zero differs from its value there by
a term of quadratic order. -/
theorem DifferentiableAt.isBigO_sub_of_eventually_even
    (h₂ : DifferentiableAt ℝ (fderiv ℝ f) 0) (hf : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x)
    (he : ∀ᶠ x in 𝓝 0, f (-x) = f x) :
    (fun x ↦ f x - f 0) =O[𝓝 0] fun x ↦ ‖x‖ ^ 2 := by
  have hD : fderiv ℝ f =O[𝓝 0] fun x ↦ ‖x - 0‖ ^ 1 := by
    simpa only [fderiv_eq_zero_of_eventually_even he, sub_zero, pow_one] using
      h₂.isBigO_sub.norm_right
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff_ball.mp hf
  have hn := Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr : (0 : E) ∈ _)
  have h := (convex_ball (0 : E) r).isBigO_pow_succ (f' := fderiv ℝ f)
    (Metric.mem_ball_self hr) (fun x hx ↦ (hfr x hx).hasFDerivAt.hasFDerivWithinAt) (hn ▸ hD)
  simpa [hn] using h
