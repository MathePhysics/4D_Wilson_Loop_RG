module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The real logarithm of a function known through an exponential

If `exp f = c I` near a point, for a complex function `f` which is continuous at the point, a
constant `c` and a real function `I`, then `log |I| - f` is constant near the point.  Neither the
sign of `I` nor its continuity is assumed: `I` does not vanish, as the exponential does not, and
`I(x)/I(x₀) = e^{f(x) - f(x₀)}` is real with a positive real part as soon as
`|Im (f(x) - f(x₀))| < π/2`.

## Main statements

* `ContinuousAt.eventually_ofReal_log_eq_add`
-/

@[expose] public section

open Filter Topology

/-- **The real logarithm of a function known through an exponential**: if `f` is continuous at `x₀`
and `exp f = c I` near `x₀` with a constant `c` and a real function `I`, then
`log I = f + (log I(x₀) - f(x₀))` near `x₀`, for the real logarithm. -/
theorem ContinuousAt.eventually_ofReal_log_eq_add {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} {I : X → ℝ} {c : ℂ} {x₀ : X} (hf : ContinuousAt f x₀)
    (h : ∀ᶠ x in 𝓝 x₀, Complex.exp (f x) = c * I x) :
    ∀ᶠ x in 𝓝 x₀, (Real.log (I x) : ℂ) = f x + (Real.log (I x₀) - f x₀) := by
  have h₀ := h.self_of_nhds
  have hcI : c * (I x₀ : ℂ) ≠ 0 := h₀ ▸ Complex.exp_ne_zero _
  have hc := left_ne_zero_of_mul hcI
  have hI₀ : I x₀ ≠ 0 := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hcI)
  have him : ContinuousAt (fun x ↦ (f x - f x₀).im) x₀ :=
    Complex.continuous_im.continuousAt.comp (hf.sub continuousAt_const)
  have hsmall : ∀ᶠ x in 𝓝 x₀, |(f x - f x₀).im| < Real.pi / 2 :=
    him.abs.eventually (gt_mem_nhds (by simpa using Real.pi_div_two_pos))
  filter_upwards [h, hsmall] with x hx hs
  have hs' := abs_lt.1 hs
  -- `e^{f(x) - f(x₀)} = I(x)/I(x₀)` is real, and its real part is positive
  have he : Complex.exp (f x - f x₀) = ((I x / I x₀ : ℝ) : ℂ) := by
    rw [Complex.exp_sub, hx, h₀, mul_div_mul_left _ _ hc, Complex.ofReal_div]
  have hpos : 0 < I x / I x₀ := by
    rw [← Complex.ofReal_re (I x / I x₀), ← he, Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hs')
  have hI : I x ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hlog : ((Real.log (I x / I x₀) : ℝ) : ℂ) = f x - f x₀ := by
    rw [Complex.ofReal_log hpos.le, ← he, Complex.log_exp (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [Real.log_div hI hI₀, Complex.ofReal_sub] at hlog
  linear_combination hlog
