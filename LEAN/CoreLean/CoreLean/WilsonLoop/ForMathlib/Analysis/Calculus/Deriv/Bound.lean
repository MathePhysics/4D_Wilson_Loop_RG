module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A bound of the derivative from one of the increments with an error of the second order

Mathlib's `HasDerivAt.le_of_lip'` bounds the derivative at `x₀` by `A` if the increments are at most
`A ‖x - x₀‖` near `x₀`.  Here they may have an error of the second order.

## Main statements

* `HasDerivAt.norm_le_of_norm_sub_le_add_sq`: if `‖f(x) - f(x₀)‖ ≤ A ‖x - x₀‖ + B ‖x - x₀‖²` for `x`
  near `x₀`, then `‖f'(x₀)‖ ≤ A`.
-/

@[expose] public section

open Filter Topology

/-- **A derivative from a bound of the first order**: if `‖f(x) - f(x₀)‖ ≤ A ‖x - x₀‖ + B ‖x - x₀‖²`
for `x` near `x₀`, then `‖f'(x₀)‖ ≤ A`. -/
theorem HasDerivAt.norm_le_of_norm_sub_le_add_sq {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x₀ : 𝕜} {A B : ℝ}
    (hf : HasDerivAt f f' x₀)
    (h : ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ A * ‖x - x₀‖ + B * ‖x - x₀‖ ^ 2) : ‖f'‖ ≤ A := by
  have key (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ (A + δ) * ‖x - x₀‖ := by
    have ht : ∀ᶠ x in 𝓝 x₀, B * ‖x - x₀‖ < δ :=
      ((by fun_prop : Continuous fun x ↦ B * ‖x - x₀‖).tendsto' x₀ 0 (by simp)).eventually
        (gt_mem_nhds hδ)
    filter_upwards [h, ht] with x h ht
    linarith [mul_le_mul_of_nonneg_right ht.le (norm_nonneg (x - x₀))]
  refine le_of_forall_pos_le_add fun δ hδ ↦ hf.le_of_lip' ?_ (key δ hδ)
  -- a point other than `x₀` near `x₀` shows `0 ≤ A + δ`
  obtain ⟨x, hx, hne⟩ := (((key δ hδ).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {x₀}ᶜ ∈ 𝓝[≠] x₀)).exists
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) (norm_pos_iff.2 (sub_ne_zero.2 hne))
