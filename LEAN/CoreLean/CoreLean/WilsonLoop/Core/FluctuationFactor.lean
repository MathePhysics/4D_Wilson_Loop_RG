module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.LargeValues
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The factor of a large fluctuation — a Gaussian bound with indicators of large values

A failed test of the outer field of a step gives its small factor through the Gaussian weight of
the outer variables of the component, which is bounded below by the form of
`lem:component-weight`(i): `re⟨A, 𝔨_𝒳 A⟩ ≥ ½ γ₀ Σ_b tr A(b)²`.  The Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6, `lem:fluctuation-factor`) bounds the Gaussian
integral restricted to the functions which are large on a set of `m` bonds by
`(8π/γ₀)^{d N_𝒳/2} e^{-γ₀ m t²/(8 N_G)}`.  Its proof uses of the form `𝔨_𝒳` only that it is real
on real functions and the lower bound (i); the statement here is for every real function of the
outer variables with this lower bound.  It is the bound of a Gaussian integral restricted to large
values in a Euclidean space (`integral_prod_indicator_mul_exp_neg_le`), with
`‖X‖ ≥ t ⇒ |X| ≥ t/√N` (`LieSpace.norm_val_le`).

## Main statements

* `CoreLean.GaugeGroup.LieSpace.integral_prod_indicator_mul_exp_neg_le`: `lem:fluctuation-factor`.

## Implementation notes

* The functions on the outer bonds with values in `𝔤` are `B → LieSpace hG` for a finite type `B`
  (the Core's `𝖡^{out}_𝒳`, `N_𝒳 = #B`), with the Lebesgue measure `volume` of the scalar product
  `⟨X, Y⟩ = Re tr X^* Y` of the normalised trace (`LieSpace`, `def:group`); the norm of
  `LieSpace hG` is `|X| = (tr X²)^{1/2}`, and `‖·‖` in the indicator is the operator norm.
* The quadratic form `⟨A, 𝔨_𝒳 A⟩` is an arbitrary real function `Q` of `A` with
  `Q(A) ≥ ½ γ₀ Σ_b |A(b)|²`.  The Core's form satisfies this at the real fields of the step by
  `lem:component-weight`(i), being real there (`def:component-weight`(v)).
* `t ≥ 0` in place of the Core's `t > 0`.
* `(8π/γ₀)^{d N_𝒳/2}` is written `√(8π/γ₀)^{d N_𝒳}`.

## References

* Core, `lem:fluctuation-factor`, `lem:component-weight`(i), `def:component-weight`, `def:group`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The factor of a large fluctuation** (Core, `lem:fluctuation-factor`): let `B` be a finite set
of bonds (the outer bonds `𝖡^{out}_𝒳` of a component, `N_𝒳 = #B`), `S ⊆ B` a set of `m` bonds,
`t ≥ 0`, and `Q` a real function of the functions `A : B → 𝔤` (the form `⟨A, 𝔨_𝒳 A⟩`) with
`Q(A) ≥ ½ γ₀ Σ_b |A(b)|²` (`lem:component-weight`(i)).  Then, with `d = dim 𝔤` and the Lebesgue
measure of the scalar product of the normalised trace,
`∫ ∏_{b ∈ S} 1[‖A(b)‖ ≥ t] e^{-Q(A)/2} dA ≤ (8π/γ₀)^{d N_𝒳/2} e^{-γ₀ m t²/(8N)}`. -/
theorem integral_prod_indicator_mul_exp_neg_le {B : Type*} [Fintype B] (S : Finset B)
    (Q : (B → LieSpace hG) → ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hQ : ∀ A, γ₀ / 2 * ∑ b, ‖A b‖ ^ 2 ≤ Q A) {t : ℝ} (ht : 0 ≤ t) :
    ∫ A : B → LieSpace hG,
        (∏ b ∈ S, Set.indicator {X : LieSpace hG | t ≤ ‖val X‖} 1 (A b)) *
          Real.exp (-(1 / 2) * Q A) ≤
      Real.sqrt (8 * Real.pi / γ₀) ^ (Module.finrank ℝ (LieSpace hG) * Fintype.card B) *
        Real.exp (-(γ₀ * #S * t ^ 2 / (8 * N))) := by
  -- `‖X‖ ≥ t` gives `|X| ≥ t/√N`, and `(t/√N)² = t²/N`
  have hT : ∀ X ∈ {X : LieSpace hG | t ≤ ‖val X‖}, t / Real.sqrt N ≤ ‖X‖ := fun X hX ↦ by
    rcases (Real.sqrt_nonneg (N : ℝ)).eq_or_lt with h | h
    · rw [← h, div_zero]
      exact norm_nonneg X
    · rw [div_le_iff₀ h, mul_comm]
      exact le_trans hX (norm_val_le X)
  have e : γ₀ * #S * (t / Real.sqrt N) ^ 2 / 8 = γ₀ * #S * t ^ 2 / (8 * N) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  simpa only [e] using
    _root_.integral_prod_indicator_mul_exp_neg_le S Q hγ₀ hQ (by positivity) hT

end GaugeGroup.LieSpace

end CoreLean
