module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import CoreLean.WilsonLoop.Proof.RecoveredStepFactor
public import CoreLean.WilsonLoop.Proof.RefineLift

/-!
# Decay of the remainder on dilations of a loop and its torus

## Main statements

* `Loop.tendsto_refine_pow_mul_exp_neg_cornerIsolation` proves decay for one term of the form
  `(A P + B |𝒦|) exp (-r r(C))` on simultaneous dilations.
* `LoopFunctional.isFlatOnDilations_of_bound` supplies the dilation hypothesis of
  `LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq` from an eventual factorisation
  and a finite sum of such bounds.

## Implementation notes

At a fixed step, use the units of the preceding step throughout. The local terms of
[WL] `eq:flat-remainder` and `eq:r-flat-remainder` then have rates `2 cᴛ_E` and
`cᴿ_E / (L M Rⱼ)`. In the latter bound the perimeter coefficient is divided by `L`
because `Pⱼ = Pⱼ₋₁ / L`. The corner count is unchanged. For the clearance terms multiply
the rate in the margin by the ratio of the initial margin to the initial corner isolation.
This ratio is constant under simultaneous dilation by `eq:torus-margin` and
`eq:lengths-at-step`. Thus each contribution can keep its own amplitude and rate.

## References

[WL] `eq:lengths-at-step`, `eq:torus-margin`, `eq:flat-remainder`, `prop:r-flat-part`,
`eq:r-flat-remainder` and the paragraph before `eq:recover-step`.
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- On dilating the loop and torus by `L ^ m`, a linear combination of the perimeter and
corner count times an exponential decaying in the corner isolation tends to zero. This is
the single-term estimate for [WL] `eq:flat-remainder` and `eq:r-flat-remainder` in the
argument before `eq:recover-step`. -/
theorem Loop.tendsto_refine_pow_mul_exp_neg_cornerIsolation {L p : ℕ} [NeZero L] [NeZero p]
    (C : Loop p) (hL : 2 ≤ L) (A B : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m ↦
      (A * (C.refine (L ^ m) (pow_pos (NeZero.pos L) m)).perimeter +
        B * (C.refine (L ^ m) (pow_pos (NeZero.pos L) m)).corners.length) *
        Real.exp (-(r * (C.refine (L ^ m) (pow_pos (NeZero.pos L) m)).cornerIsolation)))
      atTop (𝓝 0) := by
  have hx : Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1 < L from hL))
  have hb := mul_pos hr C.cornerIsolation_pos
  have hP := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hb).comp hx
  have hK := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ hb).comp hx
  have h := (hP.const_mul (A * C.perimeter)).add (hK.const_mul (B * C.corners.length))
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr fun m ↦ ?_
  simp only [Function.comp_apply, Real.rpow_one, Real.rpow_zero, one_mul,
    perimeter_refine, corners_refine, cornerIsolation_refine, Nat.cast_mul, Nat.cast_pow]
  rw [neg_mul, mul_assoc r, mul_comm C.cornerIsolation]
  ring

@[deprecated (since := "2027-01-01")]
alias Loop.tendsto_dilation_bound := Loop.tendsto_refine_pow_mul_exp_neg_cornerIsolation

namespace LoopFunctional

/-- The dilation input to [WL] `eq:recover-step` for a fixed loop. The eventual exponential
identity is assumed here (expected from `eq:exact-factorisation`, `thm:flat-part` and
`prop:r-flat-part`), as is the eventual bound by a finite sum with fixed coefficients and
positive rates (expected from `eq:flat-remainder` and `eq:r-flat-remainder`). -/
theorem isFlatOnDilations_of_bound {L p : ℕ} [NeZero L] [NeZero p] (hL : 2 ≤ L)
    (D E : LoopFunctional) (C : Loop p) (a : Fin 4 × Bool → ℂ)
    (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ)
    (heq : ∀ᶠ m in atTop, ∀ h : 0 < L ^ m,
      D (L ^ m * p) (C.refine (L ^ m) h) = Complex.exp
        (flatExponent a ζ (C.refine (L ^ m) h) + E (L ^ m * p) (C.refine (L ^ m) h)))
    {I : Type*} (s : Finset I) (A B r : I → ℝ) (hr : ∀ i ∈ s, 0 < r i)
    (hbound : ∀ᶠ m in atTop, ∀ h : 0 < L ^ m,
      ‖E (L ^ m * p) (C.refine (L ^ m) h)‖ ≤
        ∑ i ∈ s, (A i * (C.refine (L ^ m) h).perimeter +
          B i * (C.refine (L ^ m) h).corners.length) *
          Real.exp (-(r i * (C.refine (L ^ m) h).cornerIsolation))) :
    D.IsFlatOnDilations L p a ζ E C := by
  refine ⟨heq.mono fun m hm ↦ hm (pow_pos (NeZero.pos L) m), ?_⟩
  have hsum := tendsto_finsetSum s fun i hi ↦
    C.tendsto_refine_pow_mul_exp_neg_cornerIsolation hL (A i) (B i) (hr i hi)
  rw [Finset.sum_const_zero] at hsum
  exact squeeze_zero_norm' (hbound.mono fun m hm ↦ hm (pow_pos (NeZero.pos L) m)) hsum

end LoopFunctional

end CoreLean.WilsonLoop
