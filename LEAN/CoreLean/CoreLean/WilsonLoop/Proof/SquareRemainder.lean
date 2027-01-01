module

public import CoreLean.WilsonLoop.Proof.RecoveredStepFactor
public import CoreLean.WilsonLoop.Proof.ReferenceGas
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.IteratedLimit

/-!
# The two limits of the remainder on the squares — [WL] `eq:recover-step`

The recovery of the step factor ([WL], the paragraph before `eq:recover-step`) compares the squares
of sides `(m + 1) d` and `m d` on a common large cover and lets `m` and the clearance tend to
infinity. Here these are two separate limits, first the clearance and then `m`. For the remainder
`E` of a square they have two different sources:

* **The inner limit exists** because the densities of the reference gases converge along the covers
  (`prop:torus-consistency`(ii)): the remainder is the sum of finitely many densities, the allocated
  logarithm of `eq:allocation`, minus the line and corner terms, which do not depend on the cover.
  The bounds `eq:flat-remainder` and `eq:r-flat-remainder` do not give this limit.
* **The outer limit is `0`** because of these bounds: at a fixed square the terms in the clearance
  vanish in the inner limit, without any uniformity in the square, and the rest is a linear
  function of the side times an exponential.

## Main statements

* `TorusGasSequence.Controlled.tendsto_sum_density_sub`: the sum of finitely many densities minus a
  constant converges along the tori.
* `TorusGasSequence.Controlled.exists_tendsto_of_eventually_eq`: the inner limit of a remainder
  which is given on the large covers by the densities of two controlled sequences, those of the
  ordinary clusters and of the clusters of the `𝐑`-operation.
* `tendsto_linear_mul_exp_neg`: `(U m + V) e^{-r m} → 0`.
* `LoopFunctional.exists_tendsto_squareValue`: the values of a loop functional on the squares tend
  along the covers to `exp (A + B + e_m)`, and `e_m → 0`.

## Implementation notes

The existence of the inner limit, the factorisation on the squares and the bound on the remainder
are hypotheses, all three for eventually every `m` only. For the word ratios of a run they are
expected from `prop:torus-consistency`(ii), from `eq:exact-factorisation` with `thm:flat-part` and
`prop:r-flat-part`, and from `eq:flat-remainder` and `eq:r-flat-remainder`.

## References

* [WL] `prop:torus-consistency`, `eq:allocation`, `eq:flat-remainder`, `eq:r-flat-remainder`, and
  the paragraph before `eq:recover-step`.
-/

@[expose] public section

open CoreLean Filter Topology Finset

namespace CoreLean.WilsonLoop

/-! ### The inner limit -/

namespace TorusGasSequence.Controlled

/-- **The allocated logarithm converges along the tori** ([WL] `prop:torus-consistency`(ii),
`eq:allocation`): for a controlled sequence of reference gases on a finite set of traversals, the
sum of the densities on `T_c` minus a constant `z` (the line and corner terms of `eq:flat-part`)
tends to the same expression for the limit gas. -/
theorem tendsto_sum_density_sub {K ι : Type*} [Fintype ι] {S : TorusGasSequence K ι} {ε : ℕ → ℝ}
    {C : ℝ} (h : S.Controlled ε 0 C) (z : ℂ) :
    Tendsto (fun c ↦ (∑ b, (S.torusGas c).density b) - z) atTop
      (𝓝 ((∑ b, S.limitGas.density b) - z)) :=
  (tendsto_finsetSum _ fun b _ ↦ h.consistent.tendsto_density
    (h.limitGas_rootBounded.summable_rootNorm le_rfl b)).sub_const z

/-- **The inner limit of the remainder on a fixed square** ([WL] `prop:torus-consistency`(ii),
`eq:allocation`, `prop:r-flat-part`): if on the large covers `E` is the sum of the densities of two
controlled sequences of reference gases, those of the ordinary clusters and those of the clusters
with a group made by the `𝐑`-operation, minus a constant, then `E` converges along the covers. The
sequences may start at a later cover `c₀`, the first in which the square fits. -/
theorem exists_tendsto_of_eventually_eq {K K' ι ι' : Type*} [Fintype ι] [Fintype ι']
    {S : TorusGasSequence K ι} {S' : TorusGasSequence K' ι'} {ε ε' : ℕ → ℝ} {C C' : ℝ}
    (h : S.Controlled ε 0 C) (h' : S'.Controlled ε' 0 C') (z : ℂ) {E : ℕ → ℂ} (c₀ : ℕ)
    (hE : ∀ᶠ c in atTop, E (c + c₀) =
      ∑ b, (S.torusGas c).density b + ∑ b, (S'.torusGas c).density b - z) :
    ∃ w, Tendsto E atTop (𝓝 w) := by
  refine ⟨_, (tendsto_add_atTop_iff_nat c₀).1 (Tendsto.congr' ?_
    ((h.tendsto_sum_density_sub 0).add (h'.tendsto_sum_density_sub z)))⟩
  filter_upwards [hE] with c hc
  rw [hc]
  ring

end TorusGasSequence.Controlled

/-! ### The outer limit -/

/-- A linear function of `m` times `e^{-r m}`, `r > 0`, tends to `0`: the decay in the side of the
square of the bounds `eq:flat-remainder` and `eq:r-flat-remainder` of [WL]. -/
theorem tendsto_linear_mul_exp_neg {r : ℝ} (hr : 0 < r) (U V : ℝ) :
    Tendsto (fun m : ℕ ↦ (U * (m : ℝ) + V) * Real.exp (-(r * m))) atTop (𝓝 0) := by
  have hpow (s : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s r hr).comp
    tendsto_natCast_atTop_atTop
  have hlin := ((hpow 1).const_mul U).add ((hpow 0).const_mul V)
  rw [mul_zero, mul_zero, add_zero] at hlin
  refine hlin.congr fun m ↦ ?_
  simp only [Function.comp_apply, Real.rpow_one, Real.rpow_zero, neg_mul]
  ring

/-- **The two limits on the squares** ([WL], the paragraph before `eq:recover-step`): let the
values of `D` on the squares of sides `(m + 1) d` on the covers `L^c T` be
`exp ((m + 1) d A + B + E_m(c))` for large `c`. Assume that each remainder `E_m` converges along the
covers (expected from `prop:torus-consistency`(ii)) and that
`|E_m(c)| ≤ (U m + V) e^{-r m} + t_m(c)` with `t_m(c) → 0` in `c`, not uniformly in `m` (expected
from `eq:flat-remainder` and `eq:r-flat-remainder`). Then these values tend along the covers to
`exp ((m + 1) d A + B + e_m)` for large `m`, and `e_m → 0`. In [WL], `A = S_μ + S_ν` and `B` is the
sum of the four corner coefficients (`LoopFunctional.flatExponent_square`). -/
theorem LoopFunctional.exists_tendsto_squareValue
    (D : LoopFunctional) (L d p : ℕ) (μ ν : Fin 4) (A B : ℂ)
    (E : ℕ → ℕ → ℂ) {r : ℝ} (hr : 0 < r) (U V : ℝ)
    (hlim : ∀ᶠ m in atTop, ∃ z, Tendsto (E m) atTop (𝓝 z))
    (heq : ∀ᶠ m in atTop, ∀ᶠ c in atTop, D.squareValue μ ν ((m + 1) * d) (L ^ c * p) =
      Complex.exp (↑((m + 1) * d) * A + B + E m c))
    (hbound : ∀ᶠ m in atTop, ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ c in atTop, ‖E m c‖ ≤ (U * (m : ℝ) + V) * Real.exp (-(r * m)) + t c) :
    ∃ e : ℕ → ℂ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, Tendsto (fun c : ℕ ↦ D.squareValue μ ν ((m + 1) * d) (L ^ c * p))
        atTop (𝓝 (Complex.exp (↑((m + 1) * d) * A + B + e m))) := by
  obtain ⟨e, he, hE⟩ :=
    (tendsto_linear_mul_exp_neg hr U V).exists_tendsto_zero_of_norm_le_add hlim hbound
  refine ⟨e, he, ?_⟩
  filter_upwards [hE, heq] with m hm hD
  exact ((Complex.continuous_exp.tendsto _).comp (hm.const_add _)).congr'
    (hD.mono fun _ hc ↦ hc.symm)

end CoreLean.WilsonLoop
