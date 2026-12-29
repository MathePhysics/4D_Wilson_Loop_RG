module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeBounds

/-!
# Operator-norm bounds of the symbols at `U = 1`

Supplement `S-prop:bare-polarisation`, Step 2: "The symbols satisfy `|D₀| ≤ a`, `s ≥ (4/π²) a²`,
`h₀ = s` on coclosed `1`-forms", `a = d(ℓ)` the distance of the momentum to `2π ℤ⁴`.  This file
gives these bounds in operator norm, for the symbols at `U = 1` of `D`, `Dᵀ`, `𝐇` and of the
projection `Π_D` onto the gradients, as `Asymptotics.IsBigO` along every filter, the form in which
the degrees of the terms of the one-loop integrands are counted (`Core/MomentumMonomial.lean`).

## Main statements

* `norm_toContinuousLinearMap_forwardDifferenceSymbol_le`: `‖f(p)‖ ≤ d(p)`;
  `norm_toContinuousLinearMap_backwardDifferenceSymbol_le`: `‖f(p)^*‖ ≤ 4 d(p)`.
* `isBigO_forwardDifferenceSymbol`, `isBigO_backwardDifferenceSymbol`: `f`, `f^* = O(d)`;
  `isBigO_hessianSymbol`: `𝐇₀ = O(d²)`; `isBigO_gradientProjSymbol`,
  `isBigO_one_sub_gradientProjSymbol`: `Π_D`, `1 - Π_D = O(1)`.

## Implementation notes

The fields `𝔤^c` carry the `L²` operator norm of the matrices (`Matrix.Norms.L2Operator`), the
functions on the cells the sup norm, and the symbols the operator norm.  `Π_D` is not an
orthogonal projection for these norms; it is bounded, `f s⁻¹ f^* = O(d d⁻² d)`.
-/

@[expose] public section

open Asymptotics Filter CoreLean.MomentumSymbols
open scoped Matrix.Norms.L2Operator Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The differences -/

/-- **The symbol of `D(1)` is at most the distance to the lattice** (Supplement
`S-prop:bare-polarisation`, Step 2: `|D₀| ≤ a`): `‖f(p)‖ ≤ d(p)` in operator norm, as each
component `e^{ip_μ} - 1` is (`norm_exp_I_mul_sub_one_le_momentumDist`). -/
theorem norm_toContinuousLinearMap_forwardDifferenceSymbol_le (p : EuclideanSpace ℝ (Fin 4)) :
    ‖LinearMap.toContinuousLinearMap (forwardDifferenceSymbol hG p)‖ ≤ momentumDist p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (momentumDist_nonneg p) fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap']
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (momentumDist_nonneg p) (norm_nonneg v))).2
    fun b ↦ ?_
  rw [forwardDifferenceSymbol_apply, norm_smul]
  exact mul_le_mul (norm_exp_I_mul_sub_one_le_momentumDist p b.1) (norm_le_pi_norm v ())
    (norm_nonneg _) (momentumDist_nonneg p)

/-- **The symbol of `D(1)ᵀ` is at most four times the distance to the lattice**:
`‖f(p)^*‖ ≤ 4 d(p)` in operator norm, the sup norm on the four components of the bonds. -/
theorem norm_toContinuousLinearMap_backwardDifferenceSymbol_le (p : EuclideanSpace ℝ (Fin 4)) :
    ‖LinearMap.toContinuousLinearMap (backwardDifferenceSymbol hG p)‖ ≤ 4 * momentumDist p := by
  have h₀ := momentumDist_nonneg p
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap']
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u ↦ ?_
  rw [backwardDifferenceSymbol_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ, ‖star (Complex.exp (Complex.I * p μ) - 1) • A (μ, ())‖
      ≤ ∑ _μ : Fin 4, momentumDist p * ‖A‖ := Finset.sum_le_sum fun μ _ ↦ by
        rw [norm_smul, norm_star]
        exact mul_le_mul (norm_exp_I_mul_sub_one_le_momentumDist p μ) (norm_le_pi_norm A _)
          (norm_nonneg _) (momentumDist_nonneg p)
    _ = 4 * momentumDist p * ‖A‖ := by simp [mul_assoc]

section IsBigO

variable {α : Type*} (l : Filter α) (q : α → EuclideanSpace ℝ (Fin 4))

/-- `f = O(d)`, along every filter. -/
theorem isBigO_forwardDifferenceSymbol :
    (fun y ↦ LinearMap.toContinuousLinearMap (forwardDifferenceSymbol hG (q y))) =O[l]
      fun y ↦ momentumDist (q y) :=
  IsBigO.of_bound 1 <| Eventually.of_forall fun y ↦ by
    rw [one_mul, Real.norm_of_nonneg (momentumDist_nonneg _)]
    exact norm_toContinuousLinearMap_forwardDifferenceSymbol_le hG _

/-- `f^* = O(d)`, along every filter. -/
theorem isBigO_backwardDifferenceSymbol :
    (fun y ↦ LinearMap.toContinuousLinearMap (backwardDifferenceSymbol hG (q y))) =O[l]
      fun y ↦ momentumDist (q y) :=
  IsBigO.of_bound 4 <| Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (momentumDist_nonneg _)]
    exact norm_toContinuousLinearMap_backwardDifferenceSymbol_le hG _

/-- The powers `d(q)^a d(q)^b` are `O(d(q)^{a + b})`. -/
private theorem isBigO_momentumDist_rpow_mul (a b : ℝ) :
    (fun y ↦ momentumDist (q y) ^ a * momentumDist (q y) ^ b) =O[l]
      fun y ↦ momentumDist (q y) ^ (a + b) :=
  isBigO_rpow_mul_rpow (fun _ ↦ momentumDist_nonneg _) a b

/-- **`𝐇₀ = O(d²)`**: `𝐇₀ = s · 1 - f f^*` (`hessianSymbol_add_forwardDifferenceSymbol_comp`) with
`s ≤ d²` (`Del0_ofLp_le_momentumDist_sq`). -/
theorem isBigO_hessianSymbol :
    (fun y ↦ LinearMap.toContinuousLinearMap (hessianSymbol hG (q y))) =O[l]
      fun y ↦ momentumDist (q y) ^ (2 : ℝ) := by
  have hs : (fun y ↦ LinearMap.toContinuousLinearMap
      ((Del0 (q y).ofLp : ℂ) • (1 : Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)))) =O[l]
      fun y ↦ momentumDist (q y) ^ (2 : ℝ) :=
    IsBigO.of_bound 1 <| Eventually.of_forall fun y ↦ by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _),
        Real.rpow_two]
      refine (LinearMap.norm_toContinuousLinearMap_smul_one_le _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Del0_nonneg _)]
      exact Del0_ofLp_le_momentumDist_sq _
  have hff := ((isBigO_forwardDifferenceSymbol hG l q).toContinuousLinearMap_comp
    (isBigO_backwardDifferenceSymbol hG l q)).trans (by
      simpa only [Real.rpow_one, one_add_one_eq_two] using
        isBigO_momentumDist_rpow_mul l q 1 1)
  refine (hs.sub hff).congr_left fun y ↦ ?_
  rw [← map_sub, ← eq_sub_of_add_eq (hessianSymbol_add_forwardDifferenceSymbol_comp hG (q y))]

/-- **`Π_D = O(1)`**: `Π_D = f s⁻¹ f^*` is `O(d d⁻² d)`. -/
theorem isBigO_gradientProjSymbol :
    (fun y ↦ LinearMap.toContinuousLinearMap (gradientProjSymbol hG (q y))) =O[l]
      fun _ ↦ (1 : ℝ) := by
  have h := ((isBigO_forwardDifferenceSymbol hG l q).toContinuousLinearMap_comp
    ((isBigO_toContinuousLinearMap_inv_Del0_smul_one l q).toContinuousLinearMap_comp
      (isBigO_backwardDifferenceSymbol hG l q)))
  refine h.trans ?_
  have h₁ := (isBigO_momentumDist_rpow_mul l q (-2) 1).trans (by norm_num [isBigO_refl] :
    (fun y ↦ momentumDist (q y) ^ ((-2 : ℝ) + 1)) =O[l] fun y ↦ momentumDist (q y) ^ (-1 : ℝ))
  have h₂ := (isBigO_refl (fun y ↦ momentumDist (q y) ^ (1 : ℝ)) l).mul h₁ |>.trans
    (isBigO_momentumDist_rpow_mul l q 1 (-1))
  simpa only [Real.rpow_one, add_neg_cancel, Real.rpow_zero] using h₂

/-- **`1 - Π_D = O(1)`**: the projection onto the coclosed forms is bounded
(`isBigO_gradientProjSymbol`). -/
theorem isBigO_one_sub_gradientProjSymbol :
    (fun y ↦ LinearMap.toContinuousLinearMap (1 - gradientProjSymbol hG (q y))) =O[l]
      fun _ ↦ (1 : ℝ) := by
  simpa only [map_sub] using
    (isBigO_const_const (LinearMap.toContinuousLinearMap
      (1 : Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))) one_ne_zero l).sub
      (isBigO_gradientProjSymbol hG l q)

end IsBigO

end CoreLean.WilsonLoop
