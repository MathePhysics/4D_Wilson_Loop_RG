/-
`lem:global-holder` of BALABAN_CORE.tex, the remaining steps of the proof:

* `transport_correction`: the norm formed with the transports of the gauge field exceeds the one formed with those of `𝐔`
  by at most `16Lα₁‖ζλ‖_∞ ≤ ‖λ‖_∞` (`lem:holder-transports`(iii), `α₁ ≤ 1/(32L)`), which turns `2C_ζ + 1` into `2C_ζ + 2`;
* `neighbour_weight`, `neighbour_scale` (`eq:neighbour-weights`): `ϖ(y) ≤ e^{δ₀L⁴}ϖ(y'')` for `d(y, y'') ≤ 8L` and a weight
  of the rate `δ₀/8`, and `a_{j''}^σ ≤ L^{2|σ|}a_j^σ` for `|j - j''| ≤ 2`;
* `telescope_transport` (the second bound of `eq:global-holder-first`, "the difference of the transported values of `f` at
  two sites of `Δ̃(y)` is at most twice their distance times the supremum of `∇f`, by summation along the path"): along a
  path of `n` steps whose partial transports change the norm by at most `2`, the transported difference is at most `2n`
  times the largest difference of one step;
* `holder_first_constant`: the Hölder part of the first bound of `eq:global-holder-first`, at most `96` terms, each with
  `L²(C_ζ + 1)L⁴cB₀(β)` and the conversion `L^{10}e^{δ₀L⁴} = E_L`, is at most `E_L2⁷L⁶(C_ζ + 1)cB₀(β)`;
* `dir_holder_constants`: the forms on `T^{(0)}` add `2e^{δ₀}B_g` to `eq:global-holder` and
  `2E_L(2e^{δ₀}B_g + 2e^{δ₀}B_g) = 8e^{δ₀}E_LB_g` to the first bound of `eq:global-holder-first`.
-/
module

public import CoreLean.GlobalHolder

@[expose] public section

open Real

noncomputable section

namespace CoreLean
namespace GlobalHolder

/-- **The correction of the transports**: `(2C_ζ + 1)(S + H) + 16Lα₁S ≤ (2C_ζ + 2)(S + H)` for `α₁ ≤ 1/(32L)`. -/
theorem transport_correction {Cζ S H L α₁ : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H) (hL : 0 < L) (hα : α₁ ≤ 1 / (32 * L))
    (hα0 : 0 ≤ α₁) : (2 * Cζ + 1) * (S + H) + 16 * L * α₁ * S ≤ (2 * Cζ + 2) * (S + H) := by
  have h1 : 16 * L * α₁ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hα (by positivity : (0 : ℝ) ≤ 16 * L)
    rw [show 16 * L * (1 / (32 * L)) = 1 / 2 by field_simp; ring] at this
    linarith [mul_assoc 16 L α₁]
  nlinarith

/-- **The weights at neighbouring points**: `ϖ(y) ≤ e^{δ₀L⁴}ϖ(y'')`. -/
theorem neighbour_weight {ϖy ϖy'' δ₀ d L : ℝ} (hδ : 0 ≤ δ₀) (hL : 1 ≤ L) (hd : d ≤ 8 * L) (hϖ : 0 ≤ ϖy'')
    (hw : ϖy ≤ exp (δ₀ / 8 * d) * ϖy'') : ϖy ≤ exp (δ₀ * L ^ 4) * ϖy'' := by
  refine hw.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hϖ)
  have : L ≤ L ^ 4 := by nlinarith [pow_le_pow_right₀ hL (show 1 ≤ 4 by norm_num), pow_one L]
  nlinarith

/-- **The spacings at neighbouring points**: `a_{j''}^σ ≤ L^{2|σ|}a_j^σ` for `a_i = Lⁱη`, `|j - j''| ≤ 2`. -/
theorem neighbour_scale {L η σ : ℝ} (hL : 1 ≤ L) (hη : 0 < η) {j j'' : ℕ} (hj : |(j : ℝ) - j''| ≤ 2) :
    ((L : ℝ) ^ j'' * η) ^ σ ≤ L ^ (2 * |σ|) * (L ^ j * η) ^ σ := by
  have hL0 : 0 < L := by linarith
  have e : ∀ i : ℕ, ((L : ℝ) ^ i * η) ^ σ = L ^ ((i : ℝ) * σ) * η ^ σ := fun i => by
    rw [mul_rpow (by positivity) hη.le, ← rpow_natCast, ← rpow_mul hL0.le]
  rw [e, e, ← mul_assoc, ← rpow_add hL0]
  refine mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hL ?_) (by positivity)
  have h1 : ((j'' : ℝ) - j) * σ ≤ |(j : ℝ) - j''| * |σ| := by
    calc ((j'' : ℝ) - j) * σ ≤ |((j'' : ℝ) - j) * σ| := le_abs_self _
      _ = |(j : ℝ) - j''| * |σ| := by rw [abs_mul, abs_sub_comm]
  have h2 : |(j : ℝ) - j''| * |σ| ≤ 2 * |σ| := mul_le_mul_of_nonneg_right hj (abs_nonneg _)
  linarith

/-- **The summation along a path**: `‖T_n u_n - u_0‖ ≤ 2ns` when `T_{k+1} = T_kt_k`, `T_0 = I`, `‖T_kw‖ ≤ 2‖w‖`, and
`‖t_ku_{k+1} - u_k‖ ≤ s` for `k < n`. -/
theorem telescope_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T t : ℕ → E →L[ℝ] E)
    (hT0 : T 0 = 1) (hTs : ∀ k, T (k + 1) = T k * t k) (hTb : ∀ k w, ‖T k w‖ ≤ 2 * ‖w‖) (u : ℕ → E) {s : ℝ}
    (n : ℕ) (hs : ∀ k < n, ‖t k (u (k + 1)) - u k‖ ≤ s) : ‖T n (u n) - u 0‖ ≤ 2 * n * s := by
  induction n with
  | zero => simp [hT0]
  | succ n ih =>
    have h1 : ‖T (n + 1) (u (n + 1)) - T n (u n)‖ ≤ 2 * s := by
      rw [hTs, ContinuousLinearMap.mul_apply, ← map_sub]
      exact (hTb n _).trans (by linarith [hs n (Nat.lt_succ_self n)])
    have h2 := ih fun k hk => hs k (Nat.lt_succ_of_lt hk)
    calc ‖T (n + 1) (u (n + 1)) - u 0‖ ≤ ‖T (n + 1) (u (n + 1)) - T n (u n)‖ + ‖T n (u n) - u 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * s + 2 * n * s := add_le_add h1 h2
      _ = 2 * ((n + 1 : ℕ) : ℝ) * s := by push_cast; ring

/-- **The constant of the Hölder part of the first bound of `eq:global-holder-first`.** -/
theorem holder_first_constant {L Cζ c B δ₀ : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ Cζ) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    96 * (L ^ 2 * ((Cζ + 1) * L ^ 4 * c * B)) * (L ^ 10 * exp (δ₀ * L ^ 4)) ≤
      L ^ 10 * exp (δ₀ * L ^ 4) * (2 ^ 7 * L ^ 6 * (Cζ + 1) * c * B) := by
  have hX : 0 ≤ L ^ 6 * (Cζ + 1) * c * B * (L ^ 10 * exp (δ₀ * L ^ 4)) := by positivity
  have e1 : 96 * (L ^ 2 * ((Cζ + 1) * L ^ 4 * c * B)) * (L ^ 10 * exp (δ₀ * L ^ 4)) =
      96 * (L ^ 6 * (Cζ + 1) * c * B * (L ^ 10 * exp (δ₀ * L ^ 4))) := by ring
  have e2 : L ^ 10 * exp (δ₀ * L ^ 4) * (2 ^ 7 * L ^ 6 * (Cζ + 1) * c * B) =
      128 * (L ^ 6 * (Cζ + 1) * c * B * (L ^ 10 * exp (δ₀ * L ^ 4))) := by ring
  rw [e1, e2]
  linarith

/-- **The terms which `b_μ` adds**: `2e^{δ₀}B_g` to `eq:global-holder`, and through the second bound of
`eq:global-holder-first`, `2E_L(2e^{δ₀}B_g + 2e^{δ₀}B_g) = 8e^{δ₀}E_LB_g` to the first. -/
theorem dir_holder_constants {Bg EL δ₀ M v w₁ w₂ : ℝ} (hM : 0 ≤ M)
    (hv : v ≤ 2 * exp δ₀ * Bg * M) (hw₁ : w₁ ≤ 2 * exp δ₀ * Bg * M) (hw₂ : w₂ ≤ 2 * exp δ₀ * Bg * M) (hEL : 0 ≤ EL) :
    v ≤ 2 * exp δ₀ * Bg * M ∧ 2 * EL * (w₁ + w₂) ≤ 8 * exp δ₀ * EL * Bg * M := by
  refine ⟨hv, ?_⟩
  have := mul_le_mul_of_nonneg_left (add_le_add hw₁ hw₂) (by positivity : (0 : ℝ) ≤ 2 * EL)
  nlinarith

end GlobalHolder
end CoreLean

end
