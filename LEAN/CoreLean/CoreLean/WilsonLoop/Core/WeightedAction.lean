module

public import CoreLean.DA3
public import CoreLean.DA4

/-!
# The action with a weight on a set at a moved configuration

Core (`BALABAN_CORE.tex`) `lem:weighted-action`: the derivative `𝖣^w(t)` at `τ = 0` of the action of
`e^{i a₀ (t + τ ζ) 𝓗} 𝐔` with the plaquettes based at the sites of a set `Q` weighted by `w`
(`DirectAction.Da` with the weight `w` on `Q`).  Its holomorphy in `t`, `𝐔`, and `𝓗` is
`DirectAction.analyticOnNhd_Da`, its invariance `DirectAction.Da_gauge`; this file has the bound.

* `weighted_action_bound`: `eq:weighted-action`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Metric

noncomputable section

namespace CoreLean.WilsonLoop

open MovedPlaquette LatticePaths RegularAverages DirectAction

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`lem:weighted-action`** (`eq:weighted-action`): let `Q` be a set of `N_Q` sites and `w` a weight
which vanishes off `Q`, with `|w| ≤ w₀`.  If the plaquettes based in `Q` are at most `α (a₀/a)²`, with
`√N α ≤ 1/512`, and `a ‖𝓗‖, a² ‖∇_𝐔 𝓗‖ ≤ h` at their bonds, and `ζ` has values in `[0, 1]` and
differences of at most `c_ζ / a`, then with `ρ = (2 + c_ζ) h ≤ 1/512`
`|𝖣^w(t)| ≤ 180 N_Q (a₀/a)⁴ w₀ ρ (√N α + 10 ρ)` for `|t| ≤ 1`. -/
theorem weighted_action_bound (hN : 1 ≤ N) (Q : Finset (Site n)) {w : Site n → ℝ} {w₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw : ∀ x ∈ Q, |w x| ≤ w₀) (hwQ : ∀ x ∉ Q, w x = 0) (U : Config N n)
    (H : Form1 N n) (ζ : Site n → ℝ) {η a h c α : ℝ} (hη : 0 < η) (ha : η ≤ a) (hh : 0 ≤ h)
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512) (hρ : (2 + c) * h ≤ 1 / 512)
    (hAd : ∀ x ∈ Q, ∀ μ, ∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ x ∈ Q, ∀ μ ν, μ ≠ ν → hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2)
    (hH : ∀ x ∈ Q, ∀ μ, a * ‖H μ x‖ ≤ h)
    (hH' : ∀ x ∈ Q, ∀ μ ν, μ ≠ ν → a * ‖H ν (x + unit n μ)‖ ≤ h)
    (hD : ∀ x ∈ Q, ∀ μ ν, μ ≠ ν → a ^ 2 * ‖Dcov U H η μ ν x‖ ≤ h) (hζ : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hdζ : ∀ x ∈ Q, ∀ μ, |ζ (x + unit n μ) - ζ x| ≤ c * η / a) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖Da η w U H ζ t‖ ≤ 180 * Q.card * (η / a) ^ 4 * w₀ * ((2 + c) * h) *
      (Real.sqrt N * α + 10 * ((2 + c) * h)) := by
  classical
  set ρ := (2 + c) * h with hρdef
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  have hρ0 : 0 ≤ ρ := by positivity
  set M : ℝ := 21 * ρ * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4 with hMdef
  have hM0 : 0 ≤ M := by positivity
  -- the derivative of the term of one plaquette, by Cauchy's estimate on the unit disc
  have hterm : ∀ x ∈ Q, ∀ μ ν, μ ≠ ν →
      ‖deriv (fun τ : ℂ ↦ actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0‖ ≤ M := by
    intro x hx μ ν hne
    have hfd : Differentiable ℂ fun τ : ℂ ↦ actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x -
        actionTerm (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x :=
      fun τ ↦ (differentiableAt_term U H ζ t η μ ν x τ).sub_const _
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) (C := M) one_pos
      hfd.diffContOnCl fun τ hτ ↦
        plaquette_disc_bound hN U H ζ hη ha hh hc hα hsm hρ μ ν x (hAd x hx μ) (hAd x hx ν)
          (hP x hx μ ν hne) (hH x hx μ) (hH' x hx μ ν hne) (hH' x hx ν μ hne.symm) (hH x hx ν)
          (hD x hx μ ν hne) (hD x hx ν μ hne.symm) (hζ _) (hζ _) (hζ _) (hdζ x hx μ) (hdζ x hx ν) ht
          (mem_sphere_zero_iff_norm.1 hτ).le
    rw [deriv_sub_const] at hC
    simpa using hC
  -- the terms of one site
  have hsite : ∀ x, ‖∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (w x : ℂ) *
      deriv (fun τ : ℂ ↦ actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 else 0‖ ≤
      if x ∈ Q then w₀ * (6 * M) else 0 := by
    intro x
    split_ifs with hx
    · calc _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, ‖if μ < ν then (w x : ℂ) *
            deriv (fun τ : ℂ ↦ actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) 0 else 0‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then w₀ * M else 0 := by
            refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
            split_ifs with hl
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hw x hx) (hterm x hx μ ν hl.ne) (norm_nonneg _) hw₀
            · rw [norm_zero]
        _ = w₀ * (6 * M) := by simp [Fin.sum_univ_four]; ring
    · simp [hwQ x hx]
  rw [Da, (hasDerivAt_actionW_term _ U H ζ t η).deriv]
  have hfin : 0 ≤ Q.card * (η / a) ^ 4 * w₀ * ρ * (Real.sqrt N * α + 10 * ρ) := by positivity
  calc _ ≤ ∑ x : Site n, if x ∈ Q then w₀ * (6 * M) else 0 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hsite x)
    _ = Q.card * (w₀ * (6 * M)) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = 126 * (Q.card * (η / a) ^ 4 * w₀ * ρ * (Real.sqrt N * α + 10 * ρ)) := by rw [hMdef]; ring
    _ ≤ 180 * (Q.card * (η / a) ^ 4 * w₀ * ρ * (Real.sqrt N * α + 10 * ρ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hfin
    _ = _ := by ring

end CoreLean.WilsonLoop

end
