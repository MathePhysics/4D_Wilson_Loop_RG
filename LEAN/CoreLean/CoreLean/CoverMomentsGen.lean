module

public import CoreLean.CoverMoments

@[expose] public section

/-! # The moments of degree at most two on a covering lattice

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:action-coefficient`, "The moments on the torus": "Let `p` be a monomial
of degree at most two. For `n ∈ F_ℓ` and `n' ∈ ℤ⁴ \ {0}` we have `|n + ℓn'|_∞ ⩾ ½ℓ ⩾ |n|_∞` … and
`|p(n)| ⩽ 1 + |n|_∞²`."

The comparison of `moment_cover` for a weight `g` on `ℤ⁴` with `|g(z)| ⩽ (1 + D)²` where `|z_σ| ⩽ D` (the monomials of
degree at most two, `1`, `z_κ`, `z_κz_λ`): for `Π(x) = Σ_{py' = x}Π'(y')` and `|Π'(y')| ⩽ Ce^{−δ|y'|_∞}`,
`|Σ_xΠ(x)g(n(x)) − Σ_{y'}Π'(y')g(n(y'))| ⩽ 4C(1 + (8/δ)²e^{−2})(2/(1 − e^{−δ/16}))⁴e^{−δn/4}` (`moment_cover_gen`): a
term vanishes unless some coordinate has `2|n_σ(y')| ⩾ n`, and then `|g(n(py')) − g(n(y'))| ⩽ 2(1 + D)²` with
`D = |y'|_∞ ⩾ n/2`.
* `moment_cover_gen`. -/

open Real Finset

noncomputable section

namespace CoreLean
namespace Cover

open Blocks RetainedVariational Polarisation

variable {n n' : ℕ} [NeZero n] [NeZero n']

open Classical in
/-- **The moments of degree at most two on a covering lattice** (see the module documentation). -/
theorem moment_cover_gen (hd : n ∣ n') (Pi : Site n → ℂ) (Pi' : Site n' → ℂ)
    (hk : ∀ x, Pi x = ∑ y' ∈ univ.filter (fun y' => criticalRegularPeriodReduction hd y' = x), Pi' y')
    {C δ : ℝ} (hδ : 0 < δ) (hdec : ∀ y', ‖Pi' y'‖ ≤ C * Real.exp (-(δ * dinf 0 y')))
    (g : (Fin 4 → ℤ) → ℂ) (hg : ∀ (z : Fin 4 → ℤ) (D : ℝ), (∀ σ, |(z σ : ℝ)| ≤ D) → ‖g z‖ ≤ (1 + D) ^ 2) :
    ‖∑ x, Pi x * g (nc x) - ∑ y', Pi' y' * g (nc y')‖ ≤
      4 * C * (1 + (8 / δ) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(δ / 4 / 4)))) ^ 4 *
        Real.exp (-(δ * n / 4)) := by
  set red := criticalRegularPeriodReduction hd
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hdec 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  -- the moment of `Π` as a sum over `(ℤ/n')⁴`
  have e : ∑ x, Pi x * g (nc x) = ∑ y', Pi' y' * g (nc (red y')) := by
    simp_rw [hk, Finset.sum_mul]
    rw [← Finset.sum_fiberwise (s := univ) (g := red) (f := fun y' => Pi' y' * g (nc (red y')))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y' hy' => ?_
    rw [(Finset.mem_filter.1 hy').2]
  have e2 : ∑ x, Pi x * g (nc x) - ∑ y', Pi' y' * g (nc y') = ∑ y', Pi' y' * (g (nc (red y')) - g (nc y')) := by
    rw [e, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y' _ => by ring
  set K₂ := 1 + (8 / δ) ^ 2 * Real.exp (-2) with hK₂
  have hterm : ∀ y' : Site n', ‖Pi' y' * (g (nc (red y')) - g (nc y'))‖ ≤
      4 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * dinf 0 y')) := fun y' => by
    set D := (dinf 0 y' : ℝ) with hD
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hR0 : 0 ≤ 4 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * D)) := by positivity
    by_cases h : ∀ σ, 2 * |nc y' σ| < n
    · have : nc (red y') = nc y' := funext fun σ => nc_red_eq hd y' σ (h σ)
      rw [this, sub_self, mul_zero, norm_zero]; exact hR0
    -- some coordinate is at least `n/2`
    push Not at h
    obtain ⟨σ, hσ⟩ := h
    have hnD : (n : ℝ) ≤ 2 * D := by
      have : (n : ℝ) ≤ 2 * |(nc y' σ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hσ
      have := abs_nc_le_dinf y' σ
      linarith
    have hg1 : ‖g (nc (red y'))‖ ≤ (1 + D) ^ 2 :=
      hg _ D fun τ => (abs_nc_red_le hd y' τ).trans (abs_nc_le_dinf y' τ)
    have hg2 : ‖g (nc y')‖ ≤ (1 + D) ^ 2 := hg _ D fun τ => abs_nc_le_dinf y' τ
    have hdiff : ‖g (nc (red y')) - g (nc y')‖ ≤ 2 * (1 + D) ^ 2 := (norm_sub_le _ _).trans (by linarith)
    have hP := hdec y'
    -- `(1 + D)²e^{−δD/4} ⩽ 2K₂`
    have hpoly := sq_mul_exp_neg_le (a := δ / 4) (by positivity) hD0
    rw [show 2 / (δ / 4) = 8 / δ by field_simp; ring] at hpoly
    have hE1 : Real.exp (-(δ / 4 * D)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hpoly2 : (1 + D) ^ 2 * Real.exp (-(δ / 4 * D)) ≤ 2 * K₂ := by
      have h1 : (1 + D) ^ 2 ≤ 2 * (1 + D ^ 2) := by nlinarith [sq_nonneg (1 - D)]
      have h2 : (1 + D ^ 2) * Real.exp (-(δ / 4 * D)) ≤ K₂ := by
        rw [hK₂, add_mul, one_mul]; linarith
      calc (1 + D) ^ 2 * Real.exp (-(δ / 4 * D)) ≤ 2 * (1 + D ^ 2) * Real.exp (-(δ / 4 * D)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 * ((1 + D ^ 2) * Real.exp (-(δ / 4 * D))) := by ring
        _ ≤ 2 * K₂ := by linarith
    have hsplit : Real.exp (-(δ * D)) =
        Real.exp (-(δ / 4 * D)) * Real.exp (-(δ * D / 2)) * Real.exp (-(δ / 4 * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hhalf : Real.exp (-(δ * D / 2)) ≤ Real.exp (-(δ * n / 4)) := Real.exp_le_exp.2 (by nlinarith)
    calc ‖Pi' y' * (g (nc (red y')) - g (nc y'))‖ = ‖Pi' y'‖ * ‖g (nc (red y')) - g (nc y')‖ := norm_mul _ _
      _ ≤ C * Real.exp (-(δ * D)) * (2 * (1 + D) ^ 2) :=
          mul_le_mul hP hdiff (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = 2 * C * ((1 + D) ^ 2 * Real.exp (-(δ / 4 * D))) * Real.exp (-(δ * D / 2)) *
            Real.exp (-(δ / 4 * D)) := by rw [hsplit]; ring
      _ ≤ 2 * C * (2 * K₂) * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * D)) := by gcongr
      _ = 4 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * D)) := by ring
  have hgeo := sum_exp_dinf_le (0 : Site n') (t := δ / 4) (by positivity)
  rw [e2]
  calc ‖∑ y', Pi' y' * (g (nc (red y')) - g (nc y'))‖ ≤ ∑ y', ‖Pi' y' * (g (nc (red y')) - g (nc y'))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ y' : Site n', 4 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * dinf 0 y')) :=
        Finset.sum_le_sum fun y' _ => hterm y'
    _ = 4 * C * K₂ * Real.exp (-(δ * n / 4)) * ∑ y' : Site n', Real.exp (-(δ / 4 * dinf 0 y')) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * C * K₂ * Real.exp (-(δ * n / 4)) * (2 / (1 - Real.exp (-(δ / 4 / 4)))) ^ 4 :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = _ := by ring

end Cover
end CoreLean

end
