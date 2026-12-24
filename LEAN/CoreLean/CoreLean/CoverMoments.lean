module

public import CoreLean.CoverFibreSum
public import CoreLean.PolTorusWard

@[expose] public section

/-! # The second moments on a covering lattice

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The moments": "`β(𝐄) − β(𝐄') =
Σ_{x ∈ F}ε₁₂(x)x₁x₂/a² + Σ_{x ∈ F}Σ_{v ≠ 0}Π'₁₂(x + v)(x₁x₂ − (x + v)₁(x + v)₂)/a²` … In the second, `y ≔ x + v` lies
in `F'` and `|y|_∞ ⩾ ½ℓ_𝕋`".

For periods `n ∣ n'` and the reduction `p : (ℤ/n')⁴ → (ℤ/n)⁴`, let `Π(x) = Σ_{py' = x}Π'(y') + ε(x)`. With the
coordinates `n_σ(x) ∈ (−n/2, n/2]` (`nc`), `Σ_xΠ(x)n_μ(x)n_ν(x) − Σ_{y'}Π'(y')n_μ(y')n_ν(y')` is
`Σ_{y'}Π'(y')(n_μ(py')n_ν(py') − n_μ(y')n_ν(y')) + Σ_xε(x)n_μ(x)n_ν(x)`. The coordinate `n_σ(py')` is the
representative of `n_σ(y')` mod `n` in `(−n/2, n/2]`, so it equals `n_σ(y')` if `2|n_σ(y')| < n` (`nc_red_eq`), and
`|n_σ(py')| ⩽ |n_σ(y')|` always (`abs_nc_red_le`). A term of the first sum is therefore zero unless
`m ≔ |y'|_∞ ⩾ n/2`, and then at most `2m²‖Π'(y')‖`; with `‖Π'(y')‖ ⩽ Ce^{−δm}` and `m²e^{−δm/4} ⩽ (8/δ)²e^{−2}`
(`sq_mul_exp_neg_le`) the first sum is at most `2C(8/δ)²e^{−2}e^{−δn/4}(2/(1 − e^{−δ/16}))⁴`, and the second at most
`n⁴(n/2)²max|ε|` (`moment_cover`). The parity of `n'/n` plays no part.
* `sq_mul_exp_neg_le`, `nc_red_eq`, `abs_nc_red_le`, `abs_nc_le`, `moment_cover`. -/

open Real Finset

noncomputable section

namespace CoreLean
namespace Cover

open Blocks RetainedVariational Polarisation

/-- `x²e^{−ax} ⩽ (2/a)²e^{−2}`. -/
lemma sq_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(a * x)) ≤ (2 / a) ^ 2 * Real.exp (-2) := by
  -- `y ≔ ax/2` satisfies `y ⩽ e^{y − 1}`, so `ye^{−y} ⩽ e^{−1}`
  have hy : a * x / 2 * Real.exp (-(a * x / 2)) ≤ Real.exp (-1) := by
    have h := Real.add_one_le_exp (a * x / 2 - 1)
    have : a * x / 2 ≤ Real.exp (a * x / 2 - 1) := by linarith
    calc a * x / 2 * Real.exp (-(a * x / 2)) ≤ Real.exp (a * x / 2 - 1) * Real.exp (-(a * x / 2)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hx' : x * Real.exp (-(a * x / 2)) ≤ 2 / a * Real.exp (-1) := by
    have e : x * Real.exp (-(a * x / 2)) = 2 / a * (a * x / 2 * Real.exp (-(a * x / 2))) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have h0 : 0 ≤ x * Real.exp (-(a * x / 2)) := mul_nonneg hx (Real.exp_pos _).le
  calc x ^ 2 * Real.exp (-(a * x)) = (x * Real.exp (-(a * x / 2))) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    _ ≤ (2 / a * Real.exp (-1)) ^ 2 := pow_le_pow_left₀ h0 hx' 2
    _ = (2 / a) ^ 2 * Real.exp (-2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

variable {n n' : ℕ} [NeZero n] [NeZero n']

omit [NeZero n'] in
/-- **The coordinate of the reduction** is the coordinate of the point if this is less than `n/2` in modulus. -/
lemma nc_red_eq (hd : n ∣ n') (y : Site n') (σ : Fin 4) (h : 2 * |nc y σ| < n) :
    nc (criticalRegularPeriodReduction hd y) σ = nc y σ := by
  unfold nc criticalRegularPeriodReduction
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← ZMod.coe_valMinAbs (y σ)]
    rw [map_intCast]
  · have h1 : -(n : ℤ) < (y σ).valMinAbs * 2 := by
      have := neg_abs_le ((y σ).valMinAbs); unfold nc at h; linarith
    have h2 : (y σ).valMinAbs * 2 ≤ n := by
      have := le_abs_self ((y σ).valMinAbs); unfold nc at h; linarith
    exact ⟨h1, h2⟩

omit [NeZero n'] in
/-- **The coordinate of the reduction is at most the coordinate of the point** in modulus. -/
lemma abs_nc_red_le (hd : n ∣ n') (y : Site n') (σ : Fin 4) :
    |(nc (criticalRegularPeriodReduction hd y) σ : ℝ)| ≤ |(nc y σ : ℝ)| := by
  rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_le]
  unfold nc criticalRegularPeriodReduction
  refine ZMod.natAbs_min_of_le_div_two n _ _ ?_ (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs]
  conv_rhs => rw [← map_intCast (ZMod.castHom hd (ZMod n)), ZMod.coe_valMinAbs]

lemma abs_nc_le (x : Site n) (σ : Fin 4) : |(nc x σ : ℝ)| ≤ (n : ℝ) / 2 := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h := ZMod.natAbs_valMinAbs_le (x σ)
  have h' : (((x σ).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h
  exact h'.trans (Nat.cast_div_le)

lemma abs_nc_le_dinf (y : Site n) (σ : Fin 4) : |(nc y σ : ℝ)| ≤ (dinf 0 y : ℝ) := by
  have h1 := cd_le_dinf (0 : Site n) y σ
  rw [Pi.zero_apply, zero_sub, cd_neg] at h1
  have h2 : |(nc y σ : ℝ)| = ((cd (y σ) : ℕ) : ℝ) := by
    show |(((y σ).valMinAbs : ℤ) : ℝ)| = (((y σ).valMinAbs.natAbs : ℕ) : ℝ)
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h2]; exact_mod_cast h1

open Classical in
/-- **The second moments on a covering lattice** (see the module documentation). -/
theorem moment_cover (hd : n ∣ n') (Pi : Site n → ℂ) (Pi' : Site n' → ℂ) (eps : Site n → ℂ)
    (hk : ∀ x, Pi x = ∑ y' ∈ univ.filter (fun y' => criticalRegularPeriodReduction hd y' = x), Pi' y' + eps x)
    {C δ Eb : ℝ} (hδ : 0 < δ) (hdec : ∀ y', ‖Pi' y'‖ ≤ C * Real.exp (-(δ * dinf 0 y')))
    (heps : ∀ x, ‖eps x‖ ≤ Eb) (μ ν : Fin 4) :
    ‖∑ x, Pi x * ((nc x μ : ℂ) * (nc x ν : ℂ)) - ∑ y', Pi' y' * ((nc y' μ : ℂ) * (nc y' ν : ℂ))‖ ≤
      (n : ℝ) ^ 4 * ((n : ℝ) / 2) ^ 2 * Eb +
        2 * C * ((8 / δ) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(δ / 4 / 4)))) ^ 4 *
          Real.exp (-(δ * n / 4)) := by
  set red := criticalRegularPeriodReduction hd
  set a : Site n → ℂ := fun x => (nc x μ : ℂ) * (nc x ν : ℂ) with ha
  set b : Site n' → ℂ := fun y' => (nc y' μ : ℂ) * (nc y' ν : ℂ) with hb
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hdec 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  -- the moment of `Π` as a sum over `(ℤ/n')⁴`
  have e : ∑ x, Pi x * a x = ∑ y', Pi' y' * a (red y') + ∑ x, eps x * a x := by
    simp_rw [hk, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_fiberwise (s := univ) (g := red) (f := fun y' => Pi' y' * a (red y'))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y' hy' => ?_
    rw [(Finset.mem_filter.1 hy').2]
  have e2 : ∑ x, Pi x * a x - ∑ y', Pi' y' * b y' = ∑ y', Pi' y' * (a (red y') - b y') + ∑ x, eps x * a x := by
    rw [e]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  -- the bound of `a`
  have hnorm : ∀ {m : ℕ} (z : Site m) (σ : Fin 4), ‖((nc z σ : ℤ) : ℂ)‖ = |(nc z σ : ℝ)| := fun z σ => by
    rw [Complex.norm_intCast]
  have ha' : ∀ x, ‖a x‖ ≤ ((n : ℝ) / 2) ^ 2 := fun x => by
    simp only [ha, norm_mul, hnorm]
    rw [sq]
    exact mul_le_mul (abs_nc_le x μ) (abs_nc_le x ν) (abs_nonneg _) (by positivity)
  have hsum2 : ‖∑ x, eps x * a x‖ ≤ (n : ℝ) ^ 4 * ((n : ℝ) / 2) ^ 2 * Eb := by
    have hEb : 0 ≤ Eb := (norm_nonneg _).trans (heps 0)
    calc ‖∑ x, eps x * a x‖ ≤ ∑ x : Site n, ‖eps x * a x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Site n, Eb * ((n : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun x _ => by
          rw [norm_mul]; exact mul_le_mul (heps x) (ha' x) (norm_nonneg _) hEb
      _ = (n : ℝ) ^ 4 * ((n : ℝ) / 2) ^ 2 * Eb := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          push_cast; ring
  -- the terms of the first sum
  set K₂ := (8 / δ) ^ 2 * Real.exp (-2) with hK₂
  have hterm : ∀ y' : Site n', ‖Pi' y' * (a (red y') - b y')‖ ≤
      2 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * dinf 0 y')) := fun y' => by
    set D := (dinf 0 y' : ℝ) with hD
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hbμ := abs_nc_le_dinf y' μ
    have hbν := abs_nc_le_dinf y' ν
    have hrμ := (abs_nc_red_le hd y' μ).trans hbμ
    have hrν := (abs_nc_red_le hd y' ν).trans hbν
    have hR0 : 0 ≤ 2 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * D)) := by positivity
    by_cases h : nc (red y') μ = nc y' μ ∧ nc (red y') ν = nc y' ν
    · have : a (red y') - b y' = 0 := by simp only [ha, hb, h.1, h.2, sub_self]
      rw [this, mul_zero, norm_zero]; exact hR0
    -- some coordinate is at least `n/2`
    have hnD : (n : ℝ) ≤ 2 * D := by
      have hσ : ∃ σ, ¬ (2 * |nc y' σ| < n) ∧ |(nc y' σ : ℝ)| ≤ D := by
        by_contra hne
        push Not at hne
        exact h ⟨nc_red_eq hd y' μ (by by_contra h'; exact absurd (hne μ (not_lt.1 h')) (not_lt.2 hbμ)),
          nc_red_eq hd y' ν (by by_contra h'; exact absurd (hne ν (not_lt.1 h')) (not_lt.2 hbν))⟩
      obtain ⟨σ, hσ1, hσ2⟩ := hσ
      have : (n : ℤ) ≤ 2 * |nc y' σ| := not_lt.1 hσ1
      have : (n : ℝ) ≤ 2 * |(nc y' σ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast this
      linarith
    -- `|a(py') − b(y')| ⩽ 2D²`
    have hab : ‖a (red y') - b y'‖ ≤ 2 * D ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [ha, hb, norm_mul, hnorm]
      nlinarith [abs_nonneg (nc (red y') μ : ℝ), abs_nonneg (nc (red y') ν : ℝ), abs_nonneg (nc y' μ : ℝ),
        abs_nonneg (nc y' ν : ℝ), mul_le_mul hrμ hrν (abs_nonneg _) hD0, mul_le_mul hbμ hbν (abs_nonneg _) hD0]
    have hP := hdec y'
    have hpoly := sq_mul_exp_neg_le (a := δ / 4) (by positivity) hD0
    rw [show 2 / (δ / 4) = 8 / δ by field_simp; ring] at hpoly
    have hsplit : Real.exp (-(δ * D)) =
        Real.exp (-(δ / 4 * D)) * Real.exp (-(δ * D / 2)) * Real.exp (-(δ / 4 * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hhalf : Real.exp (-(δ * D / 2)) ≤ Real.exp (-(δ * n / 4)) := Real.exp_le_exp.2 (by nlinarith)
    calc ‖Pi' y' * (a (red y') - b y')‖ = ‖Pi' y'‖ * ‖a (red y') - b y'‖ := norm_mul _ _
      _ ≤ C * Real.exp (-(δ * D)) * (2 * D ^ 2) :=
          mul_le_mul hP hab (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = 2 * C * (D ^ 2 * Real.exp (-(δ / 4 * D))) * Real.exp (-(δ * D / 2)) * Real.exp (-(δ / 4 * D)) := by
          rw [hsplit]; ring
      _ ≤ 2 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * D)) := by
          gcongr
  -- the sum
  have hgeo := sum_exp_dinf_le (0 : Site n') (t := δ / 4) (by positivity)
  rw [show (∑ x, Pi x * ((nc x μ : ℂ) * (nc x ν : ℂ))) = ∑ x, Pi x * a x from rfl,
    show (∑ y', Pi' y' * ((nc y' μ : ℂ) * (nc y' ν : ℂ))) = ∑ y', Pi' y' * b y' from rfl, e2]
  calc ‖∑ y', Pi' y' * (a (red y') - b y') + ∑ x, eps x * a x‖
      ≤ ∑ y', ‖Pi' y' * (a (red y') - b y')‖ + ‖∑ x, eps x * a x‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ ≤ ∑ y' : Site n', 2 * C * K₂ * Real.exp (-(δ * n / 4)) * Real.exp (-(δ / 4 * dinf 0 y')) +
          (n : ℝ) ^ 4 * ((n : ℝ) / 2) ^ 2 * Eb := add_le_add (Finset.sum_le_sum fun y' _ => hterm y') hsum2
    _ ≤ 2 * C * K₂ * Real.exp (-(δ * n / 4)) * (2 / (1 - Real.exp (-(δ / 4 / 4)))) ^ 4 +
          (n : ℝ) ^ 4 * ((n : ℝ) / 2) ^ 2 * Eb := by
        rw [← Finset.mul_sum]
        gcongr
    _ = _ := by ring

end Cover
end CoreLean

end
