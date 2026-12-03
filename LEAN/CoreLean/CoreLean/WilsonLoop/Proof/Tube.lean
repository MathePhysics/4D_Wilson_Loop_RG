import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CoreLean.CascadeFactor

/-!
# The tube of a target

Every parameter of the RG construction of [WL] is a function of a number `ĝ_j` which is fixed by
the target `(K, ḡ)` and which the running coupling `g_j` follows within a constant factor
([WL] Section 3.1, "The Tube of a Target").  The *tube* is the set in which the inverse squares
`x_j = g_j⁻²` of the running couplings are confined.  This file defines tubes and their
histories and proves the bounds of [WL] `lem:tube-couplings`(i) and of
[WL] `eq:tube-two-six` on the couplings of a history.

A quantity of the scale `j` of a tube depends on `K` and `j` only through `n = K - j`
([WL] l.633), the number of steps between the scale and the unit scale, and the ends of the
window are defined as functions of `n`.  A tube in the sense of this file therefore does not
contain the integer `K`, which enters with the histories.

## Main definitions

* `CoreLean.WilsonLoop.TubeClass`: the fixed numbers `β₀`, `b_* ≤ b^*`, and `γ`.
* `CoreLean.WilsonLoop.Tube`: the numbers `b`, `b'`, `C_W`, `ḡ` with [WL] `eq:tube-class`.
* `CoreLean.WilsonLoop.Tube.lower`, `CoreLean.WilsonLoop.Tube.upper`: the ends
  `ℓ = t + b n - C_W` and `u = t + b' n + C_W` of the window, `t = ḡ⁻²`
  ([WL] `eq:tube-couplings`).
* `CoreLean.WilsonLoop.Tube.ref`: the reference coupling `ĝ = u^{-1/2}`.
* `CoreLean.WilsonLoop.Tube.ratio`: the ratio `ρ` of [WL] `eq:tube-ratio`.
* `CoreLean.WilsonLoop.Tube.IsHistory`: the histories `(x₀, …, x_k)` of the tube at the cutoff
  `K` ([WL] `def:tube`).

## Main results

* `CoreLean.WilsonLoop.Tube.one_le_ratio`, `CoreLean.WilsonLoop.Tube.ratio_le`:
  `1 ≤ ρ ≤ 3/2` ([WL] `eq:tube-ratio-bound`).
* `CoreLean.WilsonLoop.Tube.upper_le_ratio_mul_lower`: `u ≤ ρ ℓ` ([WL] `eq:tube-mediant`).
* `CoreLean.WilsonLoop.Tube.ref_le_coupling`, `CoreLean.WilsonLoop.Tube.coupling_le_ref`,
  `CoreLean.WilsonLoop.Tube.coupling_le_gamma`: `ĝ_j ≤ g_j ≤ ρ^{1/2} ĝ_j` and `g_j ≤ γ`
  ([WL] `eq:tube-coupling-ratio`).
* `CoreLean.WilsonLoop.Tube.IsHistory.le_mul`, `CoreLean.WilsonLoop.Tube.IsHistory.le_mul'`,
  `CoreLean.WilsonLoop.Tube.IsHistory.le_mul_of_lt`: [WL] `eq:tube-two-six`, in terms of the
  inverse squares.
* `CoreLean.WilsonLoop.Tube.isHistory_upper`: the upper ends of the window form a history, so
  that the bounds on the couplings of a history hold for the reference couplings
  ([WL] `lem:tube-couplings`(iii)).
* `CoreLean.WilsonLoop.Tube.threshold_le`, `CoreLean.WilsonLoop.Tube.le_threshold`:
  [WL] `lem:tube-thresholds`(i).
* `CoreLean.WilsonLoop.Tube.IsHistory.log_rpow_le`,
  `CoreLean.WilsonLoop.Tube.IsHistory.log_rpow_le'`: [WL] `eq:tube-two-seven`.

## Implementation notes

The couplings of a history are `g_j = x_j^{-1/2}`, written `(√x_j)⁻¹`.  The inequalities of
[WL] `eq:tube-two-six` are stated for the numbers `x_j`: `g_m ≤ (1 + β₀) g_n` follows from
`x_n ≤ (1 + β₀ / 3) x_m`, and `g_n ≤ (1 + β₀) (n - m)^{1/2} g_m` from
`x_m ≤ (1 + β₀) (n - m) x_n`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- `x⁻² = (x²)⁻¹`, for the integer exponent `-2`. -/
theorem zpow_neg_two_eq_inv_sq (x : ℝ) : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  rw [zpow_neg]
  norm_cast

/-- If `μ ≤ λ + log c` with `c ≥ 1` and `p ≤ e λ`, then `μ^p ≤ c^e λ^p`: the step
`(1 + log c / λ)^p ≤ c^{p/λ}` of [WL] `eq:tube-log-first`. -/
theorem rpow_le_of_le_add_log {lam mu c p e : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hc : 1 ≤ c)
    (h : mu ≤ lam + Real.log c) (hp : 0 ≤ p) (hpe : p ≤ e * lam) :
    mu ^ p ≤ c ^ e * lam ^ p := by
  have hc0 : 0 < c := by linarith
  have h1 : lam + Real.log c ≤ lam * Real.exp (Real.log c / lam) := by
    have := Real.add_one_le_exp (Real.log c / lam)
    calc lam + Real.log c = lam * (Real.log c / lam + 1) := by field_simp; ring
      _ ≤ lam * Real.exp (Real.log c / lam) := mul_le_mul_of_nonneg_left this hlam.le
  have h2 : (lam * Real.exp (Real.log c / lam)) ^ p =
      lam ^ p * Real.exp (Real.log c / lam * p) := by
    rw [Real.mul_rpow hlam.le (Real.exp_pos _).le, ← Real.exp_mul]
  have h3 : Real.exp (Real.log c / lam * p) = c ^ (p / lam) := by
    rw [Real.rpow_def_of_pos hc0]
    congr 1
    ring
  have h4 : c ^ (p / lam) ≤ c ^ e :=
    Real.rpow_le_rpow_of_exponent_le hc ((div_le_iff₀ hlam).2 hpe)
  calc mu ^ p ≤ (lam * Real.exp (Real.log c / lam)) ^ p :=
        Real.rpow_le_rpow hmu (h.trans h1) hp
    _ = c ^ (p / lam) * lam ^ p := by rw [h2, h3, mul_comm]
    _ ≤ c ^ e * lam ^ p :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hlam.le _)

/-- The numbers which are fixed before the tubes ([WL] l.522 and `def:tube`): the constant
`β₀ ∈ (0, √2 - 1]` of the inequalities between the couplings, the bounds `0 < b_* ≤ b^*` on the
constants of the window, and the bound `γ > 0` on the couplings. -/
structure TubeClass where
  /-- The constant `β₀` ([WL] Appendix A: `β₀ = 1/7`). -/
  β₀ : ℝ
  /-- The lower bound `b_*` on the constants `b`. -/
  bLow : ℝ
  /-- The upper bound `b^*` on the constants `b'`. -/
  bUpp : ℝ
  /-- The bound `γ` on the couplings. -/
  γ : ℝ
  /-- `β₀ > 0`. -/
  β₀_pos : 0 < β₀
  /-- `β₀ ≤ √2 - 1`. -/
  β₀_le : β₀ ≤ √2 - 1
  /-- `b_* > 0`. -/
  bLow_pos : 0 < bLow
  /-- `γ > 0`. -/
  γ_pos : 0 < γ

namespace TubeClass

variable (𝔠 : TubeClass)

/-- `β₀ < 1/2` ([WL] l.546). -/
theorem β₀_lt_half : 𝔠.β₀ < 1 / 2 := by
  have h : √(2 : ℝ) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [𝔠.β₀_le]

theorem β₀_le_one : 𝔠.β₀ ≤ 1 := by linarith [𝔠.β₀_lt_half]

theorem gamma_zpow_pos : 0 < 𝔠.γ ^ (-2 : ℤ) := zpow_pos 𝔠.γ_pos _

end TubeClass

/-- A tube ([WL] `def:tube`), without the integer `K`: real numbers `b`, `b'`, `C_W`, and
`ḡ > 0` such that, with `t = ḡ⁻²`,

`b_* ≤ b ≤ b' ≤ min(3b/2, b^*)`, `C_W ≥ 0`, `t ≥ max(γ⁻² + C_W, 4 C_W / β₀)`

([WL] `eq:tube-class`). -/
structure Tube (𝔠 : TubeClass) where
  /-- The constant `b` of the lower end of the window. -/
  b : ℝ
  /-- The constant `b'` of the upper end of the window. -/
  b' : ℝ
  /-- The constant `C_W` of the window. -/
  CW : ℝ
  /-- The coupling `ḡ` at the unit scale. -/
  gbar : ℝ
  /-- `ḡ > 0`. -/
  gbar_pos : 0 < gbar
  /-- `b_* ≤ b`. -/
  bLow_le : 𝔠.bLow ≤ b
  /-- `b ≤ b'`. -/
  b_le : b ≤ b'
  /-- `b' ≤ 3b/2`. -/
  b'_le : b' ≤ 3 / 2 * b
  /-- `b' ≤ b^*`. -/
  b'_le_bUpp : b' ≤ 𝔠.bUpp
  /-- `C_W ≥ 0`. -/
  CW_nonneg : 0 ≤ CW
  /-- `t ≥ γ⁻² + C_W`. -/
  gamma_le : 𝔠.γ ^ (-2 : ℤ) + CW ≤ gbar ^ (-2 : ℤ)
  /-- `t ≥ 4 C_W / β₀`. -/
  CW_le : 4 * CW / 𝔠.β₀ ≤ gbar ^ (-2 : ℤ)

namespace Tube

variable {𝔠 : TubeClass} (T : Tube 𝔠)

/-- `t = ḡ⁻²`. -/
def t : ℝ := T.gbar ^ (-2 : ℤ)

/-- The lower end `ℓ = t + b n - C_W` of the window, `n` steps below the unit scale
([WL] `eq:tube-couplings` with `n = K - k`). -/
def lower (n : ℕ) : ℝ := T.t + T.b * n - T.CW

/-- The upper end `u = t + b' n + C_W` of the window, `n` steps below the unit scale
([WL] `eq:tube-couplings` with `n = K - k`). -/
def upper (n : ℕ) : ℝ := T.t + T.b' * n + T.CW

/-- The reference coupling `ĝ = u^{-1/2}`, `n` steps below the unit scale
([WL] `eq:tube-couplings`). -/
def ref (n : ℕ) : ℝ := (√(T.upper n))⁻¹

/-- The ratio `ρ = max(b'/b, (t + C_W)/(t - 2 C_W))` of the tube ([WL] `eq:tube-ratio`). -/
def ratio : ℝ := max (T.b' / T.b) ((T.t + T.CW) / (T.t - 2 * T.CW))

/-! ### The numbers of a tube -/

/-- The coupling `t^{-1/2}` is `ḡ`. -/
theorem inv_sqrt_t : (√T.t)⁻¹ = T.gbar := by
  have h : T.t = (T.gbar⁻¹) ^ 2 := by
    rw [t, zpow_neg_two_eq_inv_sq, inv_pow]
  rw [h, Real.sqrt_sq (inv_nonneg.2 T.gbar_pos.le), inv_inv]

theorem b_pos : 0 < T.b := 𝔠.bLow_pos.trans_le T.bLow_le

theorem b'_pos : 0 < T.b' := T.b_pos.trans_le T.b_le

theorem t_pos : 0 < T.t := zpow_pos T.gbar_pos _

/-- `C_W ≤ β₀ t / 4` ([WL] l.546). -/
theorem CW_le_mul_t : T.CW ≤ 𝔠.β₀ * T.t / 4 := by
  have h := T.CW_le
  rw [div_le_iff₀ 𝔠.β₀_pos] at h
  unfold t
  linarith

/-- `C_W < t / 8` ([WL] l.546). -/
theorem CW_lt_t_div : T.CW < T.t / 8 := by
  have h1 := T.CW_le_mul_t
  have h2 := 𝔠.β₀_lt_half
  nlinarith [T.t_pos]

/-- `γ⁻² ≤ t - C_W`. -/
theorem gamma_le_t_sub : 𝔠.γ ^ (-2 : ℤ) ≤ T.t - T.CW := by
  have := T.gamma_le
  unfold t
  linarith

/-- `γ⁻² ≤ ℓ`: the lower end of the window lies above `γ⁻²` ([WL] l.593). -/
theorem gamma_le_lower (n : ℕ) : 𝔠.γ ^ (-2 : ℤ) ≤ T.lower n := by
  have h1 := T.gamma_le_t_sub
  have h2 : 0 ≤ T.b * n := mul_nonneg T.b_pos.le n.cast_nonneg
  unfold lower
  linarith

theorem lower_pos (n : ℕ) : 0 < T.lower n := 𝔠.gamma_zpow_pos.trans_le (T.gamma_le_lower n)

theorem lower_le_upper (n : ℕ) : T.lower n ≤ T.upper n := by
  have h1 : T.b * n ≤ T.b' * n := mul_le_mul_of_nonneg_right T.b_le n.cast_nonneg
  have h2 := T.CW_nonneg
  unfold lower upper
  linarith

theorem upper_pos (n : ℕ) : 0 < T.upper n := (T.lower_pos n).trans_le (T.lower_le_upper n)

/-- The numbers `u` increase with the number of steps below the unit scale, so that the
reference couplings `ĝ_k` increase with `k` ([WL] l.550). -/
theorem upper_mono {n n' : ℕ} (h : n ≤ n') : T.upper n ≤ T.upper n' := by
  have h1 : (n : ℝ) ≤ n' := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left h1 T.b'_pos.le
  unfold upper
  linarith

/-- `u_m = u_n + b' (n - m)`, in terms of the steps below the unit scale
([WL] l.611). -/
theorem upper_add (n s : ℕ) : T.upper (n + s) = T.upper n + T.b' * s := by
  unfold upper
  push_cast
  ring

/-! ### The ratio ([WL] `eq:tube-ratio-bound`, `eq:tube-mediant`) -/

theorem t_sub_pos : 0 < T.t - 2 * T.CW := by linarith [T.CW_lt_t_div, T.t_pos]

/-- `1 ≤ ρ`. -/
theorem one_le_ratio : 1 ≤ T.ratio :=
  le_max_of_le_left ((one_le_div T.b_pos).2 T.b_le)

/-- `ρ ≤ 3/2` ([WL] `eq:tube-ratio-bound`). -/
theorem ratio_le : T.ratio ≤ 3 / 2 := by
  refine max_le ((div_le_iff₀ T.b_pos).2 T.b'_le) ((div_le_iff₀ T.t_sub_pos).2 ?_)
  linarith [T.CW_lt_t_div]

/-- `u ≤ ρ ℓ` ([WL] `eq:tube-mediant`): a quotient of sums of positive numbers lies between the
quotients of the terms. -/
theorem upper_le_ratio_mul_lower (n : ℕ) : T.upper n ≤ T.ratio * T.lower n := by
  have hρ : 0 ≤ T.ratio := zero_le_one.trans T.one_le_ratio
  have h1 : T.b' ≤ T.ratio * T.b := (div_le_iff₀ T.b_pos).1 (le_max_left _ _)
  have h2 : T.t + T.CW ≤ T.ratio * (T.t - 2 * T.CW) :=
    (div_le_iff₀ T.t_sub_pos).1 (le_max_right _ _)
  have h3 : T.ratio * (T.t - 2 * T.CW) ≤ T.ratio * (T.t - T.CW) :=
    mul_le_mul_of_nonneg_left (by linarith [T.CW_nonneg]) hρ
  have h4 : T.b' * n ≤ T.ratio * T.b * n := mul_le_mul_of_nonneg_right h1 n.cast_nonneg
  unfold upper lower
  linarith

/-! ### The couplings of a point of the window ([WL] `lem:tube-couplings`(i)) -/

section Coupling

variable {T} {n : ℕ} {x : ℝ}

/-- `ĝ_j ≤ g_j` ([WL] `eq:tube-coupling-ratio`). -/
theorem ref_le_coupling (hx : T.lower n ≤ x) (hx' : x ≤ T.upper n) : T.ref n ≤ (√x)⁻¹ :=
  inv_anti₀ (Real.sqrt_pos.2 ((T.lower_pos n).trans_le hx)) (Real.sqrt_le_sqrt hx')

/-- `g_j ≤ ρ^{1/2} ĝ_j` ([WL] `eq:tube-coupling-ratio`). -/
theorem coupling_le_ref (hx : T.lower n ≤ x) : (√x)⁻¹ ≤ √T.ratio * T.ref n := by
  have hxpos : 0 < x := (T.lower_pos n).trans_le hx
  have hρ : 0 ≤ T.ratio := zero_le_one.trans T.one_le_ratio
  have h1 : T.upper n ≤ T.ratio * x :=
    (T.upper_le_ratio_mul_lower n).trans (mul_le_mul_of_nonneg_left hx hρ)
  have h2 : √(T.upper n) ≤ √x * √T.ratio := by
    rw [← Real.sqrt_mul hxpos.le, mul_comm]
    exact Real.sqrt_le_sqrt h1
  unfold ref
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (T.upper_pos n)),
    inv_mul_le_iff₀ (Real.sqrt_pos.2 hxpos)]
  exact h2

/-- `g_j ≤ γ` ([WL] `eq:tube-coupling-ratio`). -/
theorem coupling_le_gamma (hx : T.lower n ≤ x) : (√x)⁻¹ ≤ 𝔠.γ := by
  have hxpos : 0 < x := (T.lower_pos n).trans_le hx
  have h1 : (𝔠.γ⁻¹) ^ 2 ≤ x := by
    have := (T.gamma_le_lower n).trans hx
    rwa [zpow_neg_two_eq_inv_sq, ← inv_pow] at this
  rw [inv_le_comm₀ (Real.sqrt_pos.2 hxpos) 𝔠.γ_pos]
  exact (Real.le_sqrt' (inv_pos.2 𝔠.γ_pos)).2 h1

/-- `(b' + C_W) g² ≤ β₀` for a coupling `g = x^{-1/2}` of the window, if `b^* γ² ≤ β₀ / 2`
([WL] `eq:tube-beta-prime`). -/
theorem b'_add_CW_le (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (hx : T.lower n ≤ x) :
    T.b' + T.CW ≤ 𝔠.β₀ * x := by
  have hγ2 : 0 < 𝔠.γ ^ 2 := pow_pos 𝔠.γ_pos 2
  have h1 : 𝔠.bUpp ≤ 𝔠.β₀ / 2 * 𝔠.γ ^ (-2 : ℤ) := by
    rw [zpow_neg_two_eq_inv_sq, ← div_eq_mul_inv, le_div_iff₀ hγ2]
    exact hγ
  have h2 : 𝔠.γ ^ (-2 : ℤ) ≤ T.t := by linarith [T.gamma_le_t_sub, T.CW_nonneg]
  have h3 : T.b' ≤ 𝔠.β₀ / 2 * T.t :=
    T.b'_le_bUpp.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith [𝔠.β₀_pos])))
  have h4 := T.CW_le_mul_t
  have h5 : T.t - T.CW ≤ x := by
    have : 0 ≤ T.b * n := mul_nonneg T.b_pos.le n.cast_nonneg
    unfold lower at hx
    linarith
  have h6 : 𝔠.β₀ * (T.t - T.CW) ≤ 𝔠.β₀ * x := mul_le_mul_of_nonneg_left h5 𝔠.β₀_pos.le
  have h7 : 𝔠.β₀ * T.CW ≤ 𝔠.β₀ * T.t / 4 := by
    nlinarith [𝔠.β₀_le_one, 𝔠.β₀_pos, T.t_pos, T.CW_nonneg]
  linarith

/-- `log ((g²)⁻¹) = log x` for the coupling `g = x^{-1/2}`. -/
theorem log_inv_sq_inv_sqrt {z : ℝ} (hz : 0 < z) : Real.log (((√z)⁻¹) ^ 2)⁻¹ = Real.log z := by
  rw [inv_pow, Real.sq_sqrt hz.le, inv_inv]

/-- The thresholds of a tube are the smaller ones: `τ_j ≤ τ(g_j)` for a function
`τ(g) = g (log g⁻²)^p` with `γ ≤ e^{-p}`, which is increasing on `(0, γ]`
([WL] `eq:tube-threshold-ratio`, the upper bound). -/
theorem threshold_le {p : ℝ} (hp : 0 ≤ p) (hγ : 𝔠.γ ≤ Real.exp (-p)) (hγ1 : 𝔠.γ < 1)
    (hx : T.lower n ≤ x) (hx' : x ≤ T.upper n) :
    T.ref n * Real.log (T.upper n) ^ p ≤ (√x)⁻¹ * Real.log x ^ p := by
  have hxpos : 0 < x := (T.lower_pos n).trans_le hx
  have h := Cascade.mono_xlog hp (inv_pos.2 (Real.sqrt_pos.2 (T.upper_pos n)))
    (ref_le_coupling hx hx') ((coupling_le_gamma hx).trans hγ)
    ((coupling_le_gamma hx).trans_lt hγ1)
  rwa [log_inv_sq_inv_sqrt (T.upper_pos n), log_inv_sq_inv_sqrt hxpos] at h

/-- The loss in the thresholds of a tube: `ρ^{-1/2} τ(g_j) ≤ τ_j`, in the form
`τ(g_j) ≤ ρ^{1/2} τ_j` ([WL] `eq:tube-threshold-ratio`, the lower bound). -/
theorem le_threshold {p : ℝ} (hp : 0 ≤ p) (hγ1 : 𝔠.γ ≤ 1) (hx : T.lower n ≤ x)
    (hx' : x ≤ T.upper n) :
    (√x)⁻¹ * Real.log x ^ p ≤ √T.ratio * (T.ref n * Real.log (T.upper n) ^ p) := by
  have hxpos : 0 < x := (T.lower_pos n).trans_le hx
  have h1 : (1 : ℝ) ≤ x := by
    have h2 : (1 : ℝ) ≤ 𝔠.γ ^ (-2 : ℤ) := by
      rw [zpow_neg_two_eq_inv_sq]
      exact (one_le_inv₀ (pow_pos 𝔠.γ_pos 2)).2 (pow_le_one₀ 𝔠.γ_pos.le hγ1)
    exact h2.trans ((T.gamma_le_lower n).trans hx)
  have h3 : Real.log x ^ p ≤ Real.log (T.upper n) ^ p :=
    Real.rpow_le_rpow (Real.log_nonneg h1) (Real.log_le_log hxpos hx') hp
  calc (√x)⁻¹ * Real.log x ^ p ≤ (√T.ratio * T.ref n) * Real.log (T.upper n) ^ p :=
        mul_le_mul (coupling_le_ref hx) h3 (Real.rpow_nonneg (Real.log_nonneg h1) _)
          (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _)))
    _ = √T.ratio * (T.ref n * Real.log (T.upper n) ^ p) := mul_assoc _ _ _

end Coupling

/-! ### Histories ([WL] `def:tube`, `eq:tube-two-six`) -/

/-- The histories `(x₀, …, x_k)` of the tube at the cutoff `K`, the points of the set `H_k` of
[WL] `def:tube`: `ℓ_j ≤ x_j ≤ u_j` for `0 ≤ j ≤ k`, and

`b (n - m) - C_W ≤ x_m - x_n ≤ b' (n - m) + C_W` for `0 ≤ m < n ≤ k`

([WL] `eq:tube-window`).  The values of `x` beyond `k` are not constrained. -/
structure IsHistory (K k : ℕ) (x : ℕ → ℝ) : Prop where
  /-- `k ≤ K`. -/
  le_cutoff : k ≤ K
  /-- `ℓ_j ≤ x_j`. -/
  lower_le : ∀ j, j ≤ k → T.lower (K - j) ≤ x j
  /-- `x_j ≤ u_j`. -/
  le_upper : ∀ j, j ≤ k → x j ≤ T.upper (K - j)
  /-- The lower bound of [WL] `eq:tube-window`. -/
  le_sub : ∀ m n, m < n → n ≤ k → T.b * ((n : ℝ) - m) - T.CW ≤ x m - x n
  /-- The upper bound of [WL] `eq:tube-window`. -/
  sub_le : ∀ m n, m < n → n ≤ k → x m - x n ≤ T.b' * ((n : ℝ) - m) + T.CW

/-- The upper ends `(u₀, …, u_K)` of the window form a history, so that `H_k` is not empty
([WL] l.1128), and the reference couplings `ĝ_j = u_j^{-1/2}` have the properties of the
couplings of a history ([WL] `lem:tube-couplings`(iii)). -/
theorem isHistory_upper (K : ℕ) : T.IsHistory K K fun j ↦ T.upper (K - j) := by
  have hsub : ∀ m n : ℕ, m < n → n ≤ K →
      T.upper (K - m) - T.upper (K - n) = T.b' * ((n : ℝ) - m) := by
    intro m n hmn hn
    simp only [upper, Nat.cast_sub hn, Nat.cast_sub (hmn.le.trans hn)]
    ring
  refine ⟨le_rfl, fun j _ ↦ T.lower_le_upper _, fun j _ ↦ le_rfl, fun m n hmn hn ↦ ?_,
    fun m n hmn hn ↦ ?_⟩
  · have h1 : (0 : ℝ) ≤ (n : ℝ) - m := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
      linarith
    have h2 := mul_le_mul_of_nonneg_right T.b_le h1
    have h3 := T.CW_nonneg
    simp only [hsub m n hmn hn]
    linarith
  · have h3 := T.CW_nonneg
    simp only [hsub m n hmn hn]
    linarith

namespace IsHistory

variable {T} {K k : ℕ} {x : ℕ → ℝ}

/-- An initial part of a history is a history. -/
theorem mono (h : T.IsHistory K k x) {k' : ℕ} (hk : k' ≤ k) : T.IsHistory K k' x where
  le_cutoff := hk.trans h.le_cutoff
  lower_le j hj := h.lower_le j (hj.trans hk)
  le_upper j hj := h.le_upper j (hj.trans hk)
  le_sub m n hmn hn := h.le_sub m n hmn (hn.trans hk)
  sub_le m n hmn hn := h.sub_le m n hmn (hn.trans hk)

theorem pos (h : T.IsHistory K k x) {j : ℕ} (hj : j ≤ k) : 0 < x j :=
  (T.lower_pos _).trans_le (h.lower_le j hj)

/-- `g_m⁻² ≤ g_n⁻² (1 + g_n² β' (n - m))` with `β' = b' + C_W`: the first inequality of
[WL] `eq:tube-two-six`. -/
theorem le_add (h : T.IsHistory K k x) {m n : ℕ} (hmn : m < n) (hn : n ≤ k) :
    x m ≤ x n + (T.b' + T.CW) * ((n : ℝ) - m) := by
  have h1 := h.sub_le m n hmn hn
  have h2 : (1 : ℝ) ≤ (n : ℝ) - m := by
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    linarith
  nlinarith [T.CW_nonneg]

/-- `x_m ≤ (1 + β₀ (n - m)) x_n` for `m < n`, if `b^* γ² ≤ β₀ / 2`. -/
theorem le_mul (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (h : T.IsHistory K k x) {m n : ℕ}
    (hmn : m < n) (hn : n ≤ k) : x m ≤ (1 + 𝔠.β₀ * ((n : ℝ) - m)) * x n := by
  have h1 := h.le_add hmn hn
  have h2 := b'_add_CW_le hγ (h.lower_le n hn)
  have h3 : (0 : ℝ) ≤ (n : ℝ) - m := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

/-- `x_m ≤ (1 + β₀) (n - m) x_n` for `m < n`, if `b^* γ² ≤ β₀ / 2`: the second inequality
`g_n ≤ (1 + β₀) (n - m)^{1/2} g_m` of [WL] `eq:tube-two-six`, with `(1 + β₀)^{1/2} ≤ 1 + β₀`. -/
theorem le_mul' (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (h : T.IsHistory K k x) {m n : ℕ}
    (hmn : m < n) (hn : n ≤ k) : x m ≤ (1 + 𝔠.β₀) * ((n : ℝ) - m) * x n := by
  have h1 := h.le_mul hγ hmn hn
  have h2 : (1 : ℝ) ≤ (n : ℝ) - m := by
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    linarith
  have h3 : 1 + 𝔠.β₀ * ((n : ℝ) - m) ≤ (1 + 𝔠.β₀) * ((n : ℝ) - m) := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (h.pos hn).le)

/-- `x_n ≤ (1 + β₀ / 3) x_m` for `m < n`: the third inequality `g_m ≤ (1 + β₀) g_n` of
[WL] `eq:tube-two-six`, with `(1 + β₀ / 3)^{1/2} ≤ 1 + β₀`. -/
theorem le_mul_of_lt (h : T.IsHistory K k x) {m n : ℕ} (hmn : m < n) (hn : n ≤ k) :
    x n ≤ (1 + 𝔠.β₀ / 3) * x m := by
  have h1 := h.le_sub m n hmn hn
  have h2 : (0 : ℝ) ≤ T.b * ((n : ℝ) - m) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
    exact mul_nonneg T.b_pos.le (by linarith)
  have h3 := h.lower_le m (hmn.le.trans hn)
  have h4 : T.t - T.CW ≤ x m := by
    have : 0 ≤ T.b * ((K - m : ℕ) : ℝ) := mul_nonneg T.b_pos.le (Nat.cast_nonneg _)
    unfold lower at h3
    linarith
  have h5 := T.CW_le_mul_t
  have h6 : 𝔠.β₀ * T.CW ≤ 𝔠.β₀ * T.t / 4 := by
    nlinarith [𝔠.β₀_le_one, 𝔠.β₀_pos, T.t_pos, T.CW_nonneg]
  have h7 : 𝔠.β₀ * (T.t - T.CW) ≤ 𝔠.β₀ * x m := mul_le_mul_of_nonneg_left h4 𝔠.β₀_pos.le
  linarith

/-- `log γ⁻² ≤ log g_j⁻²` for the couplings of a history ([WL] l.603). -/
theorem log_gamma_le (h : T.IsHistory K k x) {j : ℕ} (hj : j ≤ k) :
    Real.log (𝔠.γ ^ (-2 : ℤ)) ≤ Real.log (x j) :=
  Real.log_le_log 𝔠.gamma_zpow_pos ((T.gamma_le_lower _).trans (h.lower_le j hj))

/-- `(log g_n⁻²)^p ≤ (1 + β₀) (log g_m⁻²)^p` for `m < n` and `p ∈ [0, p^*]`, if
`log γ⁻² ≥ p^* / β₀`: the first inequality of [WL] `eq:tube-two-seven`. -/
theorem log_rpow_le (h : T.IsHistory K k x) {pstar p : ℝ}
    (hlog : pstar / 𝔠.β₀ ≤ Real.log (𝔠.γ ^ (-2 : ℤ))) (hp : 0 ≤ p) (hp' : p ≤ pstar)
    (hpos : 0 < pstar) {m n : ℕ} (hmn : m < n) (hn : n ≤ k) :
    Real.log (x n) ^ p ≤ (1 + 𝔠.β₀) * Real.log (x m) ^ p := by
  have hm : m ≤ k := hmn.le.trans hn
  have hγ : pstar ≤ Real.log (𝔠.γ ^ (-2 : ℤ)) := by
    have h1 := (div_le_iff₀ 𝔠.β₀_pos).1 hlog
    nlinarith [𝔠.β₀_le_one, 𝔠.β₀_pos]
  have hlm : 0 < Real.log (x m) := by linarith [h.log_gamma_le hm]
  have hln : 0 ≤ Real.log (x n) := by linarith [h.log_gamma_le hn]
  have hc : (1 : ℝ) ≤ 1 + 𝔠.β₀ / 3 := by linarith [𝔠.β₀_pos]
  have hle : Real.log (x n) ≤ Real.log (x m) + Real.log (1 + 𝔠.β₀ / 3) := by
    rw [← Real.log_mul (h.pos hm).ne' (by linarith), mul_comm]
    exact Real.log_le_log (h.pos hn) (h.le_mul_of_lt hmn hn)
  have := rpow_le_of_le_add_log (e := 1) hlm hln hc hle hp
    (by linarith [h.log_gamma_le hm])
  rw [Real.rpow_one] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlm.le _))
  linarith [𝔠.β₀_pos]

/-- `(log g_m⁻²)^p ≤ (1 + g_n² β' (n - m))^{β₀} (log g_n⁻²)^p` for `m < n` and `p ∈ [0, p^*]`,
with `β' = b' + C_W`, if `log γ⁻² ≥ p^* / β₀`: the second inequality of
[WL] `eq:tube-two-seven`. -/
theorem log_rpow_le' (h : T.IsHistory K k x) {pstar p : ℝ}
    (hlog : pstar / 𝔠.β₀ ≤ Real.log (𝔠.γ ^ (-2 : ℤ))) (hp : 0 ≤ p) (hp' : p ≤ pstar)
    (hpos : 0 < pstar) {m n : ℕ} (hmn : m < n) (hn : n ≤ k) :
    Real.log (x m) ^ p ≤
      (1 + (T.b' + T.CW) * ((n : ℝ) - m) / x n) ^ 𝔠.β₀ * Real.log (x n) ^ p := by
  have hm : m ≤ k := hmn.le.trans hn
  have hγ : pstar ≤ 𝔠.β₀ * Real.log (𝔠.γ ^ (-2 : ℤ)) := by
    have h1 := (div_le_iff₀ 𝔠.β₀_pos).1 hlog
    linarith
  have hγ0 : 0 < Real.log (𝔠.γ ^ (-2 : ℤ)) := by nlinarith [𝔠.β₀_pos]
  have hln : 0 < Real.log (x n) := by linarith [h.log_gamma_le hn]
  have hlm : 0 ≤ Real.log (x m) := by linarith [h.log_gamma_le hm]
  have hxn := h.pos hn
  have hy : 0 ≤ (T.b' + T.CW) * ((n : ℝ) - m) / x n := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) - m := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
      linarith
    have h2 : 0 ≤ T.b' + T.CW := by linarith [T.b'_pos, T.CW_nonneg]
    positivity
  have hle : Real.log (x m) ≤
      Real.log (x n) + Real.log (1 + (T.b' + T.CW) * ((n : ℝ) - m) / x n) := by
    rw [← Real.log_mul hxn.ne' (by linarith)]
    refine Real.log_le_log (h.pos hm) ((h.le_add hmn hn).trans (le_of_eq ?_))
    field_simp
  refine rpow_le_of_le_add_log hln hlm (by linarith) hle hp ?_
  have := mul_le_mul_of_nonneg_left (h.log_gamma_le hn) 𝔠.β₀_pos.le
  linarith

/-- `x_l - C_W ≤ x_k` for `k ≤ l`: the second part `g_k⁻² ≥ g_l⁻² - C_W` of
[WL] `eq:coupling-window`. -/
theorem sub_CW_le (h : T.IsHistory K k x) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ k) :
    x n - T.CW ≤ x m := by
  rcases hmn.eq_or_lt with rfl | hlt
  · linarith [T.CW_nonneg]
  · have h1 := h.le_sub m n hlt hn
    have h2 : (0 : ℝ) ≤ T.b * ((n : ℝ) - m) := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact mul_nonneg T.b_pos.le (by linarith)
    linarith

/-- The coupling `g_j = x_j^{-1/2}` of a history is positive. -/
theorem coupling_pos (h : T.IsHistory K k x) {j : ℕ} (hj : j ≤ k) : 0 < (√(x j))⁻¹ :=
  inv_pos.2 (Real.sqrt_pos.2 (h.pos hj))

/-- `g_j⁻² = x_j` for the coupling `g_j = x_j^{-1/2}` of a history. -/
theorem coupling_zpow (h : T.IsHistory K k x) {j : ℕ} (hj : j ≤ k) :
    ((√(x j))⁻¹) ^ (-2 : ℤ) = x j := by
  rw [zpow_neg, inv_zpow, inv_inv]
  exact_mod_cast Real.sq_sqrt (h.pos hj).le

end IsHistory

end Tube

end WilsonLoop

end CoreLean
