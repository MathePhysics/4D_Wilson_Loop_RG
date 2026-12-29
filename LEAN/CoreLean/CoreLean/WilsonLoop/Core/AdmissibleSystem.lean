module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Exp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.InvSqrt
public import CoreLean.WilsonLoop.Core.CascadeExponent
public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.ZPowAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Systems of parameters and admissible systems — `def:parameters`, `def:admissible`

The theorems of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) on the densities are proved
for every *admissible system of parameters* (`def:admissible`): a system of parameters
(`def:parameters`: the cubes, the couplings `g_j`, the thresholds `ε_j`, `ϑ_j`, the radii
`α_{0,j}`, `α_{1,j}` and the softness `κ_s`) together with *reference couplings*
`ĝ_0 ≤ ⋯ ≤ ĝ_k ≤ γ`, which the couplings follow within the factor `(3/2)^{1/2}` and of which every
parameter of the scale `j` is a fixed function.  The threshold `δ'_j` and the depth of the
`𝐑`-operation at the order `j` are functions of the reference couplings as well (the remark after
`def:admissible`).

This file states these definitions for an arbitrary system; [WL] `prop:construction-admissible`
shows that the system of a tube is admissible (`Proof/ConstructionSystem.lean`).

## Main definitions

* `CoreLean.WilsonLoop.couplingThreshold c p g = c g (log g⁻²)^p`: the form of every threshold
  and radius of `def:admissible`(iv) and of `δ'_j` ([WL] `lem:tube-thresholds`).
* `CoreLean.WilsonLoop.IsCouplingSequence`: the inequalities of `def:admissible`(ii).
* `CoreLean.WilsonLoop.AdmissibleConstants`: the numbers `β₀`, `c_g`, `γ`, the exponents
  `r ≥ 2`, `p₀`, `p₁ < p₀`, `q₀`, `q₁` and the constants `A₀`, `A₁`, `C^α_0`, `C^α_1` of
  `def:admissible`.
* `CoreLean.WilsonLoop.ParameterSystem`: a system of parameters (`def:parameters`).
* `CoreLean.WilsonLoop.ParameterSystem.IsAdmissible`: the system is admissible with the reference
  couplings `ĝ` (`def:admissible`(i)–(v)).
* `CoreLean.WilsonLoop.AdmissibleConstants.opThreshold`: `δ'_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₁}`.
* `CoreLean.WilsonLoop.AdmissibleConstants.cascadeFactor`,
  `AdmissibleConstants.cascadeThreshold`, `AdmissibleConstants.cascadeBackgroundThreshold`: the
  factor `2^{7+r} L² (log ĝ_l⁻²)^{r_F}` of the cascade and the bounds
  `δ̄_l = 2^{7+r} L² (log ĝ_l⁻²)^{r_F} ε_l` and `ε̄_l = (log ĝ_l⁻²) δ̄_l` of the data with a history
  and of their backgrounds (`lem:cascade-factor`, `prop:history-regular`), with coefficient
  `2^{7+r} L²` (`AdmissibleConstants.cascadeCoeff`) and exponent
  `r_F = r log 4 / log L` (`AdmissibleConstants.cascadeExponent`); the coefficient and the exponent
  as functions of `r` and `L` alone are `cascadeCoeff` and `cascadeExponent`.
* `CoreLean.WilsonLoop.AdmissibleConstants.CascadeFactorBounds`: the bounds
  `eq:cascade-factor-bounds` of `lem:cascade-factor`(ii) at an order.
* `CoreLean.WilsonLoop.CubeSystem.depth`: the depth `max (N₀ + 1, N')` of the operation at the
  order `j`; `CubeSystem.zpow_neg_depthPrime_le`, `CubeSystem.depthPrime_le`,
  `CubeSystem.isDepthStart_depthStart`, `CubeSystem.depthStart_le` characterise its two numbers.

## Main statements

* `couplingThreshold_le_couplingThreshold`: `c g (log g⁻²)^p` increases with `g ≤ e^{-p}`
  (the proof of `lem:cascade-factor`(i)).
* `tendsto_couplingThreshold`: `c g (log g⁻²)^p → 0` as `g → 0⁺`.
* `eventually_couplingThreshold_lt`: a threshold is small against a threshold with a larger
  exponent at small coupling.
* `eventually_exp_le_couplingThreshold`: a threshold `θ = A ĝ (log ĝ⁻²)^p` with `p > 1/2` has
  `e^{-(θ/g)²/C} ≤ θ` at every coupling `g ≤ c ĝ`, for small `ĝ` (Core `thm:small-field-step`).
* `IsCouplingSequence.log_le_two_mul_log`: `log g_l⁻² ≤ 2 log g_n⁻²` for `l ≤ n` with
  `2 (n - l) ≤ (log g_n⁻²)²` (the proof of `lem:cascade-factor`(ii)).
* `IsCouplingSequence.couplingThreshold_le_mul_sqrt`: `τ_n ≤ (1 + β₀) (n - l)^{1/2} τ_l` for
  `l < n`, for a threshold `τ = c g (log g⁻²)^p` (`lem:cascade-factor`(i)).
* `AdmissibleConstants.one_le_cascadeFactor`: the factor of the cascade is at least one.
* `AdmissibleConstants.four_pow_le`: `4^m ≤ 4 x^{r_F}` if `L^m ≤ L x^r`.
* `cascadeExponent_lt_two_mul`, `AdmissibleConstants.cascadeExponent_lt_two_mul`: `r_F < 2r` for
  `L ≥ 3`.
* `AdmissibleConstants.cascadeThreshold_eq_couplingThreshold`,
  `.cascadeBackgroundThreshold_eq_couplingThreshold`: `δ̄_l` and `ε̄_l` are thresholds.
* `AdmissibleConstants.couplingThreshold_le_cascadeThreshold`,
  `.cascadeThreshold_le_cascadeBackgroundThreshold`, `.cascadeThreshold_le_cascadeThreshold`:
  `ε_l ≤ δ̄_l ≤ ε̄_l`, and `δ̄_i ≤ δ̄_l` for `ĝ_i ≤ ĝ_l ≤ e^{-(p₀ + r_F)}`
  (`lem:cascade-factor`(i)).

* `ParameterSystem.IsAdmissible.ref_pos`, `.ref_mono`, `.ref_le_gamma`, `.coupling_pos`: the
  reference couplings are positive, increasing and at most `γ`, and so the couplings are positive.
* `ParameterSystem.IsAdmissible.log_rpow_le_R`, `.R_le_pow`: `R_j` is the smallest power of `L`
  above `(log ĝ_j⁻²)^r`.
* `ParameterSystem.IsAdmissible.log_ref_anti`: `log ĝ_n⁻² ≤ log ĝ_l⁻²` for `l ≤ n`.
* `ParameterSystem.IsAdmissible.ref_zpow_add_le`: `ĝ_l⁻² ≥ ĝ_n⁻² + c_g (n - l)` for `l ≤ n`
  (the remark after `def:admissible`).

## Implementation notes

* The system of parameters carries its numbers as data, with no relation between them: "Here they
  are independent data, and the relations which the theorems need are stated where they are used"
  (the remark after `def:parameters`).  The conditions of `def:parameters` on single numbers are
  fields: `ε_j`, `ϑ_j`, `α_{0,j}`, `α_{1,j}` are positive for `j ≤ k`, and `κ_s ∈ (0, 1]`.  The
  positivity of the couplings `g_j` is not a field, so that the system of a history can be formed
  for every sequence of numbers: it follows from admissibility, `0 < ĝ_j ≤ g_j`
  (`IsAdmissible.coupling_pos`).  The constants `A₀`, `A₁`, `C^α_0`, `C^α_1` are positive
  (`AdmissibleConstants`), as the positivity of the numbers they define requires.
* `IsAdmissible` constrains the scales `j ∈ [k]₀` of the system only; the values of the sequences
  beyond `k` are free.
* **The depth.**  The Core's number `N₀` is the least `N₀ ≥ 2` with `L^{N₀-1} = R_{j-N₀+1}`; it
  reads the cube size of the scale `j - N₀ + 1`, which must be a scale of the system, `N₀ ≤ j + 1`.
  When there is no such `N₀`, `CubeSystem.depthStart` is `0`.  This does not affect the operation:
  by Core `def:treated-components`, a component of the order `n` can be small and old only if
  `h = n - N ≥ 1` and some `N₀` has `2 ≤ N₀ < N` and `L^{N₀-1} = R_{n-N₀+1}`; such an `N₀` has
  `N₀ < N ≤ n - 1`, so that it is a start in the sense of `CubeSystem.IsDepthStart`, and the least
  one is `depthStart`.  The number `N'` ranges over the natural numbers; the Core takes the
  least integer, and the two agree when `(log ĝ_j⁻²)^ν ≥ 1`.
* The scales of the system are those of a torus; the requirement `516 M R_n a_n ≤ ℓ_𝕋` of the
  Core (after the constants of the construction) is a condition on the torus, not on the system,
  and is not part of `IsAdmissible`: it is `CubeSystem.IsConstructionTorus`.

## References

* Core, `def:parameters`, `def:admissible` and the remark after it.
* [WL] `def:tube-parameters`, `lem:tube-thresholds`, `prop:construction-admissible`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The functions of the coupling -/

/-- **The threshold `τ(g) = c g (log g⁻²)^p`** of a coupling `g`: the form of the thresholds
`ε_j`, `δ'_j`, of the radii `α_{0,j}`, `α_{1,j}` (Core, `def:admissible`(iv) and the remark after
it, with `g = ĝ_j`), and of the function `τ` of [WL] `lem:tube-thresholds`. -/
def couplingThreshold (c p g : ℝ) : ℝ := c * g * Real.log (g ^ (-2 : ℤ)) ^ p

/-- A constant factor of a threshold is a factor of its constant. -/
theorem mul_couplingThreshold (a c p g : ℝ) :
    a * couplingThreshold c p g = couplingThreshold (a * c) p g := by
  simp only [couplingThreshold]
  ring

/-- A threshold with a positive constant is positive at a coupling in `(0, 1)`. -/
theorem couplingThreshold_pos {c p g : ℝ} (hc : 0 < c) (hg : 0 < g) (hg1 : g < 1) :
    0 < couplingThreshold c p g :=
  mul_pos (mul_pos hc hg) (Real.rpow_pos_of_pos (Real.log_zpow_neg_two_pos hg hg1) p)

/-- A threshold is nonnegative for `c, g ≥ 0` and `log g⁻² ≥ 0`. -/
theorem couplingThreshold_nonneg {c p g : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hy : 0 ≤ Real.log (g ^ (-2 : ℤ))) : 0 ≤ couplingThreshold c p g :=
  mul_nonneg (mul_nonneg hc hg) (Real.rpow_nonneg hy p)

/-- **A threshold increases with the coupling below `e^{-p}`** (Core, the proof of
`lem:cascade-factor`(i): "The function `x (log x⁻²)^p` is increasing for `x ≤ e^{-p}`"): for
`c ≥ 0` and couplings `0 < g₁ ≤ g₂ < 1` with `g₂ ≤ e^{-p}`, `τ(g₁) ≤ τ(g₂)`.  For `p ≤ 0` the
bound `g₂ ≤ e^{-p}` is no condition.  With `y = log g⁻²`, `g = e^{-y/2}`, and
`(y₁/y₂)^p ≤ e^{p (y₁/y₂ - 1)} ≤ e^{(y₁ - y₂)/2}` for `y₂ ≥ 2p`. -/
theorem couplingThreshold_le_couplingThreshold {c p g₁ g₂ : ℝ} (hc : 0 ≤ c) (hg₁ : 0 < g₁)
    (h₁₂ : g₁ ≤ g₂) (hg₂ : g₂ < 1) (hp : g₂ ≤ Real.exp (-p)) :
    couplingThreshold c p g₁ ≤ couplingThreshold c p g₂ := by
  rw [couplingThreshold, couplingThreshold, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hg₂0 : 0 < g₂ := hg₁.trans_le h₁₂
  rw [Real.log_zpow_neg_two, Real.log_zpow_neg_two]
  set y₁ := -2 * Real.log g₁ with hy₁
  set y₂ := -2 * Real.log g₂ with hy₂
  have hy₂pos : 0 < y₂ := by nlinarith [Real.log_neg hg₂0 hg₂]
  have hy₁₂ : y₂ ≤ y₁ := by nlinarith [Real.log_le_log hg₁ h₁₂]
  have hy₁pos : 0 < y₁ := hy₂pos.trans_le hy₁₂
  rcases le_or_gt p 0 with hp0 | hp0
  · exact mul_le_mul h₁₂ (Real.rpow_le_rpow_of_nonpos hy₂pos hy₁₂ hp0) (by positivity) hg₂0.le
  have h2p : 2 * p ≤ y₂ := by
    have := (Real.log_le_log hg₂0 hp).trans_eq (Real.log_exp _)
    linarith
  have hg (g : ℝ) (hg : 0 < g) : g = Real.exp (-(-2 * Real.log g) / 2) := by
    rw [show -(-2 * Real.log g) / 2 = Real.log g by ring, Real.exp_log hg]
  rw [hg g₁ hg₁, hg g₂ hg₂0, ← hy₁, ← hy₂]
  have hq : (y₁ / y₂) ^ p ≤ Real.exp ((y₁ - y₂) / 2) := by
    calc (y₁ / y₂) ^ p ≤ Real.exp (y₁ / y₂ - 1) ^ p := by
          gcongr
          linarith [Real.add_one_le_exp (y₁ / y₂ - 1)]
      _ = Real.exp (p * (y₁ / y₂ - 1)) := by rw [← Real.exp_mul, mul_comm]
      _ ≤ Real.exp ((y₁ - y₂) / 2) := by
          gcongr
          rw [div_sub_one hy₂pos.ne', mul_div_assoc', div_le_div_iff₀ hy₂pos two_pos]
          nlinarith
  calc Real.exp (-y₁ / 2) * y₁ ^ p = Real.exp (-y₁ / 2) * (y₂ ^ p * (y₁ / y₂) ^ p) := by
        rw [Real.div_rpow hy₁pos.le hy₂pos.le, mul_div_cancel₀ _ (by positivity)]
    _ ≤ Real.exp (-y₁ / 2) * (y₂ ^ p * Real.exp ((y₁ - y₂) / 2)) := by gcongr
    _ = Real.exp (-y₂ / 2) * y₂ ^ p := by
        rw [mul_comm (y₂ ^ p), ← mul_assoc, ← Real.exp_add]
        ring_nf

/-- **A threshold tends to zero with the coupling**: `c g (log g⁻²)^p → 0` as `g → 0⁺`, for all real
`c` and `p`, since a power of the logarithm is negligible against `g⁻¹`.  By this the thresholds
and radii of `def:admissible`(iv) are small when `γ` is ([WL] `app:constants`, stage 6). -/
theorem tendsto_couplingThreshold (c p : ℝ) :
    Tendsto (couplingThreshold c p) (𝓝[>] 0) (𝓝 0) := by
  have h := ((isLittleO_abs_log_rpow_rpow_nhdsGT_zero p neg_one_lt_zero).tendsto_div_nhds_zero
    ).const_mul (c * 2 ^ p)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with g hg
  have hlog : Real.log (g ^ (-2 : ℤ)) = 2 * |Real.log g| := by
    rw [Real.log_zpow_neg_two, abs_of_neg (Real.log_neg hg.1 hg.2)]
    ring
  rw [couplingThreshold, hlog, Real.mul_rpow zero_le_two (abs_nonneg _), Real.rpow_neg_one,
    div_inv_eq_mul]
  ring

/-- **A threshold is small against a threshold with a larger exponent**: for `c' > 0` and `p < q`,
`c g (log g⁻²)^p < c' g (log g⁻²)^q` for all small `g > 0`, since `(log g⁻²)^{q - p} → ∞`.  For
instance the plaquette threshold `ε_n` and the bound `ε̄_n` of the backgrounds are small against the
radii `α_{0,n}`, `α_{1,n}` (Core `prop:chain-membership`(i), `q₀ > p₀ + r_F + 1`). -/
theorem eventually_couplingThreshold_lt (c : ℝ) {c' p q : ℝ} (hc' : 0 < c') (hpq : p < q) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), couplingThreshold c p g < couplingThreshold c' q g := by
  have hy := (tendsto_rpow_atTop (sub_pos.2 hpq)).eventually_gt_atTop (c / c')
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)).eventually hy] with g hg h
  have hx : 0 < Real.log (g ^ (-2 : ℤ)) := Real.log_zpow_neg_two_pos hg.1 hg.2
  set x := Real.log (g ^ (-2 : ℤ))
  have hpos : 0 < g * x ^ p := mul_pos hg.1 (Real.rpow_pos_of_pos hx p)
  calc couplingThreshold c p g = c * (g * x ^ p) := by rw [couplingThreshold, mul_assoc]
    _ < c' * x ^ (q - p) * (g * x ^ p) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀' hc').1 h) hpos
    _ = c' * g * x ^ q := by
        rw [Real.rpow_sub hx]
        field_simp
    _ = couplingThreshold c' q g := rfl

/-- **A threshold `θ = A ĝ (log ĝ⁻²)^p` with `p > 1/2` passes the test of a small step** (Core
`thm:small-field-step`: `e^{-(ε^f/g)²/C₁₁} ≤ ε^f`; [WL] `prop:construction-admissible`) at every
coupling `g ≤ c ĝ`, for all small `ĝ`: `(θ/g)² ≥ (A/c)² (log ĝ⁻²)^{2p}` grows faster than
`log θ⁻¹ ≈ ½ log ĝ⁻²` exactly when `2p > 1`.  For `p ≤ 1/2` it can fail: at `p = 0`, `θ/g` stays
bounded while `θ → 0`. -/
theorem eventually_exp_le_couplingThreshold {A p C c : ℝ} (hA : 0 < A) (hp : 1 / 2 < p)
    (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ ĝ in 𝓝[>] (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ c * ĝ →
      Real.exp (-(couplingThreshold A p ĝ / g) ^ 2 / C) ≤ couplingThreshold A p ĝ := by
  set a := A ^ 2 / (c ^ 2 * C) with ha
  have ha0 : 0 < a := by positivity
  have hlog := Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)
  have hpow : Tendsto (fun g : ℝ ↦ Real.log (g ^ (-2 : ℤ)) ^ (2 * p - 1)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hlog
  filter_upwards [hlog.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop ((1 / 2 + |Real.log A|) / a), self_mem_nhdsWithin]
    with ĝ ht hK (hĝ : 0 < ĝ) g hg hgc
  set t := Real.log (ĝ ^ (-2 : ℤ)) with htdef
  have ht0 : 0 < t := by linarith
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
  have hθ : 0 < couplingThreshold A p ĝ := by unfold couplingThreshold; positivity
  -- `(θ / g)² / C ≥ a t^{2p}`, since `g ≤ c ĝ`
  have h1 : A * t ^ p / c ≤ couplingThreshold A p ĝ / g := by
    rw [couplingThreshold, div_le_div_iff₀ hc hg]
    calc A * t ^ p * g ≤ A * t ^ p * (c * ĝ) := by gcongr
      _ = A * ĝ * t ^ p * c := by ring
  have h2 : a * t ^ (2 * p) ≤ (couplingThreshold A p ĝ / g) ^ 2 / C := by
    have e : a * t ^ (2 * p) = (A * t ^ p / c) ^ 2 / C := by
      rw [ha, div_pow, mul_pow, ← Real.rpow_natCast (t ^ p), ← Real.rpow_mul ht0.le]
      field_simp
      ring_nf
    rw [e]
    gcongr
  -- `a t^{2p} ≥ t/2 + |log A|`, since `t^{2p-1} ≥ (1/2 + |log A|)/a` and `t ≥ 1`
  have h3 : t / 2 + |Real.log A| ≤ a * t ^ (2 * p) := by
    have e : t ^ (2 * p) = t ^ (2 * p - 1) * t := by
      rw [← Real.rpow_add_one ht0.ne']; ring_nf
    have hK' : 1 / 2 + |Real.log A| ≤ a * t ^ (2 * p - 1) := by
      rwa [div_le_iff₀' ha0] at hK
    rw [e, ← mul_assoc]
    nlinarith [abs_nonneg (Real.log A)]
  -- `log θ = log A - t/2 + p log t ≥ log A - t/2`
  have h4 : Real.log A - t / 2 ≤ Real.log (couplingThreshold A p ĝ) := by
    have hlogĝ : Real.log ĝ = -(t / 2) := by
      rw [htdef, Real.log_zpow_neg_two]; ring
    rw [couplingThreshold, Real.log_mul (by positivity) htp.ne', Real.log_mul hA.ne' hĝ.ne',
      hlogĝ, Real.log_rpow ht0]
    nlinarith [Real.log_nonneg ht]
  refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hθ).le
  rw [neg_div]
  linarith [neg_abs_le (Real.log A)]

/-- **The inequalities of Core `def:admissible`(ii)** between the couplings of the scales
`0, …, k`: `g_n ≤ (1 + β₀) (n - m)^{1/2} g_m` and `g_m ≤ (1 + β₀) g_n` for `0 ≤ m < n ≤ k`.  The
Core asks them of the couplings and of the reference couplings. -/
structure IsCouplingSequence (β₀ : ℝ) (k : ℕ) (g : ℕ → ℝ) : Prop where
  /-- `g_n ≤ (1 + β₀) (n - m)^{1/2} g_m`. -/
  le_mul_sqrt_mul : ∀ m n, m < n → n ≤ k → g n ≤ (1 + β₀) * √((n : ℝ) - m) * g m
  /-- `g_m ≤ (1 + β₀) g_n`. -/
  le_mul : ∀ m n, m < n → n ≤ k → g m ≤ (1 + β₀) * g n

/-- The inequalities on the scales `0, …, k` hold on the scales `0, …, k'` for `k' ≤ k`. -/
theorem IsCouplingSequence.mono {β₀ : ℝ} {k k' : ℕ} {g : ℕ → ℝ} (h : IsCouplingSequence β₀ k g)
    (hk : k' ≤ k) : IsCouplingSequence β₀ k' g where
  le_mul_sqrt_mul m n hmn hn := h.le_mul_sqrt_mul m n hmn (hn.trans hk)
  le_mul m n hmn hn := h.le_mul m n hmn (hn.trans hk)

namespace IsCouplingSequence

variable {β₀ : ℝ} {k : ℕ} {g : ℕ → ℝ} (h : IsCouplingSequence β₀ k g) {l n : ℕ}
include h

/-- **`log g_l⁻² ≤ 2 log g_n⁻²` for `l ≤ n` with `2 (n - l) ≤ (log g_n⁻²)²`**, if
`(1 + β₀)² ≤ 2` (Core, the step `x ≤ 2 y_l` in the proof of `lem:cascade-factor`(ii)): with
`y = log g_n⁻²`, `g_n² ≤ 2 (n - l) g_l² ≤ y² g_l² ≤ e^y g_l² = g_n⁻² g_l²`. -/
theorem log_le_two_mul_log (hβ₀ : 0 ≤ β₀) (hβ : β₀ ≤ √2 - 1) (hln : l ≤ n) (hn : n ≤ k)
    (hgl : 0 < g l) (hgn : 0 < g n) (hy : 0 ≤ Real.log (g n ^ (-2 : ℤ)))
    (hs : 2 * ((n - l : ℕ) : ℝ) ≤ Real.log (g n ^ (-2 : ℤ)) ^ 2) :
    Real.log (g l ^ (-2 : ℤ)) ≤ 2 * Real.log (g n ^ (-2 : ℤ)) := by
  rcases hln.eq_or_lt with rfl | hlt
  · linarith
  have hexp := Real.sq_le_exp hy
  rw [Real.exp_log (zpow_pos hgn _)] at hexp
  have hle : g n ^ 2 ≤ g n ^ (-2 : ℤ) * g l ^ 2 :=
    calc g n ^ 2 ≤ ((1 + β₀) * √((n : ℝ) - l) * g l) ^ 2 := by
          gcongr
          exact h.le_mul_sqrt_mul l n hlt hn
      _ = (1 + β₀) ^ 2 * ((n - l : ℕ) : ℝ) * g l ^ 2 := by
          rw [← Nat.cast_sub hln, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ 2 * ((n - l : ℕ) : ℝ) * g l ^ 2 := by
          gcongr
          nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
      _ ≤ g n ^ (-2 : ℤ) * g l ^ 2 := by
          gcongr
          exact hs.trans hexp
  refine (Real.log_le_log (y := (g n ^ (-2 : ℤ)) ^ 2) (zpow_pos hgl _) ?_).trans_eq
    (by rw [Real.log_pow, Nat.cast_ofNat])
  rw [zpow_neg (g l), zpow_ofNat, inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) = g n ^ (-2 : ℤ) * g n ^ 2 := by
        rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (by positivity)]
    _ ≤ g n ^ (-2 : ℤ) * (g n ^ (-2 : ℤ) * g l ^ 2) := by gcongr
    _ = (g n ^ (-2 : ℤ)) ^ 2 * g l ^ 2 := by ring

/-- **`τ_n ≤ (1 + β₀) (n - l)^{1/2} τ_l`** for `l < n ≤ k` and a threshold `τ = c g (log g⁻²)^p`
with `c, p ≥ 0`, if `g_l ≤ g_n` and `log g_n⁻² ≥ 0` (Core `lem:cascade-factor`(i), the second
inequality for each of the three families).  [WL] `lem:tube-thresholds`(ii) for the reference
couplings of a tube follows from it (`Tube.threshold_le_mul_sqrt`). -/
theorem couplingThreshold_le_mul_sqrt {c p : ℝ} (hβ₀ : 0 ≤ β₀) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hln : l < n) (hn : n ≤ k) (hgl : 0 < g l) (hle : g l ≤ g n)
    (hy : 0 ≤ Real.log (g n ^ (-2 : ℤ))) :
    couplingThreshold c p (g n) ≤ (1 + β₀) * √((n : ℝ) - l) * couplingThreshold c p (g l) := by
  have hlog := Real.log_zpow_le_log_zpow_of_nonpos (n := -2) (by norm_num) hgl hle
  calc c * g n * Real.log (g n ^ (-2 : ℤ)) ^ p
      ≤ c * ((1 + β₀) * √((n : ℝ) - l) * g l) * Real.log (g l ^ (-2 : ℤ)) ^ p := by
        gcongr
        exact h.le_mul_sqrt_mul l n hln hn
    _ = (1 + β₀) * √((n : ℝ) - l) * couplingThreshold c p (g l) := by
        rw [couplingThreshold]
        ring

end IsCouplingSequence

/-! ### The constants of an admissible system -/

/-- **The constants of Core `def:admissible`**: `β₀ ∈ (0, √2 - 1]`, `c_g > 0`, `γ > 0`, the
exponents `r ≥ 2`, `p₀`, `p₁ < p₀`, `q₀`, `q₁`, and the constants `A₀`, `A₁`, `C^α_0`, `C^α_1`.
The constants are positive, so that the thresholds and radii which (iv) defines are positive, as
`def:parameters` requires ([WL] Appendix A fixes them positive). -/
structure AdmissibleConstants where
  /-- The constant `β₀` of the inequalities (ii). -/
  β₀ : ℝ
  /-- The lower bound `c_g` on the decrements of `ĝ⁻²` (v). -/
  cg : ℝ
  /-- The bound `γ` on the reference couplings. -/
  γ : ℝ
  /-- The exponent `r` of the cube sizes (iii). -/
  r : ℝ
  /-- The exponent `p₀` of the plaquette threshold. -/
  p₀ : ℝ
  /-- The exponent `p₁` of the threshold `δ'` of the operation. -/
  p₁ : ℝ
  /-- The exponent `q₀` of the radius `α₀`. -/
  q₀ : ℝ
  /-- The exponent `q₁` of the radius `α₁`. -/
  q₁ : ℝ
  /-- The constant `A₀` of the plaquette threshold. -/
  A₀ : ℝ
  /-- The constant `A₁` of the thresholds `ϑ` and `δ'`. -/
  A₁ : ℝ
  /-- The constant `C^α_0` of the radius `α₀`. -/
  Cα₀ : ℝ
  /-- The constant `C^α_1` of the radius `α₁`. -/
  Cα₁ : ℝ
  β₀_pos : 0 < β₀
  β₀_le : β₀ ≤ √2 - 1
  cg_pos : 0 < cg
  γ_pos : 0 < γ
  two_le_r : 2 ≤ r
  p₁_lt_p₀ : p₁ < p₀
  A₀_pos : 0 < A₀
  A₁_pos : 0 < A₁
  Cα₀_pos : 0 < Cα₀
  Cα₁_pos : 0 < Cα₁

namespace AdmissibleConstants

variable (a : AdmissibleConstants)

/-- The exponent `ν = p₀ + q₁ + 7 r + 1` of the number `N'` of the depth (the remark after Core
`def:admissible`; [WL] `def:depth`, `ν_L`). -/
def depthExponent : ℝ := a.p₀ + a.q₁ + 7 * a.r + 1

/-- **The threshold `δ'_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₁}`** of the fluctuation fields of the
operation (the remark after Core `def:admissible`), for the reference couplings `ĝ`. -/
def opThreshold (ĝ : ℕ → ℝ) (j : ℕ) : ℝ := couplingThreshold a.A₁ a.p₁ (ĝ j)

/-! #### The factors of the cascade -/

/-- **The exponent `r_F = r log 4 / log L`** of Core `lem:cascade-factor` (`eq:cascade-factor`), for
the blocking factor `L`: `4^{N₀} ≤ 16 (2 log ĝ⁻²)^{r_F}` for the number `N₀` of the depth. -/
def cascadeExponent (L : ℕ) : ℝ := WilsonLoop.cascadeExponent a.r L

/-- The coefficient `2^{7+r} L²` of the cascade for the admissible system (Core
`lem:cascade-factor`, `eq:cascade-factor`). -/
def cascadeCoeff (L : ℕ) : ℝ := WilsonLoop.cascadeCoeff a.r L

/-- **The factor `2^{7+r} L² (log ĝ_l⁻²)^{r_F}` of the cascade** (Core `lem:cascade-factor`,
`eq:cascade-factor`), for the reference couplings `ĝ`: `δ̄_l` is this factor times `ε_l`
(`cascadeThreshold`), it bounds `2 e^{κ_s} L² 4^{N₀}` (`eq:cascade-factor-bounds`,
`CascadeFactorBounds`), and `eq:relic-data-room` asks the numbers of the relic data to be at most
it. -/
def cascadeFactor (L : ℕ) (ĝ : ℕ → ℝ) (l : ℕ) : ℝ :=
  a.cascadeCoeff L * Real.log (ĝ l ^ (-2 : ℤ)) ^ a.cascadeExponent L

/-- **The bound `δ̄_l = 2^{7+r} L² (log ĝ_l⁻²)^{r_F} ε_l` of the data with a history** (Core
`lem:cascade-factor`, `eq:cascade-factor`), with the plaquette threshold
`ε_l = A₀ ĝ_l (log ĝ_l⁻²)^{p₀}` of `def:admissible`(iv), for the reference couplings `ĝ`: the
number `δ̄_l` of `prop:history-regular`(i), which bounds the plaquettes of the data with a history
in the layer `l`. -/
def cascadeThreshold (L : ℕ) (ĝ : ℕ → ℝ) (l : ℕ) : ℝ :=
  a.cascadeFactor L ĝ l * couplingThreshold a.A₀ a.p₀ (ĝ l)

/-- **The bound `ε̄_l = (log ĝ_l⁻²) δ̄_l`** of the plaquettes of the backgrounds of the data with a
history (Core `lem:cascade-factor`, `eq:cascade-factor`; `prop:history-regular`(ii)). -/
def cascadeBackgroundThreshold (L : ℕ) (ĝ : ℕ → ℝ) (l : ℕ) : ℝ :=
  Real.log (ĝ l ^ (-2 : ℤ)) * a.cascadeThreshold L ĝ l

/-- **The bounds `eq:cascade-factor-bounds` of Core `lem:cascade-factor`(ii)** at an order `n` with
the depth `N` and the start depth `N₀` (`OperationParams.startDepth`, `def:treated-components`),
for the softness `κ_s`: for every `l` with `n - N ≤ l ≤ n`,

`2 e^{κ_s} L² 4^{N₀} ε_l ≤ δ̄_l`,  `δ̄_n ≤ ε̄_l`,  `(1 + β₀) N^{1/2} ≤ log ĝ_l⁻²`.

The Core proves them for `γ ≤ γ_Φ`, at the orders with `n - N ≥ 1` at which `N₀` is defined, and
with `L₀ = 2`, so that the powers `L₀^{2 N₀}` of the thresholds of the cascade are `4^{N₀}`. -/
structure CascadeFactorBounds (L : ℕ) (ĝ : ℕ → ℝ) (κs : ℝ) (N N₀ n : ℕ) : Prop where
  /-- `2 e^{κ_s} L² 4^{N₀} ε_l ≤ δ̄_l`. -/
  mul_couplingThreshold_le : ∀ l, n - N ≤ l → l ≤ n →
    2 * Real.exp κs * (L : ℝ) ^ 2 * 4 ^ N₀ * couplingThreshold a.A₀ a.p₀ (ĝ l) ≤
      a.cascadeThreshold L ĝ l
  /-- `δ̄_n ≤ ε̄_l`. -/
  cascadeThreshold_le : ∀ l, n - N ≤ l → l ≤ n →
    a.cascadeThreshold L ĝ n ≤ a.cascadeBackgroundThreshold L ĝ l
  /-- `(1 + β₀) N^{1/2} ≤ log ĝ_l⁻²`. -/
  sqrt_depth_le : ∀ l, n - N ≤ l → l ≤ n → (1 + a.β₀) * √(N : ℝ) ≤ Real.log (ĝ l ^ (-2 : ℤ))

variable {a}

theorem cascadeExponent_nonneg (L : ℕ) : 0 ≤ a.cascadeExponent L :=
  WilsonLoop.cascadeExponent_nonneg (zero_le_two.trans a.two_le_r) L

/-- `r_F < 2r` for `L ≥ 3`, since `4 < L²` (`WilsonLoop.cascadeExponent_lt_two_mul`). -/
theorem cascadeExponent_lt_two_mul {L : ℕ} (hL : 3 ≤ L) : a.cascadeExponent L < 2 * a.r :=
  WilsonLoop.cascadeExponent_lt_two_mul (two_pos.trans_le a.two_le_r) hL

/-- `r_F ≤ r` for `L ≥ 4` (Core, the proof of `lem:cascade-factor`(ii)). -/
theorem cascadeExponent_le {L : ℕ} (hL : 4 ≤ L) : a.cascadeExponent L ≤ a.r :=
  WilsonLoop.cascadeExponent_le (zero_le_two.trans a.two_le_r) hL

/-- **`4^m ≤ 4 x^{r_F}` if `L^m ≤ L x^r`** (Core, the proof of `lem:cascade-factor`(ii), with
`L^{N₀-1} = R < L x^r`): the power `log 4 / log L` of the inequality. -/
theorem four_pow_le {L m : ℕ} (hL : 1 < L) {x : ℝ} (hx : 0 ≤ x)
    (h : (L : ℝ) ^ m ≤ L * x ^ a.r) : (4 : ℝ) ^ m ≤ 4 * x ^ a.cascadeExponent L := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have h4 : (L : ℝ) ^ (Real.log 4 / Real.log L) = 4 :=
    Real.rpow_logb hL₀ (by exact_mod_cast hL.ne') (by norm_num)
  calc (4 : ℝ) ^ m = ((L : ℝ) ^ m) ^ (Real.log 4 / Real.log L) := by
        rw [← Real.rpow_pow_comm hL₀.le, h4]
    _ ≤ (L * x ^ a.r) ^ (Real.log 4 / Real.log L) :=
        Real.rpow_le_rpow (by positivity) h
          (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_natCast_nonneg L))
    _ = 4 * x ^ a.cascadeExponent L := by
        rw [Real.mul_rpow hL₀.le (Real.rpow_nonneg hx _), h4, ← Real.rpow_mul hx,
          cascadeExponent, WilsonLoop.cascadeExponent, mul_div_assoc]

variable {L : ℕ} {ĝ : ℕ → ℝ} {l : ℕ}

/-- The coefficient of Core `eq:cascade-factor` is at least one. -/
theorem one_le_cascadeCoeff (hL : 1 ≤ L) : 1 ≤ a.cascadeCoeff L :=
  WilsonLoop.one_le_cascadeCoeff (zero_le_two.trans a.two_le_r) hL

/-- The factor `2^{7+r} L² (log ĝ_l⁻²)^{r_F}` of the cascade is at least one, for `L ≥ 1` and
`log ĝ_l⁻² ≥ 1`. -/
theorem one_le_cascadeFactor (hL : 1 ≤ L) (hy : 1 ≤ Real.log (ĝ l ^ (-2 : ℤ))) :
    1 ≤ a.cascadeFactor L ĝ l :=
  one_le_mul_of_one_le_of_one_le (a.one_le_cascadeCoeff hL)
    (Real.one_le_rpow hy (cascadeExponent_nonneg L))

/-- **`δ̄_l` is a threshold of the form `c ĝ_l (log ĝ_l⁻²)^p`**, with `c = 2^{7+r} L² A₀` and
`p = p₀ + r_F`. -/
theorem cascadeThreshold_eq_couplingThreshold (hg : 0 < ĝ l) (hg1 : ĝ l < 1) :
    a.cascadeThreshold L ĝ l =
      couplingThreshold (a.cascadeCoeff L * a.A₀) (a.p₀ + a.cascadeExponent L)
        (ĝ l) := by
  rw [cascadeThreshold, cascadeFactor, couplingThreshold, couplingThreshold,
    Real.rpow_add (Real.log_zpow_neg_two_pos hg hg1)]
  ring

/-- **`ε̄_l` is a threshold of the form `c ĝ_l (log ĝ_l⁻²)^p`**, with `c = 2^{7+r} L² A₀` and
`p = p₀ + r_F + 1`. -/
theorem cascadeBackgroundThreshold_eq_couplingThreshold (hg : 0 < ĝ l) (hg1 : ĝ l < 1) :
    a.cascadeBackgroundThreshold L ĝ l =
      couplingThreshold (a.cascadeCoeff L * a.A₀) (a.p₀ + a.cascadeExponent L + 1)
        (ĝ l) := by
  rw [cascadeBackgroundThreshold, cascadeThreshold_eq_couplingThreshold hg hg1, couplingThreshold,
    couplingThreshold, Real.rpow_add_one (Real.log_zpow_neg_two_pos hg hg1).ne']
  ring

/-- `δ̄_l > 0` at a coupling in `(0, 1)`, for `L ≥ 1`. -/
theorem cascadeThreshold_pos (hL : 1 ≤ L) (hg : 0 < ĝ l) (hg1 : ĝ l < 1) :
    0 < a.cascadeThreshold L ĝ l := by
  rw [cascadeThreshold_eq_couplingThreshold hg hg1]
  exact couplingThreshold_pos (mul_pos (zero_lt_one.trans_le (a.one_le_cascadeCoeff hL)) a.A₀_pos)
    hg hg1

/-- `ε̄_l > 0` at a coupling in `(0, 1)`, for `L ≥ 1`. -/
theorem cascadeBackgroundThreshold_pos (hL : 1 ≤ L) (hg : 0 < ĝ l) (hg1 : ĝ l < 1) :
    0 < a.cascadeBackgroundThreshold L ĝ l :=
  mul_pos (Real.log_zpow_neg_two_pos hg hg1) (a.cascadeThreshold_pos hL hg hg1)

/-- **`ε_l ≤ δ̄_l`** (Core `lem:cascade-factor`(i)), for `L ≥ 1` and `log ĝ_l⁻² ≥ 1`. -/
theorem couplingThreshold_le_cascadeThreshold (hL : 1 ≤ L) (hg : 0 < ĝ l)
    (hy : 1 ≤ Real.log (ĝ l ^ (-2 : ℤ))) :
    couplingThreshold a.A₀ a.p₀ (ĝ l) ≤ a.cascadeThreshold L ĝ l :=
  le_mul_of_one_le_left (couplingThreshold_nonneg a.A₀_pos.le hg.le (zero_le_one.trans hy))
    (one_le_cascadeFactor hL hy)

/-- **`δ̄_l ≤ ε̄_l`** (Core `lem:cascade-factor`(i)), for `L ≥ 1` and `log ĝ_l⁻² ≥ 1`. -/
theorem cascadeThreshold_le_cascadeBackgroundThreshold (hL : 1 ≤ L) (hg : 0 < ĝ l)
    (hy : 1 ≤ Real.log (ĝ l ^ (-2 : ℤ))) :
    a.cascadeThreshold L ĝ l ≤ a.cascadeBackgroundThreshold L ĝ l :=
  le_mul_of_one_le_left ((couplingThreshold_nonneg a.A₀_pos.le hg.le (zero_le_one.trans hy)).trans
    (couplingThreshold_le_cascadeThreshold hL hg hy)) hy

/-- **`δ̄` increases with the reference coupling** (Core `lem:cascade-factor`(i), `e_i ≤ e_l` for
the family `δ̄`): for `0 < ĝ_i ≤ ĝ_l < 1` with `ĝ_l ≤ e^{-(p₀ + r_F)}`, `δ̄_i ≤ δ̄_l`.  The Core
asks `γ ≤ e^{-p₀-r_F-1}`, which gives this bound at every coupling `ĝ_l ≤ γ`. -/
theorem cascadeThreshold_le_cascadeThreshold {i : ℕ} (hL : 1 ≤ L) (hg : 0 < ĝ i)
    (hil : ĝ i ≤ ĝ l) (hg1 : ĝ l < 1) (hγ : ĝ l ≤ Real.exp (-(a.p₀ + a.cascadeExponent L))) :
    a.cascadeThreshold L ĝ i ≤ a.cascadeThreshold L ĝ l := by
  rw [cascadeThreshold_eq_couplingThreshold hg (hil.trans_lt hg1),
    cascadeThreshold_eq_couplingThreshold (hg.trans_le hil) hg1]
  exact couplingThreshold_le_couplingThreshold
    (mul_nonneg (zero_le_one.trans (a.one_le_cascadeCoeff hL)) a.A₀_pos.le) hg hil hg1 hγ

/-- **`ε̄` increases with the reference coupling** (Core `lem:cascade-factor`(i), `e_i ≤ e_l` for
the family `ε̄`): for `0 < ĝ_i ≤ ĝ_l < 1` with `ĝ_l ≤ e^{-(p₀ + r_F + 1)}`, `ε̄_i ≤ ε̄_l`, as
`ε̄ = c ĝ (log ĝ⁻²)^{p₀ + r_F + 1}` (`cascadeBackgroundThreshold_eq_couplingThreshold`); the
family `δ̄` has `cascadeThreshold_le_cascadeThreshold`. -/
theorem cascadeBackgroundThreshold_le_cascadeBackgroundThreshold {i : ℕ} (hL : 1 ≤ L) (hg : 0 < ĝ i)
    (hil : ĝ i ≤ ĝ l) (hg1 : ĝ l < 1)
    (hγ : ĝ l ≤ Real.exp (-(a.p₀ + a.cascadeExponent L + 1))) :
    a.cascadeBackgroundThreshold L ĝ i ≤ a.cascadeBackgroundThreshold L ĝ l := by
  rw [cascadeBackgroundThreshold_eq_couplingThreshold hg (hil.trans_lt hg1),
    cascadeBackgroundThreshold_eq_couplingThreshold (hg.trans_le hil) hg1]
  exact couplingThreshold_le_couplingThreshold
    (mul_nonneg (zero_le_one.trans (a.one_le_cascadeCoeff hL)) a.A₀_pos.le) hg hil hg1 hγ

end AdmissibleConstants

/-! ### Systems of parameters -/

/-- **A system of parameters** (Core, `def:parameters`): the cubes (`CubeSystem`: the torus, the
powers `M`, `M₂` and `R_j` of `L`), for each scale `j` the coupling `g_j`, the threshold `ε_j` of
the plaquettes, the threshold `ϑ_j` of the deviation and of the fluctuation field, and the radii
`α_{0,j}`, `α_{1,j}` of the spaces of pairs, and the softness `κ_s ∈ (0, 1]`.  The thresholds and
the radii of the scales `j ≤ k` are positive.  The numbers are independent data; admissibility
(`ParameterSystem.IsAdmissible`) relates them, and gives the positivity of the couplings. -/
structure ParameterSystem extends CubeSystem where
  /-- The couplings `g_j`. -/
  coupling : ℕ → ℝ
  /-- The thresholds `ε_j` of the plaquette tests. -/
  ε : ℕ → ℝ
  /-- The thresholds `ϑ_j` of the deviation and of the fluctuation fields. -/
  ϑ : ℕ → ℝ
  /-- The radii `α_{0,j}` of the spaces of pairs. -/
  α₀ : ℕ → ℝ
  /-- The radii `α_{1,j}` of the spaces of pairs. -/
  α₁ : ℕ → ℝ
  /-- The softness `κ_s` of the test functions. -/
  κs : ℝ
  /-- `ε_j > 0`. -/
  ε_pos : ∀ j ≤ k, 0 < ε j
  /-- `ϑ_j > 0`. -/
  ϑ_pos : ∀ j ≤ k, 0 < ϑ j
  /-- `α_{0,j} > 0`. -/
  α₀_pos : ∀ j ≤ k, 0 < α₀ j
  /-- `α_{1,j} > 0`. -/
  α₁_pos : ∀ j ≤ k, 0 < α₁ j
  κs_pos : 0 < κs
  κs_le_one : κs ≤ 1

namespace ParameterSystem

/-- **An admissible system of parameters** (Core, `def:admissible`): with reference couplings
`0 < ĝ_0 ≤ ĝ_1 ≤ ⋯ ≤ ĝ_k ≤ γ`, for `0 ≤ m < n ≤ k` and `j ∈ [k]₀`,

* (i) `ĝ_j ≤ g_j ≤ (3/2)^{1/2} ĝ_j`;
* (ii) `g_n ≤ (1 + β₀) (n - m)^{1/2} g_m` and `g_m ≤ (1 + β₀) g_n`, and the same for the `ĝ`;
* (iii) `R_j` is the smallest power of `L` which is at least `(log ĝ_j⁻²)^r`;
* (iv) `ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}`, `ϑ_j = (A₁/A₀) ε_j`, `α_{0,j} = C^α_0 ĝ_j (log ĝ_j⁻²)^{q₀}`
  and `α_{1,j} = C^α_1 ĝ_j (log ĝ_j⁻²)^{q₁}`;
* (v) `ĝ_l⁻² - ĝ_{l+1}⁻² ≥ c_g` for `0 ≤ l < k`. -/
structure IsAdmissible (a : AdmissibleConstants) (P : ParameterSystem) (ĝ : ℕ → ℝ) : Prop where
  /-- `ĝ_0 > 0`. -/
  ref_zero_pos : 0 < ĝ 0
  /-- `ĝ_j ≤ ĝ_{j+1}`. -/
  ref_le_ref_succ : ∀ j < P.k, ĝ j ≤ ĝ (j + 1)
  /-- `ĝ_k ≤ γ`. -/
  ref_k_le_gamma : ĝ P.k ≤ a.γ
  /-- (i) `ĝ_j ≤ g_j`. -/
  ref_le_coupling : ∀ j ≤ P.k, ĝ j ≤ P.coupling j
  /-- (i) `g_j ≤ (3/2)^{1/2} ĝ_j`. -/
  coupling_le_ref : ∀ j ≤ P.k, P.coupling j ≤ √(3 / 2) * ĝ j
  /-- (ii) for the couplings. -/
  isCouplingSequence : IsCouplingSequence a.β₀ P.k P.coupling
  /-- (ii) for the reference couplings. -/
  isCouplingSequence_ref : IsCouplingSequence a.β₀ P.k ĝ
  /-- (iii) `R_j` is the smallest power of `L` which is at least `(log ĝ_j⁻²)^r`. -/
  isLeast_R : ∀ j ≤ P.k, IsLeast {R : ℝ | (∃ e : ℕ, R = (P.L : ℝ) ^ e) ∧
    Real.log (ĝ j ^ (-2 : ℤ)) ^ a.r ≤ R} (P.R j : ℝ)
  /-- (iv) `ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}`. -/
  ε_eq : ∀ j ≤ P.k, P.ε j = couplingThreshold a.A₀ a.p₀ (ĝ j)
  /-- (iv) `ϑ_j = (A₁/A₀) ε_j`. -/
  ϑ_eq : ∀ j ≤ P.k, P.ϑ j = a.A₁ / a.A₀ * P.ε j
  /-- (iv) `α_{0,j} = C^α_0 ĝ_j (log ĝ_j⁻²)^{q₀}`. -/
  α₀_eq : ∀ j ≤ P.k, P.α₀ j = couplingThreshold a.Cα₀ a.q₀ (ĝ j)
  /-- (iv) `α_{1,j} = C^α_1 ĝ_j (log ĝ_j⁻²)^{q₁}`. -/
  α₁_eq : ∀ j ≤ P.k, P.α₁ j = couplingThreshold a.Cα₁ a.q₁ (ĝ j)
  /-- (v) `ĝ_l⁻² - ĝ_{l+1}⁻² ≥ c_g`. -/
  cg_le : ∀ l < P.k, a.cg ≤ ĝ l ^ (-2 : ℤ) - ĝ (l + 1) ^ (-2 : ℤ)

namespace IsAdmissible

variable {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ} (h : P.IsAdmissible a ĝ)
include h

/-- The reference couplings increase on the scales of the system. -/
theorem ref_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.k) : ĝ i ≤ ĝ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.ref_le_ref_succ j (by omega))

/-- The reference couplings are positive. -/
theorem ref_pos {j : ℕ} (hj : j ≤ P.k) : 0 < ĝ j :=
  h.ref_zero_pos.trans_le (h.ref_mono (Nat.zero_le j) hj)

/-- The reference couplings are at most `γ`. -/
theorem ref_le_gamma {j : ℕ} (hj : j ≤ P.k) : ĝ j ≤ a.γ :=
  (h.ref_mono hj le_rfl).trans h.ref_k_le_gamma

/-- The couplings are positive (Core, `def:parameters`): `0 < ĝ_j ≤ g_j`. -/
theorem coupling_pos {j : ℕ} (hj : j ≤ P.k) : 0 < P.coupling j :=
  (h.ref_pos hj).trans_le (h.ref_le_coupling j hj)

/-- (iii) `(log ĝ_j⁻²)^r ≤ R_j`. -/
theorem log_rpow_le_R {j : ℕ} (hj : j ≤ P.k) : Real.log (ĝ j ^ (-2 : ℤ)) ^ a.r ≤ P.R j :=
  (h.isLeast_R j hj).1.2

/-- (iii) `R_j ≤ L^e` for every power `L^e ≥ (log ĝ_j⁻²)^r`. -/
theorem R_le_pow {j : ℕ} (hj : j ≤ P.k) {e : ℕ}
    (he : Real.log (ĝ j ^ (-2 : ℤ)) ^ a.r ≤ (P.L : ℝ) ^ e) : (P.R j : ℝ) ≤ (P.L : ℝ) ^ e :=
  (h.isLeast_R j hj).2 ⟨⟨e, rfl⟩, he⟩

/-- `ĝ_l⁻² ≥ ĝ_n⁻² + c_g (n - l)` for `l ≤ n ≤ k` (the remark after Core `def:admissible`). -/
theorem ref_zpow_add_le {l n : ℕ} (hln : l ≤ n) (hn : n ≤ P.k) :
    ĝ n ^ (-2 : ℤ) + a.cg * ((n : ℝ) - l) ≤ ĝ l ^ (-2 : ℤ) := by
  induction n, hln using Nat.le_induction with
  | base => simp
  | succ n hln ih =>
    have h1 := ih (by omega)
    have h2 := h.cg_le n (by omega)
    push_cast
    linarith

/-- `log ĝ_n⁻² ≤ log ĝ_l⁻²` for `l ≤ n ≤ k` (Core, the proof of `lem:cascade-factor`: "these numbers
do not increase with `l`"). -/
theorem log_ref_anti {l n : ℕ} (hln : l ≤ n) (hn : n ≤ P.k) :
    Real.log (ĝ n ^ (-2 : ℤ)) ≤ Real.log (ĝ l ^ (-2 : ℤ)) :=
  Real.log_zpow_le_log_zpow_of_nonpos (by norm_num) (h.ref_pos (hln.trans hn))
    (h.ref_mono hln hn)

end IsAdmissible

end ParameterSystem

namespace CubeSystem

/-! ### The torus of the construction -/

/-- **The torus is large for the construction** (Core `thm:step-density`, `thm:r-operation`,
`thm:inductive`, and the requirement after the constants of the construction): `20 M a_k < ℓ_𝕋`
and `516 M R_i a_i ≤ ℓ_𝕋` for `i ≤ k`, for the block size `M = L^{e_M}` of the labels.  In the
units of `a₀`, `a_i = L^i` and `ℓ_𝕋` is the number of sites per side.  For the run of a tube this
is `ParameterConstants.TubeSetting.IsOperationNumbers.isConstructionTorus`. -/
structure IsConstructionTorus (C : CubeSystem) : Prop where
  /-- `20 M a_k < ℓ_𝕋`. -/
  twenty_mul_lt_size : 20 * C.M * C.L ^ C.k < C.size
  /-- `516 M R_i a_i ≤ ℓ_𝕋` for `i ≤ k`. -/
  le_size : ∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size

/-! ### The depth of the operation -/

variable (C : CubeSystem)

/-- **`N₀` starts the depth at the order `j`** (the remark after Core `def:admissible`):
`N₀ ≥ 2`, the scale `j - N₀ + 1` is a scale of the system, and `L^{N₀-1} = R_{j-N₀+1}`. -/
def IsDepthStart (j N₀ : ℕ) : Prop :=
  2 ≤ N₀ ∧ N₀ ≤ j + 1 ∧ C.L ^ (N₀ - 1) = C.R (j + 1 - N₀)

/-- The number `N₀` of the depth at the order `j`: the least `N₀ ≥ 2` with `L^{N₀-1} = R_{j-N₀+1}`,
and `0` if there is none (see the module docstring). -/
def depthStart (j : ℕ) : ℕ := sInf {N₀ | C.IsDepthStart j N₀}

/-- The number `N'` of the depth at the order `j`: the least `N` with
`L^{-N} ≤ (log ĝ_j⁻²)^{-ν}`, `ν = p₀ + q₁ + 7 r + 1`, and `0` if there is none. -/
def depthPrime (a : AdmissibleConstants) (ĝ : ℕ → ℝ) (j : ℕ) : ℕ :=
  sInf {N : ℕ | (C.L : ℝ) ^ (-(N : ℤ)) ≤ Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent)}

/-- **The depth of the operation at the order `j`** (the remark after Core `def:admissible`): the
larger of `N₀ + 1` and `N'`. -/
def depth (a : AdmissibleConstants) (ĝ : ℕ → ℝ) (j : ℕ) : ℕ :=
  max (C.depthStart j + 1) (C.depthPrime a ĝ j)

variable {C}

/-- `L^{N₀-1} = R_{j-N₀+1}` iff `N₀ - 1 = e_R(j - N₀ + 1)`. -/
theorem pow_eq_R_iff {N₀ i : ℕ} : C.L ^ (N₀ - 1) = C.R i ↔ N₀ - 1 = C.eR i :=
  Nat.pow_right_inj C.toScales.one_lt_L

/-- The least start is a start, if there is one. -/
theorem isDepthStart_depthStart {j : ℕ} (h : ∃ N₀, C.IsDepthStart j N₀) :
    C.IsDepthStart j (C.depthStart j) :=
  Nat.sInf_mem (s := {N₀ | C.IsDepthStart j N₀}) h

/-- The least start is at most every start. -/
theorem depthStart_le {j N₀ : ℕ} (h : C.IsDepthStart j N₀) : C.depthStart j ≤ N₀ :=
  Nat.sInf_le h

/-- For a positive logarithm, `L^{-N} ≤ (log ĝ_j⁻²)^{-ν}` iff `(log ĝ_j⁻²)^ν ≤ L^N`. -/
theorem zpow_neg_le_rpow_neg_iff {x ν : ℝ} (hx : 0 < x) {N : ℕ} :
    (C.L : ℝ) ^ (-(N : ℤ)) ≤ x ^ (-ν) ↔ x ^ ν ≤ (C.L : ℝ) ^ N := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.toScales.L_pos
  rw [zpow_neg, zpow_natCast, Real.rpow_neg hx.le]
  exact inv_le_inv₀ (pow_pos hL N) (Real.rpow_pos_of_pos hx ν)

variable (a : AdmissibleConstants) (ĝ : ℕ → ℝ) {j : ℕ}

/-- For a positive logarithm some `N` has `L^{-N} ≤ (log ĝ_j⁻²)^{-ν}`. -/
theorem exists_zpow_neg_le (hlog : 0 < Real.log (ĝ j ^ (-2 : ℤ))) :
    ∃ N : ℕ, (C.L : ℝ) ^ (-(N : ℤ)) ≤ Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Real.log (ĝ j ^ (-2 : ℤ)) ^ a.depthExponent)
    (by exact_mod_cast C.toScales.one_lt_L : (1 : ℝ) < C.L)
  exact ⟨N, (zpow_neg_le_rpow_neg_iff hlog).2 hN.le⟩

variable {a ĝ}

/-- **`L^{-N'} ≤ (log ĝ_j⁻²)^{-ν}`**, the defining property of `N'`, if some `N` has it. -/
theorem zpow_neg_depthPrime_le
    (h : ∃ N : ℕ, (C.L : ℝ) ^ (-(N : ℤ)) ≤ Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent)) :
    (C.L : ℝ) ^ (-(C.depthPrime a ĝ j : ℤ)) ≤
      Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent) :=
  Nat.sInf_mem (s := {N : ℕ | (C.L : ℝ) ^ (-(N : ℤ)) ≤
    Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent)}) h

/-- `N'` is at most every `N` with `L^{-N} ≤ (log ĝ_j⁻²)^{-ν}`. -/
theorem depthPrime_le {N : ℕ}
    (h : (C.L : ℝ) ^ (-(N : ℤ)) ≤ Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent)) :
    C.depthPrime a ĝ j ≤ N :=
  Nat.sInf_le h

/-- `N₀ + 1 ≤ N_j`. -/
theorem depthStart_succ_le_depth : C.depthStart j + 1 ≤ C.depth a ĝ j :=
  le_max_left _ _

/-- `N' ≤ N_j`. -/
theorem depthPrime_le_depth : C.depthPrime a ĝ j ≤ C.depth a ĝ j :=
  le_max_right _ _

/-- The depth is the larger of `N₀ + 1` and `N'`. -/
theorem depth_eq_max : C.depth a ĝ j = max (C.depthStart j + 1) (C.depthPrime a ĝ j) :=
  rfl

end CubeSystem

end WilsonLoop

end CoreLean
