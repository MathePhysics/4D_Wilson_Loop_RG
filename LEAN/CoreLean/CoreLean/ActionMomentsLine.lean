module

public import CoreLean.ActionSymbolZero

@[expose] public section

/-! # Moments from the expansion of the transform along a line

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:action-coefficient`, "The moments in infinite volume": "By Taylor's
formula `F_{μν}(q)` is the sum of a polynomial of degree at most two and of `O(|q|³)`, and a polynomial of degree at most
two which is `o(|q|²)` vanishes, as its restriction to every line through `0` shows."

The transform is taken on finite tori and the expansion on lines is elementary: for a finite sum
`F(t) = Σ_xP(x)e^{−itw(x)}`, `|e^{−is} − (1 − is − s²/2)| ⩽ 4|s|³` (`exp_taylor_bound`) gives
`|F(t) − (M₀ − itM₁ − ½t²M₂)| ⩽ 4|t|³Σ_x|P(x)||w(x)|³` with the moments `M_i = Σ_xP(x)w(x)^i` (`line_expansion`). If
such expansions hold along `t_k → 0`, `t_k ≠ 0`, with moments `M_{i,k}` which converge to `m_i` faster than `t_k²`,
and `F_k(t_k)/t_k² → c`, then `m₀ = 0`, `m₁ = 0`, `m₂ = −2c` (`coeffs_of_expansion`).
* `exp_taylor_bound`, `line_expansion`, `coeffs_of_expansion`. -/

open Real Complex Filter Topology Finset

noncomputable section

namespace CoreLean
namespace ActionMoments

/-- `|e^{−is} − (1 − is − s²/2)| ⩽ 4|s|³`. -/
lemma exp_taylor_bound (s : ℝ) :
    ‖Complex.exp (-(I * s)) - (1 - I * s - (s : ℂ) ^ 2 / 2)‖ ≤ 4 * |s| ^ 3 := by
  set x : ℂ := -(I * s) with hxd
  have hx : ‖x‖ = |s| := by rw [hxd, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt |s| 1 with h | h
  · have e : (1 - I * s - (s : ℂ) ^ 2 / 2) = ∑ m ∈ range 3, x ^ m / (m.factorial : ℂ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hxd]
      norm_num [Nat.factorial]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e]
    have hb := Complex.exp_bound (x := x) (by rw [hx]; exact h) (n := 3) (by norm_num)
    rw [hx] at hb
    refine hb.trans ?_
    norm_num [Nat.factorial]
    nlinarith [pow_nonneg (abs_nonneg s) 3]
  · have h1 : ‖Complex.exp x‖ = 1 := by
      rw [Complex.norm_exp, hxd]; simp
    have h2 : ‖1 - I * s - (s : ℂ) ^ 2 / 2‖ ≤ 1 + |s| + s ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans ?_) ?_
      · rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
    have ha : |s| ≤ |s| ^ 2 := by nlinarith
    have hb : |s| ^ 2 ≤ |s| ^ 3 := by nlinarith [sq_nonneg |s|]
    have hc : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    calc ‖Complex.exp x - (1 - I * s - (s : ℂ) ^ 2 / 2)‖ ≤ ‖Complex.exp x‖ + ‖1 - I * s - (s : ℂ) ^ 2 / 2‖ :=
          norm_sub_le _ _
      _ ≤ 1 + (1 + |s| + s ^ 2 / 2) := by rw [h1]; linarith
      _ ≤ 4 * |s| ^ 3 := by nlinarith

/-- **The second-order expansion of a finite trigonometric sum along a line.** -/
lemma line_expansion {ι : Type*} (s : Finset ι) (P : ι → ℂ) (w : ι → ℝ) (t : ℝ) :
    ‖∑ x ∈ s, P x * Complex.exp (-(I * ((t * w x : ℝ) : ℂ))) -
        (∑ x ∈ s, P x - I * t * ∑ x ∈ s, P x * w x - (t : ℂ) ^ 2 / 2 * ∑ x ∈ s, P x * (w x : ℂ) ^ 2)‖ ≤
      4 * |t| ^ 3 * ∑ x ∈ s, ‖P x‖ * |w x| ^ 3 := by
  have e : ∑ x ∈ s, P x * Complex.exp (-(I * ((t * w x : ℝ) : ℂ))) -
      (∑ x ∈ s, P x - I * t * ∑ x ∈ s, P x * w x - (t : ℂ) ^ 2 / 2 * ∑ x ∈ s, P x * (w x : ℂ) ^ 2) =
      ∑ x ∈ s, P x * (Complex.exp (-(I * ((t * w x : ℝ) : ℂ))) -
        (1 - I * ((t * w x : ℝ) : ℂ) - ((t * w x : ℝ) : ℂ) ^ 2 / 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; ring
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  calc ‖P x‖ * ‖Complex.exp (-(I * ((t * w x : ℝ) : ℂ))) - (1 - I * ((t * w x : ℝ) : ℂ) -
        ((t * w x : ℝ) : ℂ) ^ 2 / 2)‖ ≤ ‖P x‖ * (4 * |t * w x| ^ 3) :=
        mul_le_mul_of_nonneg_left (exp_taylor_bound _) (norm_nonneg _)
    _ = 4 * |t| ^ 3 * (‖P x‖ * |w x| ^ 3) := by rw [abs_mul, mul_pow]; ring

/-- **The coefficients of an expansion along `t_k → 0`.** -/
lemma coeffs_of_expansion {a M0 M1 M2 : ℕ → ℂ} {t : ℕ → ℝ} {c m0 m1 m2 : ℂ} {K : ℝ}
    (ht : Tendsto t atTop (𝓝[≠] 0))
    (hexp : ∀ k, ‖a k - (M0 k - I * t k * M1 k - (t k : ℂ) ^ 2 / 2 * M2 k)‖ ≤ K * |t k| ^ 3)
    (hM : Tendsto (fun k => (‖M0 k - m0‖ + ‖M1 k - m1‖ + ‖M2 k - m2‖) / t k ^ 2) atTop (𝓝 0))
    (ha : Tendsto (fun k => a k / (t k : ℂ) ^ 2) atTop (𝓝 c)) :
    m0 = 0 ∧ m1 = 0 ∧ m2 = -2 * c := by
  have ht0 : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have htne : ∀ᶠ k in atTop, t k ≠ 0 := ht (self_mem_nhdsWithin)
  have htc : Tendsto (fun k => (t k : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp ht0
    rw [Complex.ofReal_zero] at h
    exact h
  -- the remainder `R_k = a_k − (m₀ − it_km₁ − ½t_k²m₂)` is `o(t_k²)`
  set R : ℕ → ℂ := fun k => a k - (m0 - I * t k * m1 - (t k : ℂ) ^ 2 / 2 * m2) with hR
  have hRt : Tendsto (fun k => R k / (t k : ℂ) ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : Tendsto (fun k => K * |t k| + (1 + |t k| + t k ^ 2) *
        ((‖M0 k - m0‖ + ‖M1 k - m1‖ + ‖M2 k - m2‖) / t k ^ 2)) atTop (𝓝 (K * |0| + (1 + |0| + 0 ^ 2) * 0)) :=
      ((ht0.abs.const_mul K).add (((tendsto_const_nhds.add ht0.abs).add (ht0.pow 2)).mul hM))
    simp only [abs_zero, mul_zero, add_zero] at hbd
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hbd
    filter_upwards [htne] with k hk
    have hk2 : 0 < t k ^ 2 := by positivity
    have hE : ‖R k‖ ≤ K * |t k| ^ 3 + (‖M0 k - m0‖ + |t k| * ‖M1 k - m1‖ + t k ^ 2 / 2 * ‖M2 k - m2‖) := by
      have e : R k = (a k - (M0 k - I * t k * M1 k - (t k : ℂ) ^ 2 / 2 * M2 k)) +
          ((M0 k - m0) - I * t k * (M1 k - m1) - (t k : ℂ) ^ 2 / 2 * (M2 k - m2)) := by
        simp only [hR]; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (hexp k) ?_)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
    have hE0 : 0 ≤ ‖M0 k - m0‖ + ‖M1 k - m1‖ + ‖M2 k - m2‖ := by positivity
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_le_iff₀ hk2]
    have h1 : |t k| ^ 3 = |t k| * t k ^ 2 := by rw [pow_succ, sq_abs]; ring
    have h2 : (1 + |t k| + t k ^ 2) * ((‖M0 k - m0‖ + ‖M1 k - m1‖ + ‖M2 k - m2‖) / t k ^ 2) * t k ^ 2 =
        (1 + |t k| + t k ^ 2) * (‖M0 k - m0‖ + ‖M1 k - m1‖ + ‖M2 k - m2‖) := by field_simp
    rw [add_mul, mul_assoc K, ← h1, h2]
    have := norm_nonneg (M0 k - m0); have := norm_nonneg (M1 k - m1); have := norm_nonneg (M2 k - m2)
    have := abs_nonneg (t k)
    nlinarith [sq_nonneg (t k)]
  -- `(m₀ − it_km₁ − ½t_k²m₂)/t_k² → c`
  have hg : Tendsto (fun k => (m0 - I * t k * m1 - (t k : ℂ) ^ 2 / 2 * m2) / (t k : ℂ) ^ 2) atTop (𝓝 c) := by
    have := ha.sub hRt
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [hR]; ring
  -- `m₀ = 0`
  have h0 : m0 = 0 := by
    have h := hg.mul (htc.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at h
    have h' : Tendsto (fun k => m0 - I * t k * m1 - (t k : ℂ) ^ 2 / 2 * m2) atTop (𝓝 (m0 - I * 0 * m1 - 0 ^ 2 / 2 * m2)) :=
      ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul htc).mul tendsto_const_nhds)).sub
        (((htc.pow 2).div_const 2).mul tendsto_const_nhds))
    simp only [mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero, zero_div] at h'
    refine tendsto_nhds_unique h' (h.congr' ?_)
    filter_upwards [htne] with k hk
    have : (t k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    field_simp
  subst h0
  -- `m₁ = 0`
  have h1 : m1 = 0 := by
    have h := hg.mul htc
    rw [mul_zero] at h
    have h' : Tendsto (fun k => -(I * m1) - (t k : ℂ) / 2 * m2) atTop (𝓝 (-(I * m1) - 0 / 2 * m2)) :=
      tendsto_const_nhds.sub ((htc.div_const 2).mul tendsto_const_nhds)
    rw [zero_div, zero_mul, sub_zero] at h'
    have hm := tendsto_nhds_unique h' (h.congr' ?_)
    · rwa [neg_eq_zero, mul_eq_zero, or_iff_right Complex.I_ne_zero] at hm
    filter_upwards [htne] with k hk
    have : (t k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    field_simp
    ring
  subst h1
  refine ⟨rfl, rfl, ?_⟩
  have h' : Tendsto (fun k => (0 - I * t k * 0 - (t k : ℂ) ^ 2 / 2 * m2) / (t k : ℂ) ^ 2) atTop (𝓝 (-(m2 / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htne] with k hk
    have : (t k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    field_simp
    ring
  have := tendsto_nhds_unique h' hg
  linear_combination -2 * this

end ActionMoments
end CoreLean

end
