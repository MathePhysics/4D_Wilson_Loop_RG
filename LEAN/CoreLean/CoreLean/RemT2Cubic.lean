module

public import CoreLean.RemainderTaylor

@[expose] public section

/-! # A function of the third order has no Taylor polynomial of the degree `2`

The proof of `lem:remainder-local`(i): "In `eq:fluctuation-remainder` the terms with the factor `g⁻²` vanish to the third
order in `A` … Hence `T₂𝐏^{(n)} = T₂E_J`". A holomorphic function `f` on a ball with `|f(A)| ≤ C‖A‖³` near `0` has
`T₂f = 0`: along `t ↦ tA`, `T₂f(tA) = a + bt + ct²` with `a = f(0)`, `b = Df(0)A`, `c = ½D²f(0)(A, A)`, and
`|T₂f(tA)| ≤ |f(tA)| + |f(tA) − T₂f(tA)| ≤ K|t|³` (`taylor_three`, `norm_Qf_le`), so `a = b = c = 0`.
* `poly_zero_of_cubic`, `T2_eq_zero_of_cubic`. -/

open Metric Set Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

/-- **A quadratic polynomial bounded by `K t³` near `0` vanishes**: `|a + bt + ct²| ≤ Kt³` for `0 < t ≤ δ` and
`|a| ≤ 0` give `a = b = c = 0`. -/
theorem poly_zero_of_cubic {a b c : ℂ} {K δ : ℝ} (hδ : 0 < δ) (ha : a = 0)
    (hb : ∀ t : ℝ, 0 < t → t ≤ δ → ‖a + b * t + c * t ^ 2‖ ≤ K * t ^ 3) : b = 0 ∧ c = 0 := by
  subst ha
  have hK : 0 ≤ K := by
    have h := hb δ hδ le_rfl
    have : 0 ≤ K * δ ^ 3 := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this (by positivity)
  -- `|b + ct| ≤ Kt²`
  have h1 : ∀ t : ℝ, 0 < t → t ≤ δ → ‖b + c * t‖ ≤ K * t ^ 2 := fun t ht htd => by
    have h := hb t ht htd
    have e : (0 : ℂ) + b * t + c * t ^ 2 = (t : ℂ) * (b + c * t) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
    have e2 : K * t ^ 3 = t * (K * t ^ 2) := by ring
    rw [e2] at h
    exact le_of_mul_le_mul_left h ht
  -- `|b| ≤ |c|t + Kt²` for small `t`, hence `b = 0`
  have hb0 : b = 0 := by
    have hle : ∀ t : ℝ, 0 < t → t ≤ δ → ‖b‖ ≤ ‖c‖ * t + K * t ^ 2 := fun t ht htd => by
      have h := h1 t ht htd
      calc ‖b‖ = ‖(b + c * t) - c * t‖ := by ring_nf
        _ ≤ ‖b + c * t‖ + ‖c * t‖ := norm_sub_le _ _
        _ ≤ K * t ^ 2 + ‖c‖ * t := by
            gcongr
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        _ = ‖c‖ * t + K * t ^ 2 := by ring
    have hlim : Tendsto (fun t : ℝ => ‖c‖ * t + K * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => ‖c‖ * t + K * t ^ 2) (𝓝 0) (𝓝 (‖c‖ * 0 + K * 0 ^ 2)) :=
        ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 2))).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖b‖ ≤ ‖c‖ * t + K * t ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      exact hle t ht.1 ht.2.le
    have h0 : ‖b‖ ≤ 0 := ge_of_tendsto hlim hev
    exact norm_le_zero_iff.1 h0
  refine ⟨hb0, ?_⟩
  subst hb0
  -- `|c| ≤ Kt`
  have hle : ∀ t : ℝ, 0 < t → t ≤ δ → ‖c‖ ≤ K * t := fun t ht htd => by
    have h := h1 t ht htd
    rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
    have e : K * t ^ 2 = t * (K * t) := by ring
    rw [e, mul_comm ‖c‖ t] at h
    exact le_of_mul_le_mul_left h ht
  have hlim : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => K * t) (𝓝 0) (𝓝 (K * 0)) := (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖c‖ ≤ K * t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hle t ht.1 ht.2.le
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim hev)

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **`T₂f = 0` for a function of the third order**: `f` holomorphic on the ball of the radius `R` and bounded there by
`F`, with `‖f(A)‖ ≤ C‖A‖³` for `‖A‖ ≤ r`. -/
theorem T2_eq_zero_of_cubic {f : (ι → E) → ℂ} {R F C r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ A ∈ ball (0 : ι → E) R, ‖f A‖ ≤ F)
    (hcub : ∀ A : ι → E, ‖A‖ ≤ r → ‖f A‖ ≤ C * ‖A‖ ^ 3) (A : ι → E) : T2 f A = 0 := by
  have hF : 0 ≤ F := (norm_nonneg _).trans (hb 0 (mem_ball_self hR))
  have hf0 : f 0 = 0 := by
    have h := hcub 0 (by rw [norm_zero]; exact hr.le)
    rw [norm_zero, zero_pow (by norm_num), mul_zero] at h
    exact norm_le_zero_iff.1 h
  by_cases hA : A = 0
  · subst hA
    unfold T2
    simp [hf0]
  have hAn : 0 < ‖A‖ := norm_pos_iff.2 hA
  set a := f 0
  set b := fderiv ℂ f 0 A
  set c := 1 / 2 * fderiv ℂ (fderiv ℂ f) 0 A A
  -- `T₂f(tA) = a + bt + ct²`
  have hT : ∀ t : ℂ, T2 f (t • A) = a + b * t + c * t ^ 2 := fun t => by
    unfold T2
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  -- the bound along the line
  set δ := min (r / ‖A‖) (R / 2 / ‖A‖)
  have hδ : 0 < δ := lt_min (div_pos hr hAn) (div_pos (by linarith) hAn)
  set K := C * ‖A‖ ^ 3 + 1 / 2 * (Fintype.card ι : ℝ) ^ 2 * (243 * F / R ^ 3) * ‖A‖ ^ 3
  have hbound : ∀ t : ℝ, 0 < t → t ≤ δ → ‖a + b * t + c * t ^ 2‖ ≤ K * t ^ 3 := fun t ht htd => by
    have htA : ‖(t : ℂ) • A‖ = t * ‖A‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have h1 : t * ‖A‖ ≤ r := by
      have := htd.trans (min_le_left _ _)
      rw [le_div_iff₀ hAn] at this
      exact this
    have h2 : t * ‖A‖ ≤ R / 2 := by
      have := htd.trans (min_le_right _ _)
      rw [le_div_iff₀ hAn] at this
      exact this
    have hball : (t : ℂ) • A ∈ ball (0 : ι → E) R := by
      rw [mem_ball_zero_iff, htA]; linarith
    have hf3 := hcub ((t : ℂ) • A) (by rw [htA]; exact h1)
    rw [htA] at hf3
    have hrem := taylor_three hf hball
    have hQ : ‖1 / 2 * ∑ b, ∑ b', Qf f ((t : ℂ) • A) b b' (((t : ℂ) • A) b) (((t : ℂ) • A) b')‖ ≤
        1 / 2 * (Fintype.card ι : ℝ) ^ 2 * (243 * F / R ^ 3) * ‖A‖ ^ 3 * t ^ 3 := by
      have hQb : ∀ b b', ‖Qf f ((t : ℂ) • A) b b' (((t : ℂ) • A) b) (((t : ℂ) • A) b')‖ ≤
          243 * F * (t * ‖A‖) / R ^ 3 * (t * ‖A‖) * (t * ‖A‖) := fun b b' => by
        have hq := norm_Qf_le hR hf hb (by rw [htA]; exact h2) b b'
        rw [htA] at hq
        calc ‖Qf f ((t : ℂ) • A) b b' (((t : ℂ) • A) b) (((t : ℂ) • A) b')‖
            ≤ ‖Qf f ((t : ℂ) • A) b b'‖ * ‖((t : ℂ) • A) b‖ * ‖((t : ℂ) • A) b'‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ 243 * F * (t * ‖A‖) / R ^ 3 * (t * ‖A‖) * (t * ‖A‖) := by
              gcongr
              · rw [← htA]; exact norm_le_pi_norm _ b
              · rw [← htA]; exact norm_le_pi_norm _ b'
      calc ‖1 / 2 * ∑ b, ∑ b', Qf f ((t : ℂ) • A) b b' (((t : ℂ) • A) b) (((t : ℂ) • A) b')‖
          ≤ 1 / 2 * ∑ b : ι, ∑ b' : ι, 243 * F * (t * ‖A‖) / R ^ 3 * (t * ‖A‖) * (t * ‖A‖) := by
            rw [norm_mul]
            have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [this]
            gcongr
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ => hQb b b'))
        _ = 1 / 2 * (Fintype.card ι : ℝ) ^ 2 * (243 * F / R ^ 3) * ‖A‖ ^ 3 * t ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    rw [← hT]
    have e : T2 f ((t : ℂ) • A) = f ((t : ℂ) • A) - (f ((t : ℂ) • A) - T2 f ((t : ℂ) • A)) := by ring
    rw [e, hrem]
    calc ‖f ((t : ℂ) • A) - 1 / 2 * ∑ b, ∑ b', Qf f ((t : ℂ) • A) b b' (((t : ℂ) • A) b) (((t : ℂ) • A) b')‖
        ≤ ‖f ((t : ℂ) • A)‖ + ‖1 / 2 * ∑ b, ∑ b', Qf f ((t : ℂ) • A) b b' (((t : ℂ) • A) b) (((t : ℂ) • A) b')‖ :=
          norm_sub_le _ _
      _ ≤ C * (t * ‖A‖) ^ 3 + 1 / 2 * (Fintype.card ι : ℝ) ^ 2 * (243 * F / R ^ 3) * ‖A‖ ^ 3 * t ^ 3 :=
          add_le_add hf3 hQ
      _ = K * t ^ 3 := by ring
  obtain ⟨hb0, hc0⟩ := poly_zero_of_cubic hδ hf0 hbound
  have h1 := hT 1
  rw [one_smul, hf0, hb0, hc0] at h1
  simpa using h1
