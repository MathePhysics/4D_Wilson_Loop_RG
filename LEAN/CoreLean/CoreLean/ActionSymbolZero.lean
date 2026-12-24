module

public import CoreLean.MomentumFibre
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-! # The symbol of the action near zero

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:action-coefficient`, "The symbol near zero": "`Δ₀φ_λ → 1` as `p' → 0`.
Indeed, the summand `l = 0` times `Δ₀` is `|u_j(p')v_λ(p')|²Δ₀(p')/Δ(p')`, where `u_j` and `v_λ` tend to one and
`Δ₀(p')/Δ(p') → 1` …; and the summands `l ≠ 0` are at most … with a finite sum, so that `Δ₀` times their sum tends to
zero. Hence `ψ_λ = Δ₀(1 + o(1))` and `σ_{μν}(q) → 1` as `q → 0`", and "The moments in infinite volume": "As `q → 0`
through real values, `|∂¹_κ(q)|² = q_κ² + O(|q|⁴)`, `\overline{∂¹_μ(q)}∂¹_ν(q) = q_μq_ν + O(|q|³)`, and `σ_{μν}(q) → 1`,
so that (`eq:action-symbol`) gives `F_{μν}(q) = \overline{Π^♯_{μν}(q)} = δ_{μν}|q|² − q_μq_ν + o(|q|²)`."

With the slope `e(x) = (e^{ix} − 1)/x` of `x ↦ e^{ix}` at `0` (`eslope`, continuous at `0` with the value `i`):
`e^{ix} − 1 = x e(x)`, so `Δ₀(p) = Σ_μp_μ²|e(p_μ)|²` and `Δ(p) = Σ_μp_μ²|e(a₀p_μ)|²` are weighted means of `|p|²`
(`ratio_tendsto`), `u` and `v` are continuous at `0` with the value one (`uf_continuousAt`, through `sinc`, and
`vs_continuousAt`), the summands `l ≠ 0` of `φ_λ` are at most `¼` (`Del_shift_ge`; the core's finer bound is not
needed), and so `Δ₀φ_λ → 1` (`Del0_phi_tendsto`) and `σ_{μν} → 1` (`sigma_tendsto`). The symbol `Π^♯` of
`eq:action-symbol` (`actSym`) satisfies `Π^♯(tv)/t² → δ_{μν}|v|² − v_μv_ν` as `t → 0` (`actSym_line`). All limits are
along `p ≠ 0`.
* `eslope`, `uf_continuousAt`, `vs_continuousAt`, `ratio_tendsto`, `Del0_div_Del_tendsto`, `Del_shift_ge`,
  `Del0_phi_tendsto`, `sigma_tendsto`, `actSym`, `actSym_line`. -/

open Real Complex Filter Topology Finset

noncomputable section

namespace CoreLean
namespace MomentumSymbols

/-- The slope `(e^{ix} − 1)/x` of `x ↦ e^{ix}` at `0`, with the value `i` at `0`. -/
def eslope (x : ℝ) : ℂ := dslope (fun t : ℝ => Complex.exp (I * t)) 0 x

lemma hasDerivAt_exp_I (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (I * t)) (I * Complex.exp (I * x)) x := by
  have h := ((hasDerivAt_id x).ofReal_comp.const_mul I).cexp
  simp only [id] at h
  convert h using 1
  push_cast
  ring

lemma exp_sub_one_eq (x : ℝ) : Complex.exp (I * x) - 1 = (x : ℂ) * eslope x := by
  unfold eslope
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [dslope_of_ne _ hx, slope, vsub_eq_sub, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [Complex.real_smul]
    have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    push_cast
    field_simp

lemma eslope_zero : eslope 0 = I := by
  unfold eslope
  rw [dslope_same, (hasDerivAt_exp_I 0).deriv]
  simp

lemma eslope_continuousAt : ContinuousAt eslope 0 :=
  continuousAt_dslope_same.2 (hasDerivAt_exp_I 0).differentiableAt

lemma eslope_tendsto {α : Type*} {f : α → ℝ} {l : Filter α} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun t => eslope (f t)) l (𝓝 I) := by
  rw [← eslope_zero]; exact eslope_continuousAt.tendsto.comp hf

lemma norm_eslope_tendsto {α : Type*} {f : α → ℝ} {l : Filter α} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun t => ‖eslope (f t)‖ ^ 2) l (𝓝 1) := by
  have h := ((eslope_tendsto hf).norm).pow 2
  rwa [Complex.norm_I, one_pow] at h

/-- `uf = sinc(·/2)/sinc(·/(2n))` for `|p| < 2πn`. -/
lemma uf_eq_sinc {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : |p| < 2 * π * n) :
    uf n p = sinc (p / 2) / sinc (p / (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [uf, sinc_zero]
  · have hx : |p / (2 * n)| < π := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_lt_iff₀ (by positivity)]; linarith
    have hpn : p / (2 * n) ≠ 0 := div_ne_zero hp0 (by positivity)
    have hs : Real.sin (p / (2 * n)) ≠ 0 := fun h =>
      hpn ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hx).1 (abs_lt.1 hx).2).1 h)
    rw [uf]
    simp only [hs, ↓reduceIte]
    rw [sinc_of_ne_zero (div_ne_zero hp0 two_ne_zero), sinc_of_ne_zero hpn]
    field_simp

lemma uf_zero (n : ℕ) : uf n 0 = 1 := by simp [uf]

lemma uf_continuousAt {n : ℕ} (hn : 1 ≤ n) : ContinuousAt (uf n) 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : ContinuousAt (fun p : ℝ => sinc (p / 2) / sinc (p / (2 * n))) 0 := by
    refine ((continuous_sinc.comp (continuous_id.div_const 2)).continuousAt).div
      ((continuous_sinc.comp (continuous_id.div_const _)).continuousAt) ?_
    simp [sinc_zero]
  refine hg.congr ?_
  have hb : ∀ᶠ p in 𝓝 (0 : ℝ), |p| < 2 * π * n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * π * n)] with p hp
    simpa [Real.dist_eq] using hp
  filter_upwards [hb] with p hp
  exact (uf_eq_sinc hn hp).symm

lemma uk_tendsto {n : ℕ} (hn : 1 ≤ n) {f : (Fin 4 → ℝ) → Fin 4 → ℝ} {l : Filter (Fin 4 → ℝ)}
    (hf : ∀ ν, Tendsto (fun p => f p ν) l (𝓝 0)) : Tendsto (fun p => uk n (f p)) l (𝓝 1) := by
  unfold uk
  have h : Tendsto (fun p => ∏ ν, uf n (f p ν)) l (𝓝 (∏ _ν : Fin 4, (1 : ℝ))) :=
    tendsto_finsetProd _ fun ν _ => by
      rw [← uf_zero n]; exact (uf_continuousAt hn).tendsto.comp (hf ν)
  simpa using h

/-- `v = e(·)/e(·/n)` where `e(·/n) ≠ 0`. -/
lemma vs_eq_eslope {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (h : eslope ((1 / n : ℝ) * p) ≠ 0) :
    vs n p = eslope p / eslope ((1 / n : ℝ) * p) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [vs, eslope_zero]
  · have hden : Complex.exp (I * (((1 / n : ℝ) * p : ℝ) : ℂ)) - 1 ≠ 0 := by
      rw [exp_sub_one_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero (by positivity) hp0)) h
    rw [vs]
    simp only [hden, ↓reduceIte]
    rw [exp_sub_one_eq p, exp_sub_one_eq ((1 / n : ℝ) * p)]
    have : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    push_cast
    field_simp

lemma vs_zero (n : ℕ) : vs n 0 = 1 := by simp [vs]

lemma vs_continuousAt {n : ℕ} (hn : 1 ≤ n) : ContinuousAt (vs n) 0 := by
  have hc : ContinuousAt (fun p : ℝ => eslope ((1 / n : ℝ) * p)) 0 :=
    eslope_continuousAt.comp_of_eq ((continuous_const.mul continuous_id).continuousAt) (by simp)
  have hne : eslope ((1 / n : ℝ) * 0) ≠ 0 := by rw [mul_zero, eslope_zero]; exact I_ne_zero
  have hg : ContinuousAt (fun p : ℝ => eslope p / eslope ((1 / n : ℝ) * p)) 0 :=
    eslope_continuousAt.div hc hne
  refine hg.congr ?_
  filter_upwards [hc.eventually_ne hne] with p hp
  exact (vs_eq_eslope hn hp).symm

lemma norm_vs_tendsto {n : ℕ} (hn : 1 ≤ n) {f : (Fin 4 → ℝ) → ℝ} {l : Filter (Fin 4 → ℝ)}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun p => ‖vs n (f p)‖ ^ 2) l (𝓝 1) := by
  have h := (((vs_continuousAt hn).tendsto.comp hf).norm).pow 2
  rwa [vs_zero, norm_one, one_pow] at h

lemma apply_tendsto (μ : Fin 4) : Tendsto (fun p : Fin 4 → ℝ => p μ) (𝓝 0) (𝓝 0) :=
  (continuous_apply μ).tendsto' 0 0 rfl

/-- **A weighted mean of `|p|²`**: `Σ_μp_μ²w_μ(p)/|p|² → 1` if `w_μ → 1`. -/
lemma ratio_tendsto (w : (Fin 4 → ℝ) → Fin 4 → ℝ) (hw : ∀ μ, Tendsto (fun p => w p μ) (𝓝 0) (𝓝 1)) :
    Tendsto (fun p : Fin 4 → ℝ => (∑ μ, p μ ^ 2 * w p μ) / ∑ μ, p μ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun p => ∑ μ, |w p μ - 1|) (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 0) := by
    have h : Tendsto (fun p => ∑ μ, |w p μ - 1|) (𝓝 (0 : Fin 4 → ℝ)) (𝓝 (∑ _μ : Fin 4, |(1 : ℝ) - 1|)) :=
      tendsto_finsetSum _ fun μ _ => ((hw μ).sub_const 1).abs
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : p ≠ 0 := hp
  have hS : 0 < ∑ μ, p μ ^ 2 := by
    obtain ⟨μ, hμ⟩ : ∃ μ, p μ ≠ 0 := by
      by_contra h; push Not at h; exact hp0 (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ μ))
  have e : ∑ μ, p μ ^ 2 * w p μ - ∑ μ, p μ ^ 2 = ∑ μ, p μ ^ 2 * (w p μ - 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun μ _ => by ring
  rw [Real.norm_eq_abs, div_sub_one hS.ne', e, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  calc |∑ μ, p μ ^ 2 * (w p μ - 1)| ≤ ∑ μ, p μ ^ 2 * |w p μ - 1| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun μ _ => ?_))
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ μ, (∑ ν, p ν ^ 2) * |w p μ - 1| := Finset.sum_le_sum fun μ _ =>
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ μ))
          (abs_nonneg _)
    _ = (∑ μ, |w p μ - 1|) * ∑ μ, p μ ^ 2 := by rw [← Finset.mul_sum]; ring

lemma Del0_eq (p : Fin 4 → ℝ) : Del0 p = ∑ μ, p μ ^ 2 * ‖eslope (p μ)‖ ^ 2 := by
  unfold Del0
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [exp_sub_one_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma Del_eq {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → ℝ) :
    Del n p = ∑ μ, p μ ^ 2 * ‖eslope ((1 / n : ℝ) * p μ)‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Del
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [exp_sub_one_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
  field_simp
  rw [sq_abs]

/-- `Δ₀(p)/Δ(p) → 1`. -/
lemma Del0_div_Del_tendsto {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun p => Del0 p / Del n p) (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := ratio_tendsto (fun p μ => ‖eslope (p μ)‖ ^ 2) fun μ => norm_eslope_tendsto (apply_tendsto μ)
  have h2 := ratio_tendsto (fun p μ => ‖eslope ((1 / n : ℝ) * p μ)‖ ^ 2) fun μ =>
    norm_eslope_tendsto (by simpa using (apply_tendsto μ).const_mul (1 / n : ℝ))
  have h := h1.div h2 one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : p ≠ 0 := hp
  have hS : (∑ μ, p μ ^ 2) ≠ 0 := by
    obtain ⟨μ, hμ⟩ : ∃ μ, p μ ≠ 0 := by
      by_contra h; push Not at h; exact hp0 (funext h)
    exact (lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun i _ => sq_nonneg (p i))
      (Finset.mem_univ μ))).ne'
  simp only [Pi.div_apply, Del0_eq, Del_eq hn]
  rw [div_div_div_cancel_right₀ hS]

/-- **The summands `l ≠ 0` of `φ_λ`**: `Δ(p' + 2πm) ⩾ 4` for `m ≠ 0`. -/
lemma Del_shift_ge {r : ℕ} {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ π) {m : Fin 4 → ℤ} (hm : m ∈ box r) (hm0 : m ≠ 0) :
    4 ≤ Del (2 * r + 1) (shift p m) := by
  have hπ := Real.pi_pos
  have h := Del_ge (2 * r + 1) (by omega) (p := shift p m) fun μ => shift_range hp hm μ
  obtain ⟨μ, hμ⟩ : ∃ μ, m μ ≠ 0 := by
    by_contra h; push Not at h; exact hm0 (funext h)
  have hm1 : (1 : ℝ) ≤ |(m μ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hμ
  have hs : π ≤ |shift p m μ| := by
    unfold shift
    rw [add_comm]
    have := abs_sub_abs_le_abs_sub (2 * π * (m μ : ℝ)) (-(p μ))
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
    have h2 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 2 * π)
    have := hp μ
    linarith
  have hsq : π ^ 2 ≤ ∑ ν, shift p m ν ^ 2 := by
    calc π ^ 2 ≤ |shift p m μ| ^ 2 := pow_le_pow_left₀ hπ.le hs 2
      _ = shift p m μ ^ 2 := sq_abs _
      _ ≤ ∑ ν, shift p m ν ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (shift p m i)) (Finset.mem_univ μ)
  calc (4 : ℝ) = 4 / π ^ 2 * π ^ 2 := by field_simp
    _ ≤ 4 / π ^ 2 * ∑ ν, shift p m ν ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ _ := h

lemma eventually_cube : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), ∀ μ, |p μ| ≤ π := by
  have h : ∀ μ, ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), |p μ| ≤ π := fun μ => by
    have := (apply_tendsto μ).abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds Real.pi_pos)
  exact Filter.eventually_all.2 h

/-- A summand of `φ_λ`. -/
def phiTerm (r : ℕ) (l : Fin 4) (m : Fin 4 → ℤ) (p : Fin 4 → ℝ) : ℝ :=
  uk (2 * r + 1) (shift p m) ^ 2 * ‖vs (2 * r + 1) (shift p m l)‖ ^ 2 / Del (2 * r + 1) (shift p m)

lemma phi_eq_term (r : ℕ) (l : Fin 4) (p : Fin 4 → ℝ) :
    phi r l p = phiTerm r l 0 p + ∑ m ∈ (box r).erase 0, phiTerm r l m p := by
  unfold phi phiTerm; rw [← Finset.add_sum_erase _ _ (zero_mem_box r)]

lemma phiTerm_zero (r : ℕ) (l : Fin 4) (p : Fin 4 → ℝ) :
    phiTerm r l 0 p = uk (2 * r + 1) p ^ 2 * ‖vs (2 * r + 1) (p l)‖ ^ 2 / Del (2 * r + 1) p := by
  simp only [phiTerm, shift_zero]

lemma phiTerm_le (r : ℕ) (l : Fin 4) {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ π) {m : Fin 4 → ℤ} (hm : m ∈ box r)
    (hm0 : m ≠ 0) : 0 ≤ phiTerm r l m p ∧ phiTerm r l m p ≤ 1 / 4 := by
  have hn1 : 1 ≤ 2 * r + 1 := by omega
  have hD := Del_shift_ge hp hm hm0
  have hu : uk (2 * r + 1) (shift p m) ^ 2 ≤ 1 := by
    have : |uk (2 * r + 1) (shift p m)| ≤ 1 := by
      unfold uk; rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun ν _ => uf_abs_le_one _ hn1 _
    exact (sq_le_one_iff_abs_le_one _).2 this
  have hv : ‖vs (2 * r + 1) (shift p m l)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (vs_norm_le_one _ hn1 _)
  unfold phiTerm
  refine ⟨by positivity, ?_⟩
  calc uk (2 * r + 1) (shift p m) ^ 2 * ‖vs (2 * r + 1) (shift p m l)‖ ^ 2 / Del (2 * r + 1) (shift p m)
      ≤ 1 / Del (2 * r + 1) (shift p m) :=
        div_le_div_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg _) hv).trans hu) (by linarith)
    _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hD

lemma Del0_tendsto_zero : Tendsto Del0 (𝓝 (0 : Fin 4 → ℝ)) (𝓝 0) := by
  have h : Tendsto (fun p : Fin 4 → ℝ => ∑ μ, ‖Complex.exp (I * p μ) - 1‖ ^ 2) (𝓝 0)
      (𝓝 (∑ _μ : Fin 4, ‖Complex.exp (I * ((0 : ℝ) : ℂ)) - 1‖ ^ 2)) :=
    tendsto_finsetSum _ fun μ _ => ((((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply μ)))).sub continuous_const).norm.pow 2).tendsto' 0 _
      (by simp))
  exact (by simpa using h : Tendsto (fun p : Fin 4 → ℝ => ∑ μ, ‖Complex.exp (I * p μ) - 1‖ ^ 2) (𝓝 0) (𝓝 0))

/-- **`Δ₀φ_λ → 1`.** -/
lemma Del0_phi_tendsto (r : ℕ) (l : Fin 4) :
    Tendsto (fun p => Del0 p * phi r l p) (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 1) := by
  have hn1 : 1 ≤ 2 * r + 1 := by omega
  -- the summand `l = 0`
  have hA : Tendsto (fun p => uk (2 * r + 1) p ^ 2 * ‖vs (2 * r + 1) (p l)‖ ^ 2 * (Del0 p / Del (2 * r + 1) p))
      (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 (1 ^ 2 * 1 * 1)) :=
    ((((uk_tendsto hn1 (f := fun p => p) fun ν => apply_tendsto ν).pow 2).mul
      (norm_vs_tendsto hn1 (apply_tendsto l))).mono_left nhdsWithin_le_nhds).mul (Del0_div_Del_tendsto hn1)
  -- the summands `l ≠ 0`
  have hrest : ∀ᶠ p in 𝓝[≠] (0 : Fin 4 → ℝ), 0 ≤ ∑ m ∈ (box r).erase 0, phiTerm r l m p ∧
      ∑ m ∈ (box r).erase 0, phiTerm r l m p ≤ ((box r).card : ℝ) / 4 := by
    filter_upwards [eventually_cube.filter_mono nhdsWithin_le_nhds] with p hp
    have hTm : ∀ m ∈ (box r).erase 0, 0 ≤ phiTerm r l m p ∧ phiTerm r l m p ≤ 1 / 4 := fun m hm =>
      phiTerm_le r l hp (Finset.mem_erase.1 hm).2 (Finset.mem_erase.1 hm).1
    refine ⟨Finset.sum_nonneg fun m hm => (hTm m hm).1, ?_⟩
    calc ∑ m ∈ (box r).erase 0, phiTerm r l m p ≤ ∑ _m ∈ (box r).erase 0, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun m hm => (hTm m hm).2
      _ = ((box r).erase 0).card / 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (box r).card / 4 := by
          gcongr; exact Finset.erase_subset _ _
  have hB : Tendsto (fun p => Del0 p * ∑ m ∈ (box r).erase 0, phiTerm r l m p) (𝓝[≠] (0 : Fin 4 → ℝ))
      (𝓝 0) := by
    have hD : Tendsto (fun p => Del0 p * (((box r).card : ℝ) / 4)) (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 0) := by
      simpa using (Del0_tendsto_zero.mul_const (((box r).card : ℝ) / 4)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hD
    · filter_upwards [hrest] with p hp
      exact mul_nonneg (Finset.sum_nonneg fun μ _ => sq_nonneg _) hp.1
    · filter_upwards [hrest] with p hp
      exact mul_le_mul_of_nonneg_left hp.2 (Finset.sum_nonneg fun μ _ => sq_nonneg _)
  have h := hA.add hB
  simp only [one_pow, mul_one, add_zero] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  show _ = Del0 p * phi r l p
  rw [phi_eq_term, mul_add, phiTerm_zero]
  ring

/-- **`σ_{μν} → 1`.** -/
lemma sigma_tendsto (r : ℕ) (μ ν : Fin 4) :
    Tendsto (fun p => sigma r μ ν p) (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 1) := by
  have hx := fun l => Del0_phi_tendsto r l
  -- the mean `Σ_λ w_λ/x_λ` with the weights `w_λ = |∂¹_λ|²/Δ₀`
  have hmean : Tendsto (fun p => ∑ l, ‖Complex.exp (I * p l) - 1‖ ^ 2 / Del0 p * (Del0 p * phi r l p)⁻¹)
      (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun p => ∑ l, |(Del0 p * phi r l p)⁻¹ - 1|) (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 0) := by
      have h : Tendsto (fun p => ∑ l, |(Del0 p * phi r l p)⁻¹ - 1|) (𝓝[≠] (0 : Fin 4 → ℝ))
          (𝓝 (∑ _l : Fin 4, |(1 : ℝ)⁻¹ - 1|)) :=
        tendsto_finsetSum _ fun l _ => (((hx l).inv₀ one_ne_zero).sub_const 1).abs
      simpa using h
    refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ hz
    filter_upwards [self_mem_nhdsWithin, eventually_cube.filter_mono nhdsWithin_le_nhds] with p hp hc
    have hp0 : p ≠ 0 := hp
    have hS : 0 < ∑ l, p l ^ 2 := by
      obtain ⟨l, hl⟩ : ∃ l, p l ≠ 0 := by
        by_contra h; push Not at h; exact hp0 (funext h)
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ l))
    have hD0 : 0 < Del0 p := lt_of_lt_of_le (by positivity) (Del0_bounds hc).1
    have hw1 : ∑ l, ‖Complex.exp (I * p l) - 1‖ ^ 2 / Del0 p = 1 := by
      rw [← Finset.sum_div]; unfold Del0; exact div_self hD0.ne'
    have hw : ∀ l, 0 ≤ ‖Complex.exp (I * p l) - 1‖ ^ 2 / Del0 p ∧ ‖Complex.exp (I * p l) - 1‖ ^ 2 / Del0 p ≤ 1 :=
      fun l => ⟨by positivity, by
        rw [div_le_one hD0]; unfold Del0
        exact Finset.single_le_sum (fun i _ => sq_nonneg ‖Complex.exp (I * p i) - 1‖) (Finset.mem_univ l)⟩
    have e : ∑ l, ‖Complex.exp (I * p l) - 1‖ ^ 2 / Del0 p * (Del0 p * phi r l p)⁻¹ - 1 =
        ∑ l, ‖Complex.exp (I * p l) - 1‖ ^ 2 / Del0 p * ((Del0 p * phi r l p)⁻¹ - 1) := by
      conv_lhs => rw [← hw1]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [Real.norm_eq_abs, e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw l).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw l).2
  have h := (((hx μ).mul (hx ν)).mul hmean).inv₀ (by norm_num)
  simp only [mul_one, inv_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_cube.filter_mono nhdsWithin_le_nhds,
    (hx μ).eventually_ne one_ne_zero, (hx ν).eventually_ne one_ne_zero,
    Filter.eventually_all.2 fun l => (hx l).eventually_ne one_ne_zero] with p hp hc hμ hν hl
  have hp0 : p ≠ 0 := hp
  have hS : 0 < ∑ l, p l ^ 2 := by
    obtain ⟨l, hl⟩ : ∃ l, p l ≠ 0 := by
      by_contra h; push Not at h; exact hp0 (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ l))
  have hD0 : 0 < Del0 p := lt_of_lt_of_le (by positivity) (Del0_bounds hc).1
  unfold sigma
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hφ : phi r l p ≠ 0 := fun h => hl l (by rw [h, mul_zero])
  field_simp

/-- **The symbol `Π^♯` of the action** (`eq:action-symbol`):
`Π^♯_{μν}(p) = δ_{μν}Σ_κσ_{κμ}(p)|∂¹_κ(p)|² − σ_{μν}(p)∂¹_μ(p)\overline{∂¹_ν(p)}`. -/
def actSym (r : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) : ℂ :=
  (if μ = ν then ∑ κ, (sigma r κ μ p : ℂ) * ((‖d1sym p κ‖ ^ 2 : ℝ) : ℂ) else 0) -
    (sigma r μ ν p : ℂ) * (d1sym p μ * starRingEnd ℂ (d1sym p ν))

lemma d1sym_smul (t : ℝ) (v : Fin 4 → ℝ) (κ : Fin 4) :
    d1sym (t • v) κ = (t : ℂ) * ((v κ : ℂ) * eslope (t * v κ)) := by
  unfold d1sym
  rw [Pi.smul_apply, smul_eq_mul, exp_sub_one_eq]
  push_cast; ring

/-- **The symbol along a line**: `Π^♯(tv)/t² → δ_{μν}|v|² − v_μv_ν` as `t → 0`. -/
lemma actSym_line (r : ℕ) (μ ν : Fin 4) {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => actSym r μ ν (t • v) / (t : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (((if μ = ν then ∑ κ, v κ ^ 2 else 0) - v μ * v ν : ℝ) : ℂ)) := by
  -- `tv → 0` with `tv ≠ 0`
  have hline : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝[≠] (0 : Fin 4 → ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact smul_ne_zero ht hv
  have hσ : ∀ a b, Tendsto (fun t : ℝ => (sigma r a b (t • v) : ℂ)) (𝓝[≠] 0) (𝓝 1) := fun a b => by
    have := (Complex.continuous_ofReal.tendsto 1).comp ((sigma_tendsto r a b).comp hline)
    rw [Complex.ofReal_one] at this
    exact this
  have hmul : ∀ κ, Tendsto (fun t : ℝ => t * v κ) (𝓝[≠] 0) (𝓝 0) := fun κ => by
    have : Tendsto (fun t : ℝ => t * v κ) (𝓝 0) (𝓝 (0 * v κ)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the two parts
  have hA : Tendsto (fun t : ℝ => ∑ κ, (sigma r κ μ (t • v) : ℂ) * ((v κ ^ 2 * ‖eslope (t * v κ)‖ ^ 2 : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (∑ κ, (1 : ℂ) * ((v κ ^ 2 * 1 : ℝ) : ℂ))) :=
    tendsto_finsetSum _ fun κ _ => (hσ κ μ).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((norm_eslope_tendsto (hmul κ)).const_mul (v κ ^ 2)))
  have hB : Tendsto (fun t : ℝ => (sigma r μ ν (t • v) : ℂ) *
      ((v μ : ℂ) * (v ν : ℂ) * (eslope (t * v μ) * starRingEnd ℂ (eslope (t * v ν))))) (𝓝[≠] 0)
      (𝓝 (1 * ((v μ : ℂ) * (v ν : ℂ) * (I * starRingEnd ℂ I)))) :=
    (hσ μ ν).mul (((eslope_tendsto (hmul μ)).mul
      ((Complex.continuous_conj.tendsto I).comp (eslope_tendsto (hmul ν)))).const_mul _)
  have hlim : (((if μ = ν then ∑ κ, v κ ^ 2 else 0) - v μ * v ν : ℝ) : ℂ) =
      (if μ = ν then ∑ κ, (1 : ℂ) * ((v κ ^ 2 * 1 : ℝ) : ℂ) else 0) -
        1 * ((v μ : ℂ) * (v ν : ℂ) * (I * starRingEnd ℂ I)) := by
    rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
    split_ifs <;> simp
  rw [hlim]
  have hR : Tendsto (fun t : ℝ => (if μ = ν then ∑ κ, (sigma r κ μ (t • v) : ℂ) *
      ((v κ ^ 2 * ‖eslope (t * v κ)‖ ^ 2 : ℝ) : ℂ) else 0) - (sigma r μ ν (t • v) : ℂ) *
      ((v μ : ℂ) * (v ν : ℂ) * (eslope (t * v μ) * starRingEnd ℂ (eslope (t * v ν))))) (𝓝[≠] 0)
      (𝓝 ((if μ = ν then ∑ κ, (1 : ℂ) * ((v κ ^ 2 * 1 : ℝ) : ℂ) else 0) -
        1 * ((v μ : ℂ) * (v ν : ℂ) * (I * starRingEnd ℂ I)))) := by
    by_cases hμν : μ = ν
    · subst hμν
      simp only [↓reduceIte]
      exact hA.sub hB
    · simp only [hμν, ↓reduceIte]
      exact tendsto_const_nhds.sub hB
  refine hR.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hn : ∀ κ, ‖d1sym (t • v) κ‖ ^ 2 = t ^ 2 * (v κ ^ 2 * ‖eslope (t * v κ)‖ ^ 2) := fun κ => by
    rw [d1sym_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
  have hc : starRingEnd ℂ (d1sym (t • v) ν) = (t : ℂ) * ((v ν : ℂ) * starRingEnd ℂ (eslope (t * v ν))) := by
    rw [d1sym_smul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [actSym, hn, hc]
  rw [d1sym_smul, sub_div]
  congr 1
  · split_ifs
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun κ _ => ?_
      push_cast
      field_simp
    · simp
  · field_simp

end MomentumSymbols
end CoreLean

end
