module

public import CoreLean.WilsonLoop.Core.MomentumSymbolsAPI
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The symbols `σ_{μν}` at small momenta

The symbols `σ_{μν}(p)` of the quadratic form of the minimal configuration (Core
`prop:momentum-space`(iv), `eq:minimal-form`; upstream's `MomentumSymbols.sigma`) are
`σ_{μν} = (x_μ x_ν Σ_λ w_λ / x_λ)⁻¹` with `x_λ = Δ₀ φ_λ` and the weights
`w_λ = |∂¹_λ|²/Δ₀ ≥ 0` of the sum one.  Upstream bounds them above and below
(`MomentumSymbols.sigma_bounds`).  This file shows that they are `1 + O(|p|²)`, uniformly in the
scale: `|σ_{μν}(p) - 1| ≤ C|p|²` for `p ∈ [-π, π]^4 \ {0}` and every `r` (`2r + 1 = L^k`).  This is
what the proof of Supplement `S-prop:gaussian-total` ("The symbols") uses of Core
`lem:action-coefficient`(iii), read on the closed form of the symbol of the action.

The proof follows the definition of `φ_μ = Σ_l |u_k(p + l)|²|v_μ(p + l)|²/Δ(p + l)`, a sum over
the aliases `l = 2πm`, `m ∈ box r`:

* the alias `l = 0` gives `Δ₀ |u_k|² |v_μ|²/Δ = 1 + O(|p|²)`, since each factor of `u_k` and each
  `|v_λ|` is `1 + O(p_λ²)` (`one_sub_sq_div_le_norm_vs`, `norm_vs_eq_abs_uf`), and
  `Δ₀ = Σ_λ |v_λ|² |∂_λ|²` is then `Δ (1 + O(|p|²))` (`Del0_eq_sum`);
* the aliases `l ≠ 0` give `O(|p|²)`, since `Δ₀(p) ≤ |p|²`, `Δ(p + l) ≥ 4|m|² ≥ 4`
  (`four_mul_sum_sq_le_Del_shift`) and `|u_k(p + l)|² ≤ ∏_μ 4(1 + |m_μ|)⁻²`, whose sum over the
  aliases is bounded uniformly in `r` (`sum_box_prod_le_of_hasSum`);

so that `x_μ = Δ₀ φ_μ = 1 + O(|p|²)` (`abs_Del0_mul_phi_sub_one_le`), and the mean `σ_{μν}` of the
`x_λ⁻¹` is `1 + O(|p|²)` with them (`abs_inv_mul_mul_sum_div_sub_one_le`).

## Main definitions

* `sigmaSmallConst`: the constant of `abs_sigma_sub_one_le`.

## Main statements

* `one_sub_sq_div_le_norm_vs`, `norm_vs_eq_abs_uf`, `abs_uk_sq_sub_one_le`: `|v(t)| ≥ 1 - t²/24`,
  `|v(t)| = |u(t)|` for one direction, and `|u_k(p)² - 1| ≤ |p|²/12`.
* `Del0_eq_sum`, `Del0_le_Del`, `one_sub_mul_Del_le_Del0`: `Δ₀(p) = Σ_λ |v_λ(p)|² |∂_λ(p)|²`, so
  `(1 - |p|²/12) Δ(p) ≤ Δ₀(p) ≤ Δ(p)`.
* `four_mul_sum_sq_le_Del_shift`, `uk_shift_sq_le`: at the alias `p + 2πm`, `Δ ≥ 4|m|²` and
  `|u_k|² ≤ ∏_μ 4(1 + |m_μ|)⁻²`; `sum_box_prod_four_div_le`: the sum of these bounds over the
  aliases is at most `(4(π²/3 - 1))^4`.
* `Del0_mul_sum_alias_le`: the aliases `l ≠ 0` of `Δ₀ φ_μ` are at most
  `(4(π²/3 - 1))^4/4 · |p|²`.
* `abs_Del0_mul_phi_sub_one_le`: `|Δ₀(p) φ_μ(p) - 1| ≤ K |p|²`, uniformly in `r`.
* `sigma_eq_inv_mean`: `σ_{μν} = (x_μ x_ν Σ_λ w_λ/x_λ)⁻¹`.
* `abs_inv_mul_mul_sum_div_sub_one_le`: `|(x_μ x_ν Σ_λ c_λ/x_λ)⁻¹ - 1| ≤ C ε` if
  `x_λ ∈ [γ₀, γ₁]`, `|x_λ - 1| ≤ ε` and the weights `c_λ ≥ 0` sum to one.
* `abs_sigma_sub_one_le`: **`|σ_{μν}(p) - 1| ≤ C|p|²`**, uniformly in `r`, with the explicit
  constant `C = sigmaSmallConst`; `exists_abs_sigma_sub_one_le_sum_sq`, the form with a constant.

## Implementation notes

The objects are upstream's (`CoreLean/MomentumPhi.lean`, `CoreLean/MomentumSums.lean`), and the
statements are in upstream's namespace `CoreLean.MomentumSymbols`.  Upstream proves the bounds of
the aliases `l ≠ 0` and the form `sigma_eq_inv_mean` inline (in `phi_bounds` and `sigma_bounds`);
those proofs could use the lemmas here.

## References

* Core `prop:momentum-space`(iii), (iv), `eq:minimal-form`, `lem:action-coefficient`(iii).
* Supplement `S-prop:gaussian-total`, "The symbols".
-/

open Finset

noncomputable section

namespace CoreLean.MomentumSymbols

/-! ### One direction: the symbols `u` and `v` -/

/-- **`|v(t)| ≥ 1 - t²/24`** for every `t` and `n`: the chord `|e^{it} - 1|` is at least
`|t| - |t|³/24` and `n|e^{it/n} - 1| ≤ |t|` (`v = 1` for `n = 0`). -/
theorem one_sub_sq_div_le_norm_vs (n : ℕ) (t : ℝ) : 1 - t ^ 2 / 24 ≤ ‖vs n t‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [vs]
    simp
    nlinarith [sq_nonneg t]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold vs
  split_ifs with h0
  · rw [norm_one]
    linarith [sq_nonneg t]
  have hd : 0 < ‖Complex.exp (Complex.I * (((1 / n : ℝ) * t : ℝ) : ℂ)) - 1‖ := norm_pos_iff.2 h0
  have hup : n * ‖Complex.exp (Complex.I * (((1 / n : ℝ) * t : ℝ) : ℂ)) - 1‖ ≤ |t| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (1 / n : ℝ) * t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)] at h
    calc _ ≤ n * (1 / n * |t|) := by gcongr
      _ = |t| := by field_simp
  have hlow := Real.norm_sub_norm_pow_three_div_le_norm_exp_I_mul_ofReal_sub_one t
  rw [Real.norm_eq_abs] at hlow
  rw [norm_div, norm_mul, Complex.norm_natCast]
  rcases le_or_gt (1 - t ^ 2 / 24) 0 with h | h
  · exact h.trans (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc (1 - t ^ 2 / 24) * (n * ‖Complex.exp (Complex.I * (((1 / n : ℝ) * t : ℝ) : ℂ)) - 1‖)
      ≤ (1 - t ^ 2 / 24) * |t| := by gcongr
    _ = |t| - |t| ^ 3 / 24 := by rw [show |t| ^ 3 = |t| * |t| ^ 2 by ring, sq_abs]; ring
    _ ≤ _ := hlow

/-- `|v(t)|² ≥ 1 - t²/12` for every `t` and `n` (`one_sub_sq_div_le_norm_vs`). -/
theorem one_sub_sq_div_le_norm_vs_sq (n : ℕ) (t : ℝ) : 1 - t ^ 2 / 12 ≤ ‖vs n t‖ ^ 2 := by
  have h := one_sub_sq_div_le_norm_vs n t
  rcases le_or_gt (1 - t ^ 2 / 24) 0 with h' | h'
  · nlinarith [sq_nonneg ‖vs n t‖]
  · nlinarith [pow_le_pow_left₀ h'.le h 2, sq_nonneg (t ^ 2)]

/-- **`|v(t)| = |u(t)|`**: the symbol `v` of one direction and the factor `u` of `u_k` have the
same modulus, `|e^{it} - 1|/(n|e^{it/n} - 1|) = |sin(t/2)|/(n|sin(t/(2n))|)`, both being one where
the denominator vanishes (as for `n = 0`). -/
theorem norm_vs_eq_abs_uf (n : ℕ) (t : ℝ) : ‖vs n t‖ = |uf n t| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vs, uf]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ‖Complex.exp (Complex.I * (((1 / n : ℝ) * t : ℝ) : ℂ)) - 1‖ =
      2 * |Real.sin (t / (2 * n))| := by
    rw [norm_exp_sub_one]
    congr 3
    field_simp
  have iff : Complex.exp (Complex.I * (((1 / n : ℝ) * t : ℝ) : ℂ)) - 1 = 0 ↔
      Real.sin (t / (2 * n)) = 0 := by
    rw [← norm_eq_zero, e]
    simp
  unfold vs uf
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd (iff.1 h₁) h₂
  · exact absurd (iff.2 h₂) h₁
  · rw [norm_div, norm_mul, Complex.norm_natCast, e, norm_exp_sub_one, abs_div, abs_mul,
      Nat.abs_cast]
    field_simp

/-- **`|u_k(p)² - 1| ≤ |p|²/12`** for every `p` and `n ≥ 1`: each factor of `u_k` has modulus in
`[1 - p_ν²/24, 1]` (`norm_vs_eq_abs_uf`, `one_sub_sq_div_le_norm_vs`). -/
theorem abs_uk_sq_sub_one_le {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → ℝ) :
    |uk n p ^ 2 - 1| ≤ (∑ ν, p ν ^ 2) / 12 := by
  have h1 (ν : Fin 4) : |uf n (p ν) ^ 2| ≤ 1 := by
    rw [abs_pow, ← norm_vs_eq_abs_uf n]
    exact pow_le_one₀ (norm_nonneg _) (vs_norm_le_one n hn _)
  have h := abs_prod_sub_prod_le univ (a := fun ν ↦ uf n (p ν) ^ 2) (b := fun _ ↦ 1)
    (fun ν _ ↦ h1 ν) (fun _ _ ↦ by simp)
  rw [prod_const_one] at h
  rw [uk, ← prod_pow]
  refine h.trans ?_
  rw [sum_div]
  refine sum_le_sum fun ν _ ↦ ?_
  rw [← sq_abs (uf n _), ← norm_vs_eq_abs_uf n, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (vs_norm_le_one n hn (p ν))))]
  linarith [one_sub_sq_div_le_norm_vs_sq n (p ν)]

/-! ### `Δ₀` and `Δ` -/

/-- **`Δ₀(p) = Σ_λ |v_λ(p)|² |∂_λ(p)|²`**, `∂_λ(p) = (e^{ip_λ/n} - 1)/(1/n)`: from
`v(t) ∂(t) = e^{it} - 1` (`vs_mul_diff`).  The terms of `Δ(p)` are the `|∂_λ(p)|²`. -/
theorem Del0_eq_sum {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → ℝ) :
    Del0 p = ∑ l, ‖vs n (p l)‖ ^ 2 *
      (‖Complex.exp (Complex.I * (((1 / n : ℝ) * p l : ℝ) : ℂ)) - 1‖ / (1 / n : ℝ)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← vs_mul_diff n hn (p l), norm_mul, norm_div, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `Δ₀(p) ≤ Δ(p)` for every `p` and `n ≥ 1`: `|v_λ| ≤ 1` (`Del0_eq_sum`). -/
theorem Del0_le_Del {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → ℝ) : Del0 p ≤ Del n p := by
  rw [Del0_eq_sum hn, Del]
  exact sum_le_sum fun l _ ↦ mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) (vs_norm_le_one n hn _))

/-- `(1 - |p|²/12) Δ(p) ≤ Δ₀(p)` for every `p` and `n ≥ 1`: `|v_λ|² ≥ 1 - p_λ²/12`
(`Del0_eq_sum`, `one_sub_sq_div_le_norm_vs_sq`). -/
theorem one_sub_mul_Del_le_Del0 {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → ℝ) :
    (1 - (∑ ν, p ν ^ 2) / 12) * Del n p ≤ Del0 p := by
  rw [Del0_eq_sum hn, Del, mul_sum]
  refine sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := single_le_sum (fun ν _ ↦ sq_nonneg (p ν)) (mem_univ l)
  linarith [one_sub_sq_div_le_norm_vs_sq n (p l)]

/-! ### The aliases -/

/-- **`Δ(p + 2πm) ≥ 4|m|²`** at the aliases `m ∈ box r` of `p ∈ [-π, π]^4`, for `n = 2r + 1`
(`Del_ge`, `pi_sq_mul_sum_sq_le_sum_shift_sq`). -/
theorem four_mul_sum_sq_le_Del_shift (r : ℕ) {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi)
    {m : Fin 4 → ℤ} (hm : m ∈ box r) :
    4 * ∑ μ, (m μ : ℝ) ^ 2 ≤ Del (2 * r + 1) (shift p m) := by
  have hπ := Real.pi_pos
  refine le_trans ?_ (Del_ge _ (by omega) fun μ ↦ by simpa using shift_range hp hm μ)
  calc 4 * ∑ μ, (m μ : ℝ) ^ 2 = 4 / Real.pi ^ 2 * (Real.pi ^ 2 * ∑ μ, (m μ : ℝ) ^ 2) := by
        field_simp
    _ ≤ _ := by gcongr; exact pi_sq_mul_sum_sq_le_sum_shift_sq hp m

/-- **`|u_k(p + 2πm)|² ≤ ∏_μ 4(1 + |m_μ|)⁻²`** at the aliases `m ∈ box r` of `p ∈ [-π, π]^4`, for
`n = 2r + 1` (`u_bound`). -/
theorem uk_shift_sq_le (r : ℕ) {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) {m : Fin 4 → ℤ}
    (hm : m ∈ box r) :
    uk (2 * r + 1) (shift p m) ^ 2 ≤ ∏ μ, 4 / (1 + |(m μ : ℝ)|) ^ 2 := by
  have hu := u_bound (2 * r + 1) (by omega) hp m fun μ ↦ by
    have := mem_box hm μ
    push_cast
    linarith
  rw [show ∏ μ, 4 / (1 + |(m μ : ℝ)|) ^ 2 = (∏ μ, 2 / (1 + |(m μ : ℝ)|)) ^ 2 by
    rw [← prod_pow]
    exact prod_congr rfl fun μ _ ↦ by rw [div_pow]; norm_num, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hu 2

/-- `Σ_{m ∈ box r} ∏_μ 4(1 + |m_μ|)⁻² ≤ (4(π²/3 - 1))^4`, from `Σ_{j ∈ ℤ} (1 + |j|)⁻² = π²/3 - 1`
(`hasSum_inv_one_add_abs_sq`). -/
theorem sum_box_prod_four_div_le (r : ℕ) :
    ∑ m ∈ box r, ∏ μ, 4 / (1 + |(m μ : ℝ)|) ^ 2 ≤ (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4 :=
  sum_box_prod_le_of_hasSum r (f := fun j : ℤ ↦ 4 / (1 + |(j : ℝ)|) ^ 2) (fun _ ↦ by positivity)
    (by convert hasSum_inv_one_add_abs_sq.mul_left 4 using 1; funext j; ring)

/-- **The aliases `l ≠ 0` of `Δ₀ φ_μ` are `O(|p|²)`**:
`Δ₀(p) Σ_{l ≠ 0} |u_k(p + l)|²|v_μ(p + l)|²/Δ(p + l) ≤ (4(π²/3 - 1))^4/4 · |p|²` for
`p ∈ [-π, π]^4`, uniformly in `r`: `Δ₀(p) ≤ |p|²`, `Δ(p + l) ≥ 4` (`four_mul_sum_sq_le_Del_shift`)
and `|u_k(p + l)|² ≤ ∏_μ 4(1 + |m_μ|)⁻²` (`uk_shift_sq_le`). -/
theorem Del0_mul_sum_alias_le (r : ℕ) (μ : Fin 4) {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) :
    Del0 p * ∑ m ∈ (box r).erase 0, phiSummand r μ p m ≤
      (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4 / 4 * ∑ ν, p ν ^ 2 := by
  have hD0 := (Del0_bounds hp).2
  have hD0' : 0 ≤ Del0 p := by unfold Del0; positivity
  have hterm (m : Fin 4 → ℤ) (hm : m ∈ (box r).erase 0) :
      phiSummand r μ p m ≤ (∏ ν, 4 / (1 + |(m ν : ℝ)|) ^ 2) / 4 := by
    obtain ⟨hm0, hm⟩ := mem_erase.1 hm
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 hm0
    have h1 : (1 : ℝ) ≤ (m ν : ℝ) ^ 2 := by
      rw [← sq_abs, ← Int.cast_abs]
      exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hν)
    have h4 : 4 ≤ Del (2 * r + 1) (shift p m) := by
      have := single_le_sum (fun μ _ ↦ sq_nonneg (m μ : ℝ)) (mem_univ ν)
      linarith [four_mul_sum_sq_le_Del_shift r hp hm]
    have hv := pow_le_one₀ (n := 2) (norm_nonneg _)
      (vs_norm_le_one (2 * r + 1) (by omega) (shift p m μ))
    calc phiSummand r μ p m ≤ (∏ ν, 4 / (1 + |(m ν : ℝ)|) ^ 2) * 1 / 4 := by
          unfold phiSummand
          gcongr
          exact uk_shift_sq_le r hp hm
      _ = _ := by ring
  calc Del0 p * ∑ m ∈ (box r).erase 0, _
      ≤ (∑ ν, p ν ^ 2) * ∑ m ∈ box r, (∏ ν, 4 / (1 + |(m ν : ℝ)|) ^ 2) / 4 := by
        gcongr ?_ * ?_
        · exact sum_nonneg fun m _ ↦ phiTerm_nonneg r μ p m
        · exact (sum_le_sum hterm).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ ↦ div_nonneg (prod_nonneg fun _ _ ↦ by positivity) (by norm_num))
    _ ≤ (∑ ν, p ν ^ 2) * ((4 * (Real.pi ^ 2 / 3 - 1)) ^ 4 / 4) := by
        rw [← sum_div]
        gcongr
        exact sum_box_prod_four_div_le r
    _ = _ := by ring

/-! ### `Δ₀ φ_μ` at small momenta -/

/-- **`Δ₀(p) φ_μ(p) = 1 + O(|p|²)`, uniformly in the scale**:
`|Δ₀(p) φ_μ(p) - 1| ≤ (1/4 + (4(π²/3 - 1))^4/4) |p|²` for `p ∈ [-π, π]^4 \ {0}` and every `r`
(`n = 2r + 1`).  The alias `l = 0` is `(Δ₀/Δ) |u_k|² |v_μ|²`, a product of three numbers in
`[1 - |p|²/12, 1]` (`one_sub_mul_Del_le_Del0`, `abs_uk_sq_sub_one_le`,
`one_sub_sq_div_le_norm_vs_sq`); the others are `O(|p|²)` (`Del0_mul_sum_alias_le`). -/
theorem abs_Del0_mul_phi_sub_one_le (r : ℕ) (μ : Fin 4) {p : Fin 4 → ℝ}
    (hp : ∀ ν, |p ν| ≤ Real.pi) (hp0 : p ≠ 0) :
    |Del0 p * phi r μ p - 1| ≤
      (1 / 4 + (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4 / 4) * ∑ ν, p ν ^ 2 := by
  have hn : 1 ≤ 2 * r + 1 := by omega
  set S := ∑ ν, p ν ^ 2
  have hDpos : 0 < Del (2 * r + 1) p := by
    simpa [shift_zero] using Del_shift_pos r hp hp0 (zero_mem_box r)
  have hD0 : 0 ≤ Del0 p := (Del0_pos hp hp0).le
  -- the three factors of the alias `l = 0`
  set a := Del0 p / Del (2 * r + 1) p
  set b := uk (2 * r + 1) p ^ 2
  set c := ‖vs (2 * r + 1) (p μ)‖ ^ 2
  have ha0 : 0 ≤ a := div_nonneg hD0 hDpos.le
  have ha1 : a ≤ 1 := (div_le_one hDpos).2 (Del0_le_Del hn p)
  have ha : |a - 1| ≤ S / 12 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have := (le_div_iff₀ hDpos).2 (one_sub_mul_Del_le_Del0 hn p)
    linarith
  have hb0 : 0 ≤ b := sq_nonneg _
  have hb1 : b ≤ 1 := by
    simpa [b, sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg _) (abs_uk_le_one hn p)
  have hb := abs_uk_sq_sub_one_le hn p
  have hc0 : 0 ≤ c := sq_nonneg _
  have hc1 : c ≤ 1 := pow_le_one₀ (norm_nonneg _) (vs_norm_le_one _ hn _)
  have hc : |c - 1| ≤ S / 12 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have := single_le_sum (fun ν _ ↦ sq_nonneg (p ν)) (mem_univ μ)
    linarith [one_sub_sq_div_le_norm_vs_sq (2 * r + 1) (p μ)]
  have habc : |a * b * c - 1| ≤ S / 4 := by
    have e : a * b * c - 1 = a * b * (c - 1) + a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    have h₁ := mul_le_of_le_one_left (abs_nonneg (c - 1))
      ((mul_le_of_le_one_left hb0 ha1).trans hb1)
    have h₂ := mul_le_of_le_one_left (abs_nonneg (b - 1)) ha1
    linarith
  -- the sum over the aliases
  have hphi : Del0 p * phi r μ p = a * b * c + Del0 p * ∑ m ∈ (box r).erase 0, phiSummand r μ p m := by
    rw [phi_eq_phiTerm_zero_add_sum_erase, phiSummand_zero, mul_add]
    congr 1
    simp only [a, b, c]
    field_simp
  have hrest := Del0_mul_sum_alias_le r μ hp
  have hrest0 : 0 ≤ Del0 p * ∑ m ∈ (box r).erase 0, phiSummand r μ p m :=
    mul_nonneg hD0 (sum_nonneg fun m _ ↦ phiTerm_nonneg r μ p m)
  rw [hphi, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hrest0]
  linarith

/-! ### `σ_{μν}` at small momenta -/

/-- **`σ_{μν}` is a mean of the `(Δ₀φ_λ)⁻¹`**: `σ_{μν}(p) = (x_μ x_ν Σ_λ w_λ/x_λ)⁻¹` with
`x_λ = Δ₀ φ_λ` and the weights `w_λ = |∂¹_λ|²/Δ₀`, of the sum one, for `p ∈ [-π, π]^4 \ {0}`
(Core `eq:minimal-form`; the proof of `sigma_bounds`). -/
theorem sigma_eq_inv_mean (r : ℕ) (μ ν : Fin 4) {p : Fin 4 → ℝ} (hp : ∀ l, |p l| ≤ Real.pi)
    (hp0 : p ≠ 0) :
    sigma r μ ν p = (Del0 p * phi r μ p * (Del0 p * phi r ν p) *
      ∑ l, (‖d1sym p l‖ ^ 2 / Del0 p) / (Del0 p * phi r l p))⁻¹ := by
  have hD0 := Del0_pos hp hp0
  unfold sigma
  congr 2
  refine sum_congr rfl fun l _ ↦ ?_
  have := phi_pos r l hp hp0
  rw [d1sym]
  field_simp

/-- **The mean `(x_μ x_ν Σ_λ c_λ/x_λ)⁻¹` near `x = 1`**: if `x_λ ∈ [γ₀, γ₁]`, `γ₀ > 0`,
`|x_λ - 1| ≤ ε` and the weights `c_λ ≥ 0` sum to one, then
`|(x_μ x_ν Σ_λ c_λ/x_λ)⁻¹ - 1| ≤ γ₁/γ₀² · (γ₁²/γ₀ + γ₁ + 1) ε`.  The bounds of the mean itself are
upstream's `sigma_abstract`. -/
theorem abs_inv_mul_mul_sum_div_sub_one_le {γ₀ γ₁ ε : ℝ} (h0 : 0 < γ₀) (x : Fin 4 → ℝ)
    (hx : ∀ l, γ₀ ≤ x l ∧ x l ≤ γ₁) (hε : ∀ l, |x l - 1| ≤ ε) (c : Fin 4 → ℝ)
    (hc : ∀ l, 0 ≤ c l) (hc1 : ∑ l, c l = 1) (μ ν : Fin 4) :
    |(x μ * x ν * ∑ l, c l / x l)⁻¹ - 1| ≤ γ₁ / γ₀ ^ 2 * (γ₁ ^ 2 / γ₀ + γ₁ + 1) * ε := by
  have hxpos (l : Fin 4) : 0 < x l := h0.trans_le (hx l).1
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have h1 : 0 < γ₁ := h0.trans_le ((hx 0).1.trans (hx 0).2)
  set S := ∑ l, c l / x l
  set P := x μ * x ν * S
  obtain ⟨hPl, hPu⟩ := sigma_abstract h0 x hx c hc hc1 μ ν
  have hPinv : 0 < P⁻¹ := lt_of_lt_of_le (by positivity) hPl
  have hP : 0 < P := inv_pos.1 hPinv
  -- `|S - 1| ≤ ε/γ₀`
  have hS : |S - 1| ≤ ε / γ₀ := by
    have e : ∑ l, c l * ((1 - x l) / x l) = S - ∑ l, c l := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      have := hxpos l
      field_simp
    rw [← hc1, ← e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |c l * ((1 - x l) / x l)| ≤ ∑ l, c l * (ε / γ₀) := by
          refine sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hc l), abs_div, abs_of_pos (hxpos l), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (div_le_div₀ hε0 (hε l) h0 (hx l).1) (hc l)
      _ = ε / γ₀ := by rw [← sum_mul, hc1, one_mul]
  -- `|x_μ x_ν - 1| ≤ (γ₁ + 1) ε`
  have hxx : |x μ * x ν - 1| ≤ (γ₁ + 1) * ε := by
    have e : x μ * x ν - 1 = (x μ - 1) * x ν + (x ν - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (hxpos ν)]
    nlinarith [hε μ, hε ν, (hx ν).2, abs_nonneg (x μ - 1)]
  have hP1 : |P - 1| ≤ (γ₁ ^ 2 / γ₀ + γ₁ + 1) * ε := by
    have e : P - 1 = x μ * x ν * (S - 1) + (x μ * x ν - 1) := by simp only [P]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hxx' : |x μ * x ν| ≤ γ₁ ^ 2 := by
      rw [abs_of_pos (mul_pos (hxpos μ) (hxpos ν)), sq]
      exact mul_le_mul (hx μ).2 (hx ν).2 (hxpos ν).le h1.le
    rw [abs_mul]
    calc |x μ * x ν| * |S - 1| + |x μ * x ν - 1| ≤ γ₁ ^ 2 * (ε / γ₀) + (γ₁ + 1) * ε := by
          gcongr
      _ = _ := by ring
  have e : P⁻¹ - 1 = P⁻¹ * (1 - P) := by field_simp
  rw [e, abs_mul, abs_of_pos hPinv, abs_sub_comm, mul_assoc]
  gcongr

/-- **The constant of the symbols `σ_{μν}` at small momenta** (`abs_sigma_sub_one_le`):
`γ₁/γ₀² · (γ₁²/γ₀ + γ₁ + 1) · K`, with `γ₀ = (2/π)^{12}` and
`γ₁ = π²/4 + π²(4(π²/3 - 1))^4` the bounds of `Δ₀ φ_μ` (`phi_bounds`, Core
`prop:momentum-space`(iii)) and `K = 1/4 + (4(π²/3 - 1))^4/4` that of
`abs_Del0_mul_phi_sub_one_le`. -/
def sigmaSmallConst : ℝ :=
  let γ₀ : ℝ := (2 / Real.pi) ^ 12
  let γ₁ : ℝ := Real.pi ^ 2 / 4 + Real.pi ^ 2 * (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4
  γ₁ / γ₀ ^ 2 * (γ₁ ^ 2 / γ₀ + γ₁ + 1) * (1 / 4 + (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4 / 4)

theorem sigmaSmallConst_nonneg : 0 ≤ sigmaSmallConst := by
  have := Real.pi_pos
  dsimp only [sigmaSmallConst]
  positivity

/-- **The symbols `σ_{μν}` at small momenta** (what the proof of Supplement `S-prop:gaussian-total`,
"The symbols", uses of Core `lem:action-coefficient`(iii), read on the closed form
`eq:minimal-form` of the symbol of the action): `|σ_{μν}(p) - 1| ≤ C|p|²` with the constant
`C = sigmaSmallConst`, for every `r`, all `μ, ν` and every `p ∈ [-π, π]^4 \ {0}`.  Each
`x_λ = Δ₀ φ_λ` is `1 + O(|p|²)` (`abs_Del0_mul_phi_sub_one_le`) and lies in `[γ₀, γ₁]`
(`phi_bounds`), and `σ_{μν}` is the mean `(x_μ x_ν Σ_λ w_λ/x_λ)⁻¹` (`sigma_eq_inv_mean`,
`abs_inv_mul_mul_sum_div_sub_one_le`). -/
theorem abs_sigma_sub_one_le (r : ℕ) (μ ν : Fin 4) {p : Fin 4 → ℝ}
    (hp : ∀ i, |p i| ≤ Real.pi) (hp0 : p ≠ 0) :
    |sigma r μ ν p - 1| ≤ sigmaSmallConst * ∑ i, p i ^ 2 := by
  have := Real.pi_pos
  rw [sigma_eq_inv_mean r μ ν hp hp0]
  refine (abs_inv_mul_mul_sum_div_sub_one_le (by positivity) (fun l ↦ Del0 p * phi r l p)
    (fun l ↦ phi_bounds r l hp hp0) (fun l ↦ abs_Del0_mul_phi_sub_one_le r l hp hp0) _
    (fun l ↦ div_nonneg (sq_nonneg _) (Del0_pos hp hp0).le)
    (sum_norm_d1sym_sq_div_Del0 (Del0_pos hp hp0).ne') μ ν).trans_eq ?_
  dsimp only [sigmaSmallConst]
  ring

/-- **The symbols `σ_{μν}` at small momenta**, the form with a constant: there is a number
`C ≥ 0` such that `|σ_{μν}(p) - 1| ≤ C|p|²` for every `r`, all `μ, ν` and every
`p ∈ [-π, π]^4 \ {0}` (`abs_sigma_sub_one_le`). -/
theorem exists_abs_sigma_sub_one_le_sum_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ), (∀ i, |p i| ≤ Real.pi) →
      p ≠ 0 → |sigma r μ ν p - 1| ≤ C * ∑ i, p i ^ 2 :=
  ⟨sigmaSmallConst, sigmaSmallConst_nonneg, fun r μ ν _ hp hp0 ↦ abs_sigma_sub_one_le r μ ν hp hp0⟩

end CoreLean.MomentumSymbols
