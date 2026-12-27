module

public import CoreLean.ActionSymbolZero
public import CoreLean.MomentumFibre
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.SumSq
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.ChordDefect

/-!
# Elementary bounds of upstream's momentum-space symbols

Facts about upstream's symbols `MomentumSymbols.phi`, `uk`, `vs`, `dsym`, `shift` (Core
`def:symbols`, `prop:momentum-space`) which upstream uses but proves inline, where it needs them,
and which the minimiser of Supplement `S-lem:alias-summability` and the levels of
`S-lem:level-sums` use again.  They are stated in upstream's namespace `CoreLean.MomentumSymbols`.

## Main statements

* `Del0_eq_sum_cos`, `Del0_zero`, `Del0_neg`, `Del0_nonneg`, `contDiff_Del0`, `continuous_Del0`:
  `Δ₀(p) = Σ_μ (2 - 2 cos p_μ)` is a smooth, even, nonnegative function vanishing at `0`.
* `sum_sq_sub_Del0`: `|p|² - Δ₀(p) = Σ_μ chordDefect p_μ` (`Real.chordDefect`).
* `Del0_pos`, `Del_shift_pos`, `uk_ne_zero`: the positivity of `Δ₀(p)`, of `Δ` at the aliases
  of `p`, and of `|u_k(p)|`, for `p ∈ [-π, π]^4 \ {0}` (Core `prop:momentum-space`(i), (ii)).
* `phi_pos`, `inv_phi_le`: `φ_μ(p) > 0` and `φ_μ(p)⁻¹ ≤ γ_0⁻¹ Δ₀(p)`, `γ_0 = (2/π)^{12}`, for
  `p ∈ [-π, π]^4 \ {0}` (Core `prop:momentum-space`(iii), from `phi_bounds`).
* `abs_uk_le_one`: `|u_k(p)| ≤ 1` (Core `prop:momentum-space`(i)).
* `uk_one`, `vs_one`: at the ratio `1` of the scales the symbols of the average are `1`.
* `pi_mul_abs_le_abs_shift`, `pi_sq_mul_sum_sq_le_sum_shift_sq`: `|p + 2πm|_μ ≥ π |m_μ|` and
  `|p + 2πm|² ≥ π² |m|²` for `p ∈ [-π, π]^4`.
* `vs_mul_dsym`: `v_n(a P_μ) · a ∂_μ(P) = e^{i a P_μ} - 1`, the symbols of two scales
  (upstream's `vs_mul_diff` at the momentum of a coarser lattice).
* `sum_box_prod_eq`, `sum_box_prod_le_of_hasSum`: a sum over the aliases `m ∈ box r` of a product
  `∏_μ f(m_μ)` is the fourth power of a sum over `|j| ≤ r` (Mathlib's `Finset.sum_pow'`), so at
  most `(Σ_{j ∈ ℤ} f(j))^4`.
* `phi_eq_sum_phiTerm`, `phiTerm_nonneg`: `φ_μ(p)` is the sum of its terms at the aliases
  `p + 2πm` (Core `eq:phi-symbol`, upstream's `phiTerm r μ m p`), which are nonnegative.
* `sum_norm_d1sym_sq_div_Del0`: the weights `|∂¹_λ|²/Δ₀` of `σ_{μν}` sum to one.
* `star_d1sym_dotProduct_d1sym_ne_zero`: `|∂¹(p)|² ≠ 0` for `p ∈ [-π, π]^4 \ {0}`.

## Implementation notes

Upstream candidates, for `CoreLean/MomentumPhi.lean`, `CoreLean/MomentumSums.lean` and
`CoreLean/MomentumFibre.lean`.  Upstream proves `phi_pos` inline in `MomentumFibre` (the proof of
`fibre_minimum`) and in `MomentumSums` (`sigma_bounds`), and `abs_uk_le_one` inline in
`MomentumPhi` (the term `l = 0` of `phi_bounds`); these copies would become uses of the lemmas
here.  `|p|² > 0` for `p ≠ 0` is `Fintype.sum_sq_pos_iff` (ForMathlib), of which upstream's
`SFOneLayer.sum_sq_pos` is the case `Fin 4 → ℝ`.

## References

* Core `def:symbols`, `prop:momentum-space`(i)–(iii), `eq:phi-symbol`.
* Supplement `S-lem:alias-summability`, `S-eq:plaquette-average`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.MomentumSymbols

/-! ### The symbol of the Laplacian of the unit lattice -/

/-- `Δ₀(p) = Σ_μ (2 - 2 cos p_μ)`. -/
theorem Del0_eq_sum_cos (p : Fin 4 → ℝ) : Del0 p = ∑ μ, (2 - 2 * Real.cos (p μ)) := by
  simp only [Del0, Complex.norm_exp_I_mul_ofReal_sub_one_sq]

@[simp]
theorem Del0_zero : Del0 0 = 0 := by
  simp [Del0_eq_sum_cos]

/-- `Δ₀` is even. -/
@[simp]
theorem Del0_neg (p : Fin 4 → ℝ) : Del0 (-p) = Del0 p := by
  simp only [Del0_eq_sum_cos, Pi.neg_apply, Real.cos_neg]

theorem Del0_nonneg (p : Fin 4 → ℝ) : 0 ≤ Del0 p :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem contDiff_Del0 {n : WithTop ℕ∞} : ContDiff ℝ n Del0 := by
  simp only [funext Del0_eq_sum_cos]
  fun_prop

theorem continuous_Del0 : Continuous Del0 :=
  contDiff_Del0.continuous (n := 0)

/-- **The defect of `Δ₀`** from `|p|²`, by coordinates: `|p|² - Δ₀(p) = Σ_μ chordDefect p_μ`. -/
theorem sum_sq_sub_Del0 (p : Fin 4 → ℝ) :
    ∑ μ, p μ ^ 2 - Del0 p = ∑ μ, Real.chordDefect (p μ) := by
  rw [Del0_eq_sum_cos, ← sum_sub_distrib]
  rfl

/-- `Δ₀(p) > 0` for `p ∈ [-π, π]^4 \ {0}` (`Del0_bounds`). -/
theorem Del0_pos {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) (hp0 : p ≠ 0) : 0 < Del0 p :=
  lt_of_lt_of_le (by have := Real.pi_pos; have := Fintype.sum_sq_pos_iff.2 hp0; positivity)
    (Del0_bounds hp).1

/-- `Δ(p + 2πm) > 0` at the aliases `m ∈ box r` of `p ∈ [-π, π]^4 \ {0}`, for `n = 2r + 1` (Core
`prop:momentum-space`(ii), `Del_ge`). -/
theorem Del_shift_pos (r : ℕ) {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) (hp0 : p ≠ 0)
    {m : Fin 4 → ℤ} (hm : m ∈ box r) : 0 < Del (2 * r + 1) (shift p m) :=
  lt_of_lt_of_le
    (by have := Real.pi_pos; have := Fintype.sum_sq_pos_iff.2 (shift_ne_zero hp hp0 m); positivity)
    (Del_ge _ (by omega) fun μ ↦ by simpa using shift_range hp hm μ)

/-- `u_k(p) ≠ 0` for `p ∈ [-π, π]^4`: `|u_k(p)| ≥ (2/π)^4` (Core `prop:momentum-space`(i),
`uf_lower`). -/
theorem uk_ne_zero {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) :
    uk n p ≠ 0 :=
  prod_ne_zero_iff.2 fun ν _ h ↦ by
    have := uf_lower n hn (hp ν)
    rw [h, abs_zero] at this
    exact (div_pos two_pos Real.pi_pos).not_ge this

/-- `φ_μ(p) > 0` for `p ∈ [-π, π]^4 \ {0}` (Core `prop:momentum-space`(iii), `phi_bounds`). -/
theorem phi_pos (r : ℕ) (μ : Fin 4) {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) (hp0 : p ≠ 0) :
    0 < phi r μ p :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (phi_bounds r μ hp hp0).1)
    (Del0_pos hp hp0).le

/-- **`φ_μ(p)⁻¹ ≤ γ_0⁻¹ Δ₀(p)`** for `p ∈ [-π, π]^4 \ {0}`, with `γ_0 = (2/π)^{12}` (Core
`prop:momentum-space`(iii), `phi_bounds`). -/
theorem inv_phi_le (r : ℕ) (μ : Fin 4) {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) (hp0 : p ≠ 0) :
    (phi r μ p)⁻¹ ≤ ((2 / Real.pi) ^ 12)⁻¹ * Del0 p := by
  have hφ := phi_pos r μ hp hp0
  have := Real.pi_pos
  rw [inv_le_iff_one_le_mul₀ hφ, mul_assoc, le_inv_mul_iff₀ (by positivity), mul_one]
  exact (phi_bounds r μ hp hp0).1

/-- **`|p + 2πm|_μ ≥ π |m_μ|`** for `|p_μ| ≤ π`: the components of an alias `p + l`, `l = 2πm`, are
at least `π |m_μ|` in modulus (the proof of Supplement `S-lem:alias-summability`(iii)). -/
theorem pi_mul_abs_le_abs_shift {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi) (m : Fin 4 → ℤ)
    (μ : Fin 4) : Real.pi * |(m μ : ℝ)| ≤ |shift p m μ| := by
  have hπ := Real.pi_pos
  rcases eq_or_ne (m μ) 0 with h | h
  · simp [h]
  have h1 : (1 : ℝ) ≤ |(m μ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  have := abs_sub_abs_le_abs_add (2 * Real.pi * (m μ : ℝ)) (p μ)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), add_comm] at this
  have := hp μ
  simp only [shift]
  nlinarith

/-- `|u_k(p)| ≤ 1`: each factor of `u_k` is a mean of numbers of modulus one (Core
`prop:momentum-space`(i), `uf_abs_le_one`). -/
theorem abs_uk_le_one {n : ℕ} (hn : 1 ≤ n) (p : Fin 4 → ℝ) : |uk n p| ≤ 1 := by
  rw [uk, abs_prod]
  exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun μ _ ↦ uf_abs_le_one n hn _

/-- **The symbols of two scales**: for the ratios `n = a_i/a_0` and `N = a_k/a_0` of the spacings
of a level `i` and of the coarse lattice to that of the finest one, and `a = n/N = a_i/a_k`,
`v_n(a P_μ) · a ∂_μ(P) = e^{i a P_μ} - 1` with the fine difference symbol `∂ = ∂^{(N)}`: the
difference of the level is the mean of the fine differences along a straight path of `n` fine
bonds (upstream's `vs_mul_diff`, read at the momentum `a P` of the level).  Supplement
`S-eq:plaquette-average` uses it for the level `i`, `n = L^i`, `N = L^k`. -/
theorem vs_mul_dsym {n N : ℕ} (hn : 1 ≤ n) (hN : N ≠ 0) {a : ℝ} (ha : a * N = n)
    (P : Fin 4 → ℝ) (μ : Fin 4) :
    vs n (a * P μ) * (a * dsym N P μ) = Complex.exp (Complex.I * (a * P μ : ℝ)) - 1 := by
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hN₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hn₀ (by rw [← ha, zero_mul])
  have haC : (a : ℂ) * N = n := by exact_mod_cast ha
  have h := vs_mul_diff n hn (a * P μ)
  rw [show (1 / (n : ℝ)) * (a * P μ) = 1 / N * P μ by rw [← ha]; field_simp] at h
  rw [← h, dsym]
  congr 1
  push_cast
  rw [← haC]
  field_simp

/-- `|p + 2πm|² ≥ π² |m|²` for `p ∈ [-π, π]^4`. -/
theorem pi_sq_mul_sum_sq_le_sum_shift_sq {p : Fin 4 → ℝ} (hp : ∀ ν, |p ν| ≤ Real.pi)
    (m : Fin 4 → ℤ) : Real.pi ^ 2 * ∑ μ, (m μ : ℝ) ^ 2 ≤ ∑ μ, shift p m μ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  have := pow_le_pow_left₀ (by positivity) (pi_mul_abs_le_abs_shift hp m μ) 2
  rwa [mul_pow, sq_abs, sq_abs] at this

/-- **A product over the aliases is a power**: `Σ_{m ∈ box r} ∏_μ f(m_μ) = (Σ_{|j| ≤ r} f(j))^4`,
Mathlib's `Finset.sum_pow'` for the box. -/
theorem sum_box_prod_eq {M : Type*} [CommSemiring M] (r : ℕ) (f : ℤ → M) :
    ∑ m ∈ box r, ∏ μ, f (m μ) = (∑ j ∈ Icc (-(r : ℤ)) r, f j) ^ 4 :=
  (sum_pow' _ f 4).symm

/-- `Σ_{m ∈ box r} ∏_μ f(m_μ) ≤ (Σ_{j ∈ ℤ} f(j))^4` for `f ≥ 0` (`sum_box_prod_eq`): the sums
over the aliases of a product weight are bounded uniformly in `r`. -/
theorem sum_box_prod_le_of_hasSum (r : ℕ) {f : ℤ → ℝ} {a : ℝ} (hf : ∀ j, 0 ≤ f j)
    (h : HasSum f a) : ∑ m ∈ box r, ∏ μ, f (m μ) ≤ a ^ 4 := by
  rw [sum_box_prod_eq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ hf _) (sum_le_hasSum _ (fun j _ ↦ hf j) h) 4

/-! ### The terms of `φ_μ` and the weights of `σ_{μν}` -/

/-- `φ_μ(p)` is the sum over `m ∈ box r` of its terms at the aliases `p + 2πm` (Core
`eq:phi-symbol`), the definition of `phi`. -/
theorem phi_eq_sum_phiTerm (r : ℕ) (μ : Fin 4) (p : Fin 4 → ℝ) :
    phi r μ p = ∑ m ∈ box r, phiTerm r μ m p :=
  rfl

/-- The terms of `φ_μ` are nonnegative. -/
theorem phiTerm_nonneg (r : ℕ) (μ : Fin 4) (m : Fin 4 → ℤ) (p : Fin 4 → ℝ) :
    0 ≤ phiTerm r μ m p :=
  div_nonneg (by positivity) (by unfold Del; positivity)

/-- **The weights of `σ_{μν}` sum to one**: `Σ_λ |∂¹_λ(p)|²/Δ₀(p) = 1` where `Δ₀(p) ≠ 0`, since
`Δ₀ = Σ_λ |∂¹_λ|²` (Core `eq:minimal-form`; the proof of `sigma_bounds`). -/
theorem sum_norm_d1sym_sq_div_Del0 {p : Fin 4 → ℝ} (h : Del0 p ≠ 0) :
    ∑ l, ‖d1sym p l‖ ^ 2 / Del0 p = 1 := by
  rw [← sum_div]
  exact div_self h

/-- `|∂¹(p)|² = ∂¹(p)^* ∂¹(p) ≠ 0` for `p ∈ [-π, π]^4 \ {0}`: it is `Δ₀(p)` (`Del0_pos`). -/
theorem star_d1sym_dotProduct_d1sym_ne_zero {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ Real.pi)
    (hp0 : p ≠ 0) : star (d1sym p) ⬝ᵥ d1sym p ≠ 0 := by
  have h : star (d1sym p) ⬝ᵥ d1sym p = ((MomentumMinimal.nsq (d1sym p) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      MomentumMinimal.nsq, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [h, nsq_d1sym, Complex.ofReal_ne_zero]
  exact (Del0_pos hp hp0).ne'

/-- **The average of ratio `1` has the symbol `u = 1`**: `u_1(p) = ∏_ν sin(p_ν/2)/sin(p_ν/2) = 1`
(with the value `1` where the sine vanishes). -/
@[simp]
theorem uk_one (p : Fin 4 → ℝ) : uk 1 p = 1 :=
  prod_eq_one fun ν _ ↦ by
    rw [uf]
    split_ifs with h
    · rfl
    · simp only [Nat.cast_one, mul_one, one_mul] at h ⊢
      exact div_self h

/-- **The average of ratio `1` has the symbols `v_μ = 1`**: `v_1(p) = (e^{ip} - 1)/(e^{ip} - 1) = 1`
(with the value `1` where the denominator vanishes). -/
@[simp]
theorem vs_one (p : ℝ) : vs 1 p = 1 := by
  rw [vs]
  split_ifs with h
  · rfl
  · simp only [Nat.cast_one, div_one, one_mul] at h ⊢
    exact div_self h

end CoreLean.MomentumSymbols
