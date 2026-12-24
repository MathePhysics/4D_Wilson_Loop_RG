module

public import CoreLean.WilsonLoop.Core.MinimalSymbolTaylor
public import CoreLean.WilsonLoop.Core.MomentumScales
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.HilbertSchmidt

@[expose] public section

/-!
# The periodicity and the size of the symbol of the minimal form

The symbol `Δ̂_k(p)` of the minimal form (`minimalSymbol`) is `2π`-periodic in each coordinate of
the momentum, and it is of the order `|p|²`, uniformly in the scale `k` and in `p ∈ ℝ⁴`:
`‖Δ̂_k(p)‖ ≤ C |p|²` and `‖Δ̂_k(p)‖ ≤ C`.  The first bound is the bound
`‖Δ_{k+1}(p)‖ ≤ C γ₁ |p|²` of the leg `j₁ = Q_{k+1}^T Δ_{k+1} B` of Supplement `S-eq:current-leg`
(step (c) of the proof of `S-prop:current-terms`).

The periodicity comes from that of upstream's symbols: the term of `φ_μ` at the alias
`p + 2πm` (`phiSummand`) is `2πn`-periodic in `m` (`n = 2r + 1`, `uk_shift_nsmul`,
`vs_add_two_pi_mul`, `Del_shift_nsmul`), so the sum over the aliases `m ∈ box r`, a set of
representatives of `(ℤ/n)⁴`, does not see a shift of `p` by `2πl` (`sum_box_add_of_periodic`).
The weights `σ_{μν}(p)` are then bounded by `γ'_1` on all of `ℝ⁴`, not only on `[-π, π]⁴ \ {0}`
(`sigma_le_minimalFormUpperConst`).

## Main statements

* `MomentumSymbols.sum_box_add_of_periodic`: a sum over `box r` of a function `(2r + 1)`-periodic
  in each coordinate is invariant under translations.
* `MomentumSymbols.phi_shift`, `MomentumSymbols.sigma_shift`, `MomentumSymbols.d1sym_shift`,
  `minimalSymbol_shift`: the `2π`-periodicity of `φ_μ`, `σ_{μν}`, `∂¹` and `Δ̂_k`.
* `MomentumSymbols.exists_abs_shift_le_pi`: every momentum has an alias in `[-π, π]⁴`.
* `MomentumSymbols.sigma_nonneg`, `sigma_le_minimalFormUpperConst`: `0 ≤ σ_{μν}(p) ≤ γ'_1` for
  all `p`.
* `norm_minimalSymbol_le_sum_sq`, `norm_minimalSymbol_le`: `‖Δ̂_k(p)‖ ≤ 20 γ'_1 |p|²` and
  `‖Δ̂_k(p)‖ ≤ 80 γ'_1`, for all `k` and `p`.

## References

* Supplement `S-prop:current-terms` (step (c) of its proof), `S-eq:current-leg`.
* Core `prop:momentum-space`(iv), `eq:minimal-form`.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.MomentumSymbols

/-! ### The periodicity of the symbols -/

/-- **A sum over the aliases of a periodic function is invariant under translations**: if
`F(m + (2r + 1) k) = F(m)` for all `m, k`, then `Σ_{m ∈ box r} F(m + l) = Σ_{m ∈ box r} F(m)`,
`box r` being a set of representatives of `(ℤ/(2r + 1))⁴` (`boxLow`). -/
theorem sum_box_add_of_periodic {M : Type*} [AddCommMonoid M] (r : ℕ) {F : (Fin 4 → ℤ) → M}
    (hF : ∀ m k, F (m + ((2 * r + 1 : ℕ) : ℤ) • k) = F m) (l : Fin 4 → ℤ) :
    ∑ m ∈ box r, F (m + l) = ∑ m ∈ box r, F m := by
  have hlow (m : Fin 4 → ℤ) : F (boxLow r m) = F m := by
    conv_rhs => rw [← boxLow_add_nsmul_boxHigh r m]
    rw [hF]
  have hinv {m : Fin 4 → ℤ} (hm : m ∈ box r) (l' : Fin 4 → ℤ) :
      boxLow r (boxLow r (m + l') - l') = m := by
    have e : boxLow r (m + l') - l' = m + ((2 * r + 1 : ℕ) : ℤ) • -boxHigh r (m + l') := by
      have h := boxLow_add_nsmul_boxHigh r (m + l')
      funext μ
      have hμ := congrFun h μ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hμ ⊢
      linarith
    rw [e, boxLow_add_nsmul hm]
  refine sum_nbij' (fun m ↦ boxLow r (m + l)) (fun m ↦ boxLow r (m - l))
    (fun m _ ↦ boxLow_mem r _) (fun m _ ↦ boxLow_mem r _) (fun m hm ↦ hinv hm l)
    (fun m hm ↦ ?_) fun m _ ↦ (hlow _).symm
  simpa [sub_eq_add_neg] using hinv hm (-l)

/-- **`Δ` of the ratio `n` is `2πn`-periodic**: `Δ_n(p + 2πnl) = Δ_n(p)`. -/
theorem Del_shift_nsmul (n : ℕ) (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) :
    Del n (shift p ((n : ℤ) • l)) = Del n p := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Del]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine sum_congr rfl fun μ _ ↦ ?_
  have e : Complex.I * (((1 / n : ℝ) * shift p ((n : ℤ) • l) μ : ℝ) : ℂ) =
      Complex.I * (((1 / n : ℝ) * p μ : ℝ) : ℂ) + (l μ : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [shift, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    push_cast
    field_simp
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The terms of `φ_μ` are periodic in the alias**: the term at `m + (2r + 1) k` is the term
at `m`. -/
theorem phiTerm_add_nsmul (r : ℕ) (μ : Fin 4) (p : Fin 4 → ℝ) (m k : Fin 4 → ℤ) :
    phiSummand r μ p (m + ((2 * r + 1 : ℕ) : ℤ) • k) = phiSummand r μ p m := by
  have hodd : Odd (2 * r + 1) := odd_two_mul_add_one r
  have hv : vs (2 * r + 1) (shift (shift p m) (((2 * r + 1 : ℕ) : ℤ) • k) μ) =
      vs (2 * r + 1) (shift p m μ) := by
    simpa [shift, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] using
      vs_add_two_pi_mul (n := 2 * r + 1) (shift p m μ) (k μ)
  simp only [phiSummand, shift_add, uk_shift_nsmul hodd, Del_shift_nsmul, hv]

/-- **`φ_μ` is `2π`-periodic**: `φ_μ(p + 2πl) = φ_μ(p)`. -/
@[simp]
theorem phi_shift (r : ℕ) (μ : Fin 4) (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) :
    phi r μ (shift p l) = phi r μ p := by
  simp only [phi_eq_sum_phiTerm, phiSummand, ← shift_add]
  simp_rw [add_comm l]
  exact sum_box_add_of_periodic r (F := phiSummand r μ p) (phiTerm_add_nsmul r μ p) l

/-- `e^{i(x + 2πm)} = e^{ix}`. -/
theorem exp_I_mul_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) (μ : Fin 4) :
    Complex.exp (Complex.I * shift p l μ) = Complex.exp (Complex.I * p μ) := by
  rw [show Complex.I * (shift p l μ : ℂ) = Complex.I * p μ + l μ * (2 * Real.pi * Complex.I) by
    simp only [shift]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **`∂¹` is `2π`-periodic**: `∂¹(p + 2πl) = ∂¹(p)`. -/
@[simp]
theorem d1sym_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) : d1sym (shift p l) = d1sym p := by
  funext μ
  simp only [d1sym, exp_I_mul_shift]

/-- **`Δ₀` is `2π`-periodic**: `Δ₀(p + 2πl) = Δ₀(p)`. -/
@[simp]
theorem Del0_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) : Del0 (shift p l) = Del0 p := by
  simp only [Del0, exp_I_mul_shift]

/-- **`σ_{μν}` is `2π`-periodic**: `σ_{μν}(p + 2πl) = σ_{μν}(p)`. -/
@[simp]
theorem sigma_shift (r : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) :
    sigma r μ ν (shift p l) = sigma r μ ν p := by
  simp only [sigma, Del0_shift, phi_shift, exp_I_mul_shift]

/-- **Every momentum has an alias in `[-π, π]⁴`**: `|p_μ + 2πl_μ| ≤ π` for some `l ∈ ℤ⁴`
(`toIocMod`). -/
theorem exists_abs_shift_le_pi (p : Fin 4 → ℝ) : ∃ l : Fin 4 → ℤ, ∀ μ, |shift p l μ| ≤ Real.pi := by
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨fun μ ↦ -toIocDiv h2π (-Real.pi) (p μ), fun μ ↦ ?_⟩
  have hmem := toIocMod_mem_Ioc h2π (-Real.pi) (p μ)
  rw [Set.mem_Ioc] at hmem
  have e : shift p (fun μ ↦ -toIocDiv h2π (-Real.pi) (p μ)) μ = toIocMod h2π (-Real.pi) (p μ) := by
    simp only [shift, toIocMod, zsmul_eq_mul, Int.cast_neg]
    ring
  rw [e, abs_le]
  constructor <;> linarith [Real.pi_pos]

/-! ### The sign of the weights `σ_{μν}` -/

/-- `σ_{μν}(p) ≥ 0` for every `p`: it is the inverse of a product of nonnegative factors. -/
theorem sigma_nonneg (r : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) : 0 ≤ sigma r μ ν p := by
  have hD : 0 ≤ Del0 p := by unfold Del0; positivity
  have hφ (κ : Fin 4) : 0 ≤ phi r κ p := by
    rw [phi_eq_sum_phiTerm]
    exact sum_nonneg fun m _ ↦ phiTerm_nonneg r κ p m
  unfold sigma
  have := hφ μ
  have := hφ ν
  refine inv_nonneg.2 (mul_nonneg (by positivity) (sum_nonneg fun κ _ ↦ ?_))
  have := hφ κ
  positivity

end CoreLean.MomentumSymbols

namespace CoreLean.WilsonLoop

open MomentumSymbols

/-! ### The weights `σ_{μν}` on all momenta -/

/-- **The upper bound of `σ_{μν}` on all momenta**: `σ_{μν}(p) ≤ γ'_1` for every `p ∈ ℝ⁴`.  On
`[-π, π]⁴ \ {0}` it is upstream's `sigma_bounds`; `σ_{μν}` is `2π`-periodic (`sigma_shift`), and
`σ_{μν}(0) = 0⁻¹ = 0`. -/
theorem sigma_le_minimalFormUpperConst (r : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    sigma r μ ν p ≤ minimalFormUpperConst := by
  obtain ⟨l, hl⟩ := exists_abs_shift_le_pi p
  rw [← sigma_shift r μ ν p l]
  rcases eq_or_ne (shift p l) 0 with h | h
  · rw [h]
    simp only [sigma, Del0, Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, norm_zero]
    norm_num
    exact minimalFormUpperConst_pos.le
  · exact (sigma_bounds r μ ν hl h).2

/-! ### The size of `Δ̂_k` -/

/-- **`Δ̂_k` is `2π`-periodic**: `Δ̂_k(p + 2πl) = Δ̂_k(p)`. -/
@[simp]
theorem minimalSymbol_shift (r : ℕ) (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) :
    minimalSymbol r (shift p l) = minimalSymbol r p := by
  simp only [minimalSymbol, curvatureVector, sigma_shift, d1sym_shift]

/-- **The size of `Δ̂_k` by that of `∂¹`**: if `|∂¹_μ(p)| ≤ x` for all `μ`, then
`‖Δ̂_k(p)‖ ≤ 20 γ'_1 x²`, for every scale `k` (`2r + 1 = L^k`), from the entries
(`minimalSymbol_apply`) and `0 ≤ σ_{μν} ≤ γ'_1`. -/
theorem norm_minimalSymbol_le_of_norm_d1sym_le (r : ℕ) {p : Fin 4 → ℝ} {x : ℝ}
    (h : ∀ μ, ‖d1sym p μ‖ ≤ x) : ‖minimalSymbol r p‖ ≤ 20 * minimalFormUpperConst * x ^ 2 := by
  have hx : 0 ≤ x := (norm_nonneg _).trans (h 0)
  set γ := minimalFormUpperConst
  have hγ : 0 ≤ γ := minimalFormUpperConst_pos.le
  have hterm (c c' a b : Fin 4) :
      ‖(sigma r c c' p : ℂ) * (d1sym p a * star (d1sym p b))‖ ≤ γ * x ^ 2 := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (sigma_nonneg ..),
      sq]
    exact mul_le_mul (sigma_le_minimalFormUpperConst ..)
      (mul_le_mul (h a) (h b) (norm_nonneg _) hx) (by positivity) hγ
  refine (l2_opNorm_le_of_apply_eq_ite_sum_sub (minimalSymbol_apply r p)
    (fun a μ ↦ hterm a μ μ μ) (fun a b ↦ hterm a b a b)).trans_eq ?_
  rw [Fintype.card_fin]
  ring

/-- **`Δ̂_k(p) = O(|p|²)` on all momenta, uniformly in the scale** (the bound
`‖Δ_{k+1}(p)‖ ≤ C γ₁ |p|²` of the leg of Supplement `S-eq:current-leg`):
`‖Δ̂_k(p)‖ ≤ 20 γ'_1 Σ_μ p_μ²` for every `k` and every `p ∈ ℝ⁴`, from `|∂¹_μ(p)| ≤ |p_μ|`. -/
theorem norm_minimalSymbol_le_sum_sq (r : ℕ) (p : Fin 4 → ℝ) :
    ‖minimalSymbol r p‖ ≤ 20 * minimalFormUpperConst * ∑ μ, p μ ^ 2 := by
  have h (μ : Fin 4) : ‖d1sym p μ‖ ≤ √(∑ ν, p ν ^ 2) := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (single_le_sum (fun ν _ ↦ sq_nonneg (p ν)) (mem_univ μ))
  simpa [Real.sq_sqrt (sum_nonneg fun ν _ ↦ sq_nonneg (p ν))] using
    norm_minimalSymbol_le_of_norm_d1sym_le r h

/-- **`Δ̂_k` is bounded uniformly in the scale and the momentum**: `‖Δ̂_k(p)‖ ≤ 80 γ'_1`, from
`|∂¹_μ(p)| ≤ 2`. -/
theorem norm_minimalSymbol_le (r : ℕ) (p : Fin 4 → ℝ) :
    ‖minimalSymbol r p‖ ≤ 80 * minimalFormUpperConst := by
  have h (μ : Fin 4) : ‖d1sym p μ‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_I_mul_ofReal, norm_one]
    norm_num
  have := norm_minimalSymbol_le_of_norm_d1sym_le r h
  linarith

end CoreLean.WilsonLoop
