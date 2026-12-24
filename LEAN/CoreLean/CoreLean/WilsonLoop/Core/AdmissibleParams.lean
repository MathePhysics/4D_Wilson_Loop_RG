module

public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.FactorField
public import CoreLean.CascadeFactor
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Admissible systems of parameters

Core (`BALABAN_CORE.tex`) `def:admissible`, with `lem:factor-field`(i) and `lem:cascade-factor`.

* `ThresholdData`: the exponents and the constants `β₀, c_g, γ, r, p₀, p₁, q₀, q₁, A₀, A₁, C^α₀, C^α₁`.
* `StepNumbers C`: the numbers `g_j, ε_j, ϑ_j, α_{0,j}, α_{1,j}, κ_s` of a system of parameters
  (`def:parameters`; the powers `M, M₂, R_j` are those of `C`), with the numbers `ĝ_j`.
* `StepNumbers.IsAdmissible`: `def:admissible` (i)–(v).
* `ThresholdData.δ'`, `ThresholdData.IsDepth`: the threshold and the depth of the operation.
* `StepNumbers.IsAdmissible.radius_le`, `.radius_mono`: `lem:factor-field`(i).
* `cascade_factor`: `lem:cascade-factor`.
-/

open Finset Filter

noncomputable section

namespace CoreLean.WilsonLoop

/-- The exponents and the constants of `def:admissible`. -/
structure ThresholdData where
  β₀ : ℝ
  β₀_pos : 0 < β₀
  β₀_le : β₀ ≤ Real.sqrt 2 - 1
  cg : ℝ
  cg_pos : 0 < cg
  γ : ℝ
  γ_pos : 0 < γ
  r : ℝ
  two_le_r : 2 ≤ r
  p₀ : ℝ
  p₁ : ℝ
  p₁_lt : p₁ < p₀
  q₀ : ℝ
  q₁ : ℝ
  A₀ : ℝ
  A₀_pos : 0 < A₀
  A₁ : ℝ
  A₁_pos : 0 < A₁
  Cα₀ : ℝ
  Cα₀_pos : 0 < Cα₀
  Cα₁ : ℝ
  Cα₁_pos : 0 < Cα₁

/-- The numbers of a system of parameters (`def:parameters`) with the reference couplings `ĝ`. -/
structure StepNumbers where
  /-- The couplings `g_j`. -/
  g : ℕ → ℝ
  /-- The reference couplings `ĝ_j`. -/
  ĝ : ℕ → ℝ
  ε : ℕ → ℝ
  ϑ : ℕ → ℝ
  α₀ : ℕ → ℝ
  α₁ : ℕ → ℝ
  κs : ℝ

/-- `log x^{-2}`. -/
def logInv (x : ℝ) : ℝ := Real.log (x⁻¹ ^ 2)

theorem logInv_eq {x : ℝ} : logInv x = -(2 * Real.log x) := by
  rw [logInv, Real.log_pow, Real.log_inv]; push_cast; ring

theorem logInv_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : logInv y ≤ logInv x := by
  rw [logInv_eq, logInv_eq]
  linarith only [Real.log_le_log hx h]

namespace StepNumbers

variable (s : StepNumbers) (D : ThresholdData) (C : CubeSystem)

/-- **Admissible systems of parameters** (`def:admissible`). -/
structure IsAdmissible : Prop where
  κs_pos : 0 < s.κs
  κs_le : s.κs ≤ 1
  ĝ_pos : ∀ j ≤ C.k, 0 < s.ĝ j
  ĝ_mono : ∀ j < C.k, s.ĝ j ≤ s.ĝ (j + 1)
  ĝ_le : ∀ j ≤ C.k, s.ĝ j ≤ D.γ
  /-- (i) -/
  ĝ_le_g : ∀ j ≤ C.k, s.ĝ j ≤ s.g j
  /-- (i) -/
  g_le_ĝ : ∀ j ≤ C.k, s.g j ≤ Real.sqrt (3 / 2) * s.ĝ j
  /-- (ii) -/
  g_growth : ∀ m n, m < n → n ≤ C.k → s.g n ≤ (1 + D.β₀) * Real.sqrt ((n : ℝ) - m) * s.g m
  /-- (ii) -/
  g_back : ∀ m n, m < n → n ≤ C.k → s.g m ≤ (1 + D.β₀) * s.g n
  /-- (ii) for `ĝ`; the second inequality is `ĝ_mono`. -/
  ĝ_growth : ∀ m n, m < n → n ≤ C.k → s.ĝ n ≤ (1 + D.β₀) * Real.sqrt ((n : ℝ) - m) * s.ĝ m
  /-- (iii) -/
  R_least : ∀ j ≤ C.k, IsLeast {e : ℕ | logInv (s.ĝ j) ^ D.r ≤ (C.L : ℝ) ^ e} (C.eR j)
  /-- (iv) -/
  ε_eq : ∀ j ≤ C.k, s.ε j = D.A₀ * s.ĝ j * logInv (s.ĝ j) ^ D.p₀
  ϑ_eq : ∀ j ≤ C.k, s.ϑ j = D.A₁ / D.A₀ * s.ε j
  α₀_eq : ∀ j ≤ C.k, s.α₀ j = D.Cα₀ * s.ĝ j * logInv (s.ĝ j) ^ D.q₀
  α₁_eq : ∀ j ≤ C.k, s.α₁ j = D.Cα₁ * s.ĝ j * logInv (s.ĝ j) ^ D.q₁
  /-- (v) -/
  gap : ∀ l < C.k, D.cg ≤ (s.ĝ l)⁻¹ ^ 2 - (s.ĝ (l + 1))⁻¹ ^ 2

/-- The threshold `δ'_j = A₁ĝ_j(log ĝ_j^{-2})^{p₁}` of the fluctuation fields of the operation. -/
def δ' (j : ℕ) : ℝ := D.A₁ * s.ĝ j * logInv (s.ĝ j) ^ D.p₁

/-- The exponent `p₀ + q₁ + 7r + 1` of the depth. -/
def _root_.CoreLean.WilsonLoop.ThresholdData.ν (D : ThresholdData) : ℝ := D.p₀ + D.q₁ + 7 * D.r + 1

/-- `N₀` is the number `N₀(j)`: the smallest integer with `N₀ ≥ 2` and `L^{N₀-1} = R_{j-N₀+1}`. -/
def _root_.CoreLean.WilsonLoop.CubeSystem.IsN₀ (C : CubeSystem) (j N₀ : ℕ) : Prop :=
  IsLeast {N : ℕ | 2 ≤ N ∧ N ≤ j + 1 ∧ C.L ^ (N - 1) = C.R (j + 1 - N)} N₀

/-- `N` is the depth at the order `j`: the larger of `N₀ + 1` and of the least `N'` with
`L^{-N'} ≤ (log ĝ_j^{-2})^{-(p₀+q₁+7r+1)}`. -/
def IsDepth (j N₀ N : ℕ) : Prop :=
  C.IsN₀ j N₀ ∧ ∃ N', IsLeast {e : ℕ | ((C.L : ℝ) ^ e)⁻¹ ≤ logInv (s.ĝ j) ^ (-D.ν)} N' ∧
    N = max (N₀ + 1) N'

variable {s D C}

namespace IsAdmissible

theorem ĝ_le_of_le (h : s.IsAdmissible D C) {i l : ℕ} (hil : i ≤ l) (hl : l ≤ C.k) :
    s.ĝ i ≤ s.ĝ l := by
  induction l, hil using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (ih (by omega)).trans (h.ĝ_mono l (by omega))

/-- `ĝ_l^{-2} ≥ ĝ_n^{-2} + c_g(n - l)` for `l ≤ n`. -/
theorem inv_sq_ge (h : s.IsAdmissible D C) {l n : ℕ} (hln : l ≤ n) (hn : n ≤ C.k) :
    (s.ĝ n)⁻¹ ^ 2 + D.cg * ((n : ℝ) - l) ≤ (s.ĝ l)⁻¹ ^ 2 := by
  induction n, hln using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have h1 := ih (by omega)
    have h2 := h.gap n (by omega)
    push_cast
    linarith only [h1, h2]

theorem logInv_ge (h : s.IsAdmissible D C) {j : ℕ} (hj : j ≤ C.k) : logInv D.γ ≤ logInv (s.ĝ j) :=
  logInv_anti (h.ĝ_pos j hj) (h.ĝ_le j hj)

theorem logInv_le (h : s.IsAdmissible D C) {i l : ℕ} (hil : i ≤ l) (hl : l ≤ C.k) :
    logInv (s.ĝ l) ≤ logInv (s.ĝ i) :=
  logInv_anti (h.ĝ_pos i (hil.trans hl)) (h.ĝ_le_of_le hil hl)

/-- **`lem:factor-field`(i)**, the upper bound: `r_g ≤ (1 + β₀)(g - i)^{1/2}r_i` for `i < g`. -/
theorem radius_le (h : s.IsAdmissible D C) (hγ : D.γ < 1) {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {i g : ℕ} (hig : i < g) (hg : g ≤ C.k) :
    c * s.ĝ g * logInv (s.ĝ g) ^ q ≤
      (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * (c * s.ĝ i * logInv (s.ĝ i) ^ q) :=
  FactorField.radius_compare hc (h.ĝ_pos i (by omega)) (h.ĝ_le_of_le hig.le hg)
    ((h.ĝ_le g hg).trans_lt hγ) (h.ĝ_growth i g hig hg) hq

/-- **`lem:factor-field`(i)**, the monotonicity: `r_i ≤ r_g` for `i ≤ g` if `γ ≤ e^{-q}`. -/
theorem radius_mono (h : s.IsAdmissible D C) (hγ : D.γ < 1) {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hγq : D.γ ≤ Real.exp (-q)) {i g : ℕ} (hig : i ≤ g) (hg : g ≤ C.k) :
    c * s.ĝ i * logInv (s.ĝ i) ^ q ≤ c * s.ĝ g * logInv (s.ĝ g) ^ q := by
  have := Cascade.mono_xlog hq (h.ĝ_pos i (hig.trans hg)) (h.ĝ_le_of_le hig hg)
    ((h.ĝ_le g hg).trans hγq) ((h.ĝ_le g hg).trans_lt hγ)
  rw [mul_assoc, mul_assoc]
  simp only [logInv, inv_pow]
  exact mul_le_mul_of_nonneg_left this hc

end IsAdmissible

/-! ### The factors of the cascade -/

variable (s D)

/-- The exponent `r_F = r log 4/log L` (`eq:cascade-factor`). -/
def rF (L : ℕ) : ℝ := D.r * Real.log 4 / Real.log L

/-- `δ̄_l = 2^{7+r}L²(log ĝ_l^{-2})^{r_F}ε_l` (`eq:cascade-factor`). -/
def δbar (L l : ℕ) : ℝ := (2 : ℝ) ^ (7 + D.r) * (L : ℝ) ^ 2 * logInv (s.ĝ l) ^ rF D L * s.ε l

/-- `ε̄_l = (log ĝ_l^{-2})δ̄_l` (`eq:cascade-factor`). -/
def εbar (L l : ℕ) : ℝ := logInv (s.ĝ l) * s.δbar D L l

variable {s D}

theorem rF_nonneg {L : ℕ} (hL : 4 ≤ L) : 0 ≤ rF D L := by
  have h2 := D.two_le_r
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  exact div_nonneg (mul_nonneg (by linarith only [h2]) (Real.log_nonneg (by norm_num)))
    (Real.log_nonneg (by linarith only [hL']))

theorem rF_le {L : ℕ} (hL : 4 ≤ L) : rF D L ≤ D.r := by
  have h2 := D.two_le_r
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog : Real.log 4 ≤ Real.log L := Real.log_le_log (by norm_num) hL'
  rw [rF, div_le_iff₀ (h4.trans_le hlog)]
  exact mul_le_mul_of_nonneg_left hlog (by linarith only [h2])

/-- The number `X` from which on `6 + 2K log z ≤ z`. -/
theorem exists_log_le (K : ℝ) (hK : 0 < K) :
    ∃ X : ℝ, 12 ≤ X ∧ ∀ z, X ≤ z → 6 + 2 * K * Real.log z ≤ z := by
  have h := (Real.isLittleO_log_id_atTop.bound (c := 1 / (4 * K)) (by positivity))
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  refine ⟨max X 12, le_max_right _ _, fun z hz => ?_⟩
  have h12 : (12 : ℝ) ≤ z := (le_max_right _ _).trans hz
  have h1 := hX z ((le_max_left _ _).trans hz)
  have hz0 : (0 : ℝ) ≤ z := by linarith only [h12]
  rw [id, Real.norm_of_nonneg hz0] at h1
  have h2 : 2 * K * Real.log z ≤ 2 * K * (1 / (4 * K) * z) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (by positivity)
  have h3 : 2 * K * (1 / (4 * K) * z) = z / 2 := by field_simp; ring
  linarith only [h2, h3, h12]

theorem one_add_β₀_sq : (1 + D.β₀) ^ 2 ≤ 2 := by
  have h1 := D.β₀_le
  have h0 := D.β₀_pos
  calc (1 + D.β₀) ^ 2 ≤ Real.sqrt 2 ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h0]) (by linarith only [h1]) 2
    _ = 2 := Real.sq_sqrt (by norm_num)

namespace IsAdmissible

/-- `N₀ ≤ 2 + r log x` and `4^{N₀} ≤ 16x^{r_F}` with `x = log ĝ_{n'}^{-2}`, `n' = n - N₀ + 1`. -/
theorem N₀_le (h : s.IsAdmissible D C) (hL : 4 ≤ C.L) {n N₀ : ℕ} (hn : n ≤ C.k) (hN : C.IsN₀ n N₀)
    (hx : 1 ≤ logInv (s.ĝ (n + 1 - N₀))) :
    (N₀ : ℝ) ≤ 2 + D.r * Real.log (logInv (s.ĝ (n + 1 - N₀))) ∧
      (4 : ℝ) ^ N₀ ≤ 16 * logInv (s.ĝ (n + 1 - N₀)) ^ rF D C.L := by
  obtain ⟨⟨h2, hle, hpow⟩, -⟩ := hN
  set x := logInv (s.ĝ (n + 1 - N₀)) with hxdef
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hL1 : 1 < C.L := by omega
  have hL' : (4 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hR : C.eR (n + 1 - (2 + m)) = m + 1 := by
    have h3 : C.L ^ (2 + m - 1) = C.L ^ C.eR (n + 1 - (2 + m)) := hpow
    have h4 := Nat.pow_right_injective hL1 h3
    omega
  have hlt : (C.L : ℝ) ^ m < x ^ D.r := by
    by_contra hcon
    have := (h.R_least (n + 1 - (2 + m)) (by omega)).2 (not_lt.1 hcon)
    omega
  have hlogL : 1 ≤ Real.log C.L := by
    rw [Real.le_log_iff_exp_le (by linarith only [hL'])]
    linarith only [hL', Real.exp_one_lt_d9]
  have hlog : (m : ℝ) * Real.log C.L ≤ D.r * Real.log x := by
    have h5 := Real.log_le_log (by positivity) hlt.le
    rwa [Real.log_pow, Real.log_rpow hx0] at h5
  constructor
  · have h6 : (m : ℝ) * 1 ≤ m * Real.log C.L := mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg m)
    push_cast
    linarith only [h6, hlog]
  · have h7 : (4 : ℝ) ^ m ≤ x ^ rF D C.L := by
      rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 _), Real.log_pow,
        Real.log_rpow hx0, rF, div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hlogL])]
      have h8 := mul_le_mul_of_nonneg_right hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
      linarith only [h8]
    rw [pow_add]
    linarith only [h7]

/-- `x ≤ 2y_l` for `n - N₀ ≤ l ≤ n`, `x = log ĝ_{n'}^{-2}`, when `2Y ≥ X`. -/
theorem logInv_le_two_mul (h : s.IsAdmissible D C) (hL : 4 ≤ C.L) {K X : ℝ} (hK : D.r ≤ K)
    (hX : 12 ≤ X) (hlog : ∀ z, X ≤ z → 6 + 2 * K * Real.log z ≤ z) (hγ : X ≤ logInv D.γ)
    {n N₀ l : ℕ} (hn : n ≤ C.k) (hN : C.IsN₀ n N₀) (hln : l ≤ n) :
    logInv (s.ĝ (n + 1 - N₀)) ≤ 2 * logInv (s.ĝ l) := by
  have h2 := hN.1.1
  have hle := hN.1.2.1
  have hx := h.logInv_ge (j := n + 1 - N₀) (by omega)
  have hy := h.logInv_ge (hln.trans hn)
  have hb := (h.N₀_le hL hn hN (by linarith only [hx, hγ, hX])).1
  set x := logInv (s.ĝ (n + 1 - N₀)) with hxdef
  have hg := h.ĝ_pos _ (hln.trans hn)
  have hg' := h.ĝ_pos (n + 1 - N₀) (by omega)
  have hN1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast (by omega : 1 ≤ N₀)
  have hβ := D.β₀_pos
  -- `ĝ_l ≤ (1 + β₀)N₀^{1/2}ĝ_{n'}`
  have hgl : s.ĝ l ≤ (1 + D.β₀) * Real.sqrt N₀ * s.ĝ (n + 1 - N₀) := by
    rcases le_or_gt l (n + 1 - N₀) with hc | hc
    · refine (h.ĝ_le_of_le hc (by omega)).trans (le_mul_of_one_le_left hg'.le ?_)
      have h1 : 1 ≤ Real.sqrt N₀ := Real.one_le_sqrt.2 hN1
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 + D.β₀) * Real.sqrt N₀ := by
            exact mul_le_mul (by linarith only [hβ]) h1 zero_le_one (by linarith only [hβ])
    · refine (h.ĝ_growth _ _ hc (hln.trans hn)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (by linarith only [hβ])) hg'.le
      rw [Nat.cast_sub hle]
      have : (l : ℝ) ≤ n := by exact_mod_cast hln
      push_cast
      linarith only [this]
  have hsq : s.ĝ l ^ 2 ≤ 2 * N₀ * s.ĝ (n + 1 - N₀) ^ 2 := by
    calc s.ĝ l ^ 2 ≤ ((1 + D.β₀) * Real.sqrt N₀ * s.ĝ (n + 1 - N₀)) ^ 2 :=
          pow_le_pow_left₀ hg.le hgl 2
      _ = (1 + D.β₀) ^ 2 * (N₀ * s.ĝ (n + 1 - N₀) ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hN1])]; ring
      _ ≤ 2 * (N₀ * s.ĝ (n + 1 - N₀) ^ 2) :=
          mul_le_mul_of_nonneg_right one_add_β₀_sq (by positivity)
      _ = _ := by ring
  have hlg := Real.log_le_log (by positivity) hsq
  have hN0 : (0 : ℝ) < N₀ := by linarith only [hN1]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hN0.ne',
    Real.log_pow, Real.log_pow] at hlg
  push_cast at hlg
  have hlN : Real.log N₀ ≤ N₀ - 1 := Real.log_le_sub_one_of_pos hN0
  have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  by_contra hcon
  have hcon := not_le.1 hcon
  have hz := hlog x (by linarith only [hcon, hy, hγ, hX])
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx, hγ, hX])
  have hKx : D.r * Real.log x ≤ K * Real.log x := mul_le_mul_of_nonneg_right hK hlx
  have e1 : x = -(2 * Real.log (s.ĝ (n + 1 - N₀))) := by rw [hxdef, logInv_eq]
  have e2 : logInv (s.ĝ l) = -(2 * Real.log (s.ĝ l)) := logInv_eq
  linarith only [hlg, hlN, hl2, hcon, hz, hKx, e1, e2, hb]

/-- The third bound of `eq:cascade-factor-bounds`, squared: `(1 + β₀)²N ≤ (log ĝ_l^{-2})²`. -/
theorem depth_le (h : s.IsAdmissible D C) (hL : 4 ≤ C.L) {X : ℝ}
    (hX : 12 ≤ X) (hlog : ∀ z, X ≤ z → 6 + 2 * (D.r + |D.ν|) * Real.log z ≤ z)
    (hγ : X ≤ logInv D.γ) {n N₀ N l : ℕ} (hn : n ≤ C.k) (hN : s.IsDepth D C n N₀ N) (hln : l ≤ n) :
    (1 + D.β₀) ^ 2 * N ≤ logInv (s.ĝ l) ^ 2 := by
  obtain ⟨hN₀, N', hN', rfl⟩ := hN
  have hν := abs_nonneg D.ν
  have hr := D.two_le_r
  have hx2 := h.logInv_le_two_mul hL (by linarith only [hν]) hX hlog hγ hn hN₀ hln
  have hle := hN₀.1.2.1
  have h2 := hN₀.1.1
  have hx := h.logInv_ge (j := n + 1 - N₀) (by omega)
  have hb := (h.N₀_le hL hn hN₀ (by linarith only [hx, hγ, hX])).1
  have hy := h.logInv_ge (hln.trans hn)
  have hyn := h.logInv_ge hn
  have hyl := h.logInv_le hln hn
  set y := logInv (s.ĝ l) with hydef
  set yn := logInv (s.ĝ n) with hyndef
  have hL' : (4 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hlogL : 1 ≤ Real.log C.L := by
    rw [Real.le_log_iff_exp_le (by linarith only [hL'])]
    linarith only [hL', Real.exp_one_lt_d9]
  have hly : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith only [hy, hγ, hX])
  have hyn0 : 0 < yn := by linarith only [hyn, hγ, hX]
  -- the bound of `N₀ + 1`
  have hA : ((N₀ + 1 : ℕ) : ℝ) ≤ 3 + (D.r + |D.ν|) * Real.log (2 * y) := by
    have h3 := Real.log_le_log (by linarith only [hx, hγ, hX]) hx2
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hr] : (0 : ℝ) ≤ D.r)
    have h5 := mul_nonneg hν hly
    push_cast
    linarith only [hb, h4, h5]
  -- the bound of `N'`
  have hB : (N' : ℝ) ≤ 3 + (D.r + |D.ν|) * Real.log (2 * y) := by
    have h5 := mul_nonneg (by linarith only [hr] : (0 : ℝ) ≤ D.r) hly
    rcases Nat.eq_zero_or_pos N' with h0 | h0
    · have h6 := mul_nonneg hν hly
      rw [h0]; push_cast
      linarith only [h5, h6]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h0
    have hlt : yn ^ (-D.ν) < ((C.L : ℝ) ^ m)⁻¹ := by
      by_contra hcon
      have := hN'.2 (not_lt.1 hcon)
      omega
    have h7 := Real.log_le_log (Real.rpow_pos_of_pos hyn0 _) hlt.le
    rw [Real.log_rpow hyn0, Real.log_inv, Real.log_pow] at h7
    have h8 : (m : ℝ) * 1 ≤ m * Real.log C.L := mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg m)
    have h9 : 0 ≤ Real.log yn := Real.log_nonneg (by linarith only [hyn, hγ, hX])
    have h10 : D.ν * Real.log yn ≤ |D.ν| * Real.log yn :=
      mul_le_mul_of_nonneg_right (le_abs_self _) h9
    have h11 : Real.log yn ≤ Real.log (2 * y) :=
      Real.log_le_log hyn0 (by linarith only [hyl, hyn0])
    have h12 := mul_le_mul_of_nonneg_left h11 hν
    push_cast
    linarith only [h7, h8, h10, h12, h5]
  have hmax : ((max (N₀ + 1) N' : ℕ) : ℝ) ≤ 3 + (D.r + |D.ν|) * Real.log (2 * y) := by
    rw [Nat.cast_max]; exact max_le hA hB
  have hz := hlog (2 * y) (by linarith only [hy, hγ, hX])
  have h13 : (1 + D.β₀) ^ 2 * ((max (N₀ + 1) N' : ℕ) : ℝ) ≤ 2 * ((max (N₀ + 1) N' : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right one_add_β₀_sq (Nat.cast_nonneg _)
  have h14 : 2 * y ≤ y ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hy, hγ, hX])
      (by linarith only [hy, hγ, hX])
  linarith only [h13, hmax, hz, h14]

end IsAdmissible

end StepNumbers

open StepNumbers in
/-- **`lem:cascade-factor`**: there is `γ_Φ > 0`, which depends on `L` and on the exponents only, such
that for `γ ≤ γ_Φ` (i) the families `ε`, `δ̄`, `ε̄` are ordered and each satisfies
`e_i ≤ e_l ≤ (1 + β₀)(l - i)^{1/2}e_i` for `i < l`; (ii) `eq:cascade-factor-bounds`. -/
theorem cascade_factor (L : ℕ) (hL : 4 ≤ L) (r p₀ q₁ : ℝ) (hp₀ : 0 ≤ p₀) :
    ∃ γΦ > 0, ∀ (D : ThresholdData), D.r = r → D.p₀ = p₀ → D.q₁ = q₁ → D.γ ≤ γΦ →
      ∀ (C : CubeSystem), C.L = L → ∀ (s : StepNumbers), s.IsAdmissible D C →
      (∀ l ≤ C.k, s.ε l ≤ s.δbar D L l ∧ s.δbar D L l ≤ s.εbar D L l) ∧
      (∀ e ∈ ({s.ε, s.δbar D L, s.εbar D L} : Set (ℕ → ℝ)), ∀ i l, i < l → l ≤ C.k →
        e i ≤ e l ∧ e l ≤ (1 + D.β₀) * Real.sqrt ((l : ℝ) - i) * e i) ∧
      ∀ n N₀ N, n ≤ C.k → s.IsDepth D C n N₀ N → N + 1 ≤ n → ∀ l, n - N ≤ l → l ≤ n →
        2 * Real.exp s.κs * (L : ℝ) ^ 2 * 4 ^ N₀ * s.ε l ≤ s.δbar D L l ∧
        s.δbar D L n ≤ s.εbar D L l ∧
        (1 + D.β₀) * Real.sqrt N ≤ logInv (s.ĝ l) := by
  obtain ⟨X, hX, hlog⟩ := exists_log_le (|r| + |p₀ + q₁ + 7 * r + 1| + 1) (by positivity)
  set P : ℝ := p₀ + |r| + 1 with hP
  refine ⟨Real.exp (-(X + P)), Real.exp_pos _, ?_⟩
  rintro D rfl rfl rfl hγ C rfl s h
  have hr := D.two_le_r
  have hr0 : (0 : ℝ) ≤ D.r := by linarith only [hr]
  rw [abs_of_nonneg hr0] at hP
  have hF0 : 0 ≤ rF D C.L := rF_nonneg hL
  have hF1 : rF D C.L ≤ D.r := rF_le hL
  have hγ1 : D.γ < 1 := hγ.trans_lt (by
    rw [Real.exp_lt_one_iff]; linarith only [hP, hX, hp₀, hr])
  have hγX : X ≤ logInv D.γ := by
    have h1 := Real.log_le_log D.γ_pos hγ
    rw [Real.log_exp] at h1
    rw [logInv_eq]; linarith only [h1, hP, hX, hp₀, hr]
  have hlog' : ∀ z, X ≤ z → 6 + 2 * (D.r + |D.ν|) * Real.log z ≤ z := fun z hz => by
    have h1 := hlog z hz
    have h2 : 0 ≤ Real.log z := Real.log_nonneg (by linarith only [hz, hX])
    rw [abs_of_nonneg hr0] at h1
    simp only [ThresholdData.ν]
    linarith only [h1, h2]
  have hy : ∀ l ≤ C.k, 12 ≤ logInv (s.ĝ l) := fun l hl => by
    linarith only [h.logInv_ge hl, hγX, hX]
  -- the three families have the form `cĝ_l y_l^p`
  set c : ℝ := (2 : ℝ) ^ (7 + D.r) * (C.L : ℝ) ^ 2 with hc
  have hL' : (4 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (by linarith only [hr]))
    (one_le_pow₀ (by linarith only [hL']))
  have hε : ∀ l ≤ C.k, s.ε l = D.A₀ * s.ĝ l * logInv (s.ĝ l) ^ D.p₀ := h.ε_eq
  have hδ : ∀ l ≤ C.k, s.δbar D C.L l =
      c * D.A₀ * s.ĝ l * logInv (s.ĝ l) ^ (D.p₀ + rF D C.L) := fun l hl => by
    rw [δbar, hε l hl, ← hc, Real.rpow_add (by linarith only [hy l hl])]; ring
  have hεb : ∀ l ≤ C.k, s.εbar D C.L l =
      c * D.A₀ * s.ĝ l * logInv (s.ĝ l) ^ (D.p₀ + rF D C.L + 1) := fun l hl => by
    rw [εbar, hδ l hl, Real.rpow_add_one (by linarith only [hy l hl])]; ring
  have hA := D.A₀_pos
  have hε0 : ∀ l ≤ C.k, 0 ≤ s.ε l := fun l hl => by
    rw [hε l hl]
    exact mul_nonneg (mul_nonneg hA.le (h.ĝ_pos l hl).le)
      (Real.rpow_nonneg (by linarith only [hy l hl]) _)
  have hδ0 : ∀ l ≤ C.k, 0 ≤ s.δbar D C.L l := fun l hl =>
    mul_nonneg (mul_nonneg (by linarith only [hc1])
      (Real.rpow_nonneg (by linarith only [hy l hl]) _)) (hε0 l hl)
  have key : ∀ c' q, 0 ≤ c' → 0 ≤ q → q ≤ P → ∀ i l, i < l → l ≤ C.k →
      c' * s.ĝ i * logInv (s.ĝ i) ^ q ≤ c' * s.ĝ l * logInv (s.ĝ l) ^ q ∧
      c' * s.ĝ l * logInv (s.ĝ l) ^ q ≤
        (1 + D.β₀) * Real.sqrt ((l : ℝ) - i) * (c' * s.ĝ i * logInv (s.ĝ i) ^ q) :=
    fun c' q hc' hq hqP i l hil hl =>
      ⟨h.radius_mono hγ1 hc' hq (hγ.trans (Real.exp_le_exp.2 (by linarith only [hqP, hX]))) hil.le hl,
        h.radius_le hγ1 hc' hq hil hl⟩
  have hfam : ∀ i l, i < l → l ≤ C.k → s.δbar D C.L l ≤
      (1 + D.β₀) * Real.sqrt ((l : ℝ) - i) * s.δbar D C.L i := fun i l hil hl => by
    rw [hδ l hl, hδ i (by omega)]
    exact (key (c * D.A₀) _ (by positivity) (by positivity)
      (by linarith only [hF1, hP]) i l hil hl).2
  refine ⟨fun l hl => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_mul_of_one_le_left (hε0 l hl) (one_le_mul_of_one_le_of_one_le hc1 ?_)
    exact Real.one_le_rpow (by linarith only [hy l hl]) hF0
  · exact le_mul_of_one_le_left (hδ0 l hl) (by linarith only [hy l hl])
  · intro e he i l hil hl
    have hi : i ≤ C.k := by omega
    rcases he with rfl | rfl | rfl
    · rw [hε l hl, hε i hi]
      exact key _ _ hA.le hp₀ (by linarith only [hP, hr]) i l hil hl
    · rw [hδ l hl, hδ i hi]
      exact key _ _ (by positivity) (by positivity) (by linarith only [hF1, hP]) i l hil hl
    · rw [hεb l hl, hεb i hi]
      exact key _ _ (by positivity) (by positivity) (by linarith only [hF1, hP]) i l hil hl
  · intro n N₀ N hn hN hNn l hl hln
    have hlk := hln.trans hn
    have hyl := hy l hlk
    have hle := hN.1.1.2.1
    have hx := hy (n + 1 - N₀) (by have := hN.1.1.1; omega)
    have hN₀ := (h.N₀_le hL hn hN.1 (by linarith only [hx])).2
    have hx2 := h.logInv_le_two_mul hL (by linarith only [abs_nonneg D.ν]) hX hlog' hγX hn hN.1 hln
    have h3 : (1 + D.β₀) * Real.sqrt N ≤ logInv (s.ĝ l) := by
      have h4 := h.depth_le hL hX hlog' hγX hn hN hln
      refine le_of_sq_le_sq ?_ (by linarith only [hyl])
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine ⟨?_, ?_, h3⟩
    · refine mul_le_mul_of_nonneg_right ?_ (hε0 l hlk)
      have h5 : logInv (s.ĝ (n + 1 - N₀)) ^ rF D C.L ≤ 2 ^ D.r * logInv (s.ĝ l) ^ rF D C.L := by
        calc _ ≤ (2 * logInv (s.ĝ l)) ^ rF D C.L :=
              Real.rpow_le_rpow (by linarith only [hx]) hx2 hF0
          _ = 2 ^ rF D C.L * logInv (s.ĝ l) ^ rF D C.L :=
              Real.mul_rpow (by norm_num) (by linarith only [hyl])
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hF1)
              (Real.rpow_nonneg (by linarith only [hyl]) _)
      have h6 : Real.exp s.κs ≤ 4 :=
        (Real.exp_le_exp.2 h.κs_le).trans (by linarith only [Real.exp_one_lt_d9])
      have h7 : (2 : ℝ) ^ (7 + D.r) = 128 * 2 ^ D.r := by
        rw [Real.rpow_add (by norm_num)]; norm_num
      have hy0 : 0 ≤ logInv (s.ĝ l) ^ rF D C.L := Real.rpow_nonneg (by linarith only [hyl]) _
      calc 2 * Real.exp s.κs * (C.L : ℝ) ^ 2 * 4 ^ N₀
          ≤ 2 * 4 * (C.L : ℝ) ^ 2 * (16 * (2 ^ D.r * logInv (s.ĝ l) ^ rF D C.L)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h6 (by norm_num)) (by positivity)) ?_
              (by positivity) (by positivity)
            exact hN₀.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
        _ = 2 ^ (7 + D.r) * (C.L : ℝ) ^ 2 * logInv (s.ĝ l) ^ rF D C.L := by rw [h7]; ring
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (hδ0 l hlk))
      have hβ := D.β₀_pos
      have hN1 : (1 : ℝ) ≤ N := by
        obtain ⟨_, _, _, rfl⟩ := hN
        exact_mod_cast (le_max_left _ _).trans' (by omega)
      rcases hln.eq_or_lt with rfl | hlt
      · refine le_mul_of_one_le_left (hδ0 l hn) ?_
        exact one_le_mul_of_one_le_of_one_le (by linarith only [hβ]) (Real.one_le_sqrt.2 hN1)
      · refine (hfam l n hlt hn).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ?_) (by linarith only [hβ])) (hδ0 l hlk))
        have h8 : (n : ℝ) ≤ l + N := by exact_mod_cast (by omega : n ≤ l + N)
        linarith only [h8]

end CoreLean.WilsonLoop

end
