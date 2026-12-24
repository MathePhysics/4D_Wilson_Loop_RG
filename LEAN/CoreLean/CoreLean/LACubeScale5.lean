module

public import CoreLean.LACubeScale4

@[expose] public section

/-! # A cube constituent at one scale: the bound in the form of the core

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "*Second*, […] the sum is at
most `CK₀²M^{21}E₀η_□h_j^{−4}e^{−δ₆M/(4Lh_j)} ≤ C'K₀²M^{21}E₀η_□h_j`, because `δ₆M ≥ 16 log L` […] and `x⁵e^{−cx}` is
bounded for `x = 1/h_j`. *Third*, […] With `eq:domain-sum-tail` the sum `⁽²⁾` is therefore at most
`CK₀M^{21}L^{4N_t}E₀η_□` for `j = l − 1 − N_t`, where `h_j = L^{−N_t}`, and at most
`CK₀M^{21}E₀η_□h_j^{−4}(e^{−δ₆(M/(Lh_j) − 3)} + e^{2κ}e^{−(κ−κ_c)/(2Lh_j)}) ≤ C(κ)K₀M^{21}E₀η_□h_j` otherwise. *Fourth*,
[…] the sum over these terms at scale `j` at most `CK₀M^{21}E₀η_□h_j`."

`parts_simplify` reads the bound `partsRHS` of `KCube_scale_bound` with `x = 1/h_j = L^{m−j} ≥ 1`, `Ma_{m−1} = Mxa_j/L`,
`Ma_m = Mxa_j`, `#Zs ≤ #Z ≤ 10⁴M⁴x⁴`: every exponential of the parts `⁽¹⁾`, `⁽²⁾` (treated by the box) and `⁽³⁾` is at most
`e^{9δ/4}e^{−(δM/(16L))x}`, and `x⁴e^{−cx} ≤ (5/c)⁵/x` (`pow4_exp_le`); the terms treated directly give
`e^{2(κ−κ_c)}e^{−((κ−κ_c)/(2L))x}` unless `m ≤ j + N_t`, when `x ≤ L^{N_t}`. With `𝗄 = 1 + C₂₀/𝗆` and
`P = 1600(c₁₅𝗆)²` the result is `N + W(E₀ + |β_j|P)η/x + [m ≤ j + N_t](C/𝗆)(E₀ + |β_j|P)η·c_T·10⁴M⁴L^{4N_t}`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

/-- `x⁵e^{−cx} ≤ (5/c)⁵`. -/
theorem pow5_exp_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : x ^ 5 * Real.exp (-c * x) ≤ (5 / c) ^ 5 := by
  have hy : 0 ≤ c * x / 5 := by positivity
  have h1 : c * x / 5 ≤ Real.exp (c * x / 5) := by linarith [Real.add_one_le_exp (c * x / 5)]
  have h2 : (c * x / 5) ^ 5 ≤ Real.exp (c * x / 5) ^ 5 := pow_le_pow_left₀ hy h1 5
  have h3 : Real.exp (c * x / 5) ^ 5 = Real.exp (c * x) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : x ^ 5 = (5 / c) ^ 5 * (c * x / 5) ^ 5 := by field_simp
  have h5 : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
    rw [← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]
  have hc5 : 0 ≤ (5 / c) ^ 5 := by positivity
  calc x ^ 5 * Real.exp (-c * x) = (5 / c) ^ 5 * (c * x / 5) ^ 5 * Real.exp (-c * x) := by rw [h4]
    _ ≤ (5 / c) ^ 5 * Real.exp (c * x) * Real.exp (-c * x) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc5) (Real.exp_pos _).le
      rw [← h3]; exact h2
    _ = (5 / c) ^ 5 := by rw [mul_assoc, h5, mul_one]

/-- `x⁴e^{−cx} ≤ (5/c)⁵/x` for `x > 0`. -/
theorem pow4_exp_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : x ^ 4 * Real.exp (-c * x) ≤ (5 / c) ^ 5 / x := by
  rw [le_div_iff₀ hx]
  calc x ^ 4 * Real.exp (-c * x) * x = x ^ 5 * Real.exp (-c * x) := by ring
    _ ≤ (5 / c) ^ 5 := pow5_exp_le hc hx.le

/-- `e^{−(δ/2)max{0, y}} ≤ e^{9δ/4}e^{−(δM/(16L))x}` once `y ≥ Mx/(8L) − 9/2`. -/
theorem exp_rate_le {δ y M x Lr : ℝ} (hδ : 0 ≤ δ) (hy : M * x / (8 * Lr) - 9 / 2 ≤ y) :
    Real.exp (-(δ / 2) * max 0 y) ≤ Real.exp (9 * δ / 4) * Real.exp (-(δ * M / (16 * Lr)) * x) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  calc -(δ / 2) * max 0 y ≤ -(δ / 2) * y := mul_le_mul_of_nonpos_left (le_max_right 0 y) (by linarith)
    _ ≤ -(δ / 2) * (M * x / (8 * Lr) - 9 / 2) := mul_le_mul_of_nonpos_left hy (by linarith)
    _ = 9 * δ / 4 + -(δ * M / (16 * Lr)) * x := by ring

/-- The number `c_T = 2⁸(2^{6·2^{10}} + 1)` of `eq:domain-sum-tail`. -/
def tailC : ℝ := 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)

theorem one_le_tailC : 1 ≤ tailC := by
  unfold tailC
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_left (by positivity))

/-- The coefficient `W` of `h_j` in the bound of one scale. -/
def scaleW (κ C C₂₀ mm δ Lr M : ℝ) : ℝ :=
  tailC * (10 ^ 4 * M ^ 4) * ((C * (1 + C₂₀ / mm) ^ 2 + 2 * (C / mm)) * Real.exp (9 * δ / 4) *
    (80 * Lr / (δ * M)) ^ 5 +
    C / mm * Real.exp (2 * (κ - 2 ^ 9 * (6 * Real.log 2 + 1))) * (10 * Lr / (κ - 2 ^ 9 * (6 * Real.log 2 + 1))) ^ 5)

/-- **The bound of one scale in the form of the core** (see the module documentation). -/
theorem parts_simplify {S : SeqDom} (Z : Finset (Tor (ellT S.L S.mT))) (Zs : Finset (Site (SequenceAverages.N0 S)))
    {κ C C₂₀ c₁₅ mm E₀ η B δ Lr M x a s₁ s₀ hq aN Lt : ℝ} {q : ℕ} (cond : Prop) [Decidable cond]
    (hC : 0 ≤ C) (hC₂₀ : 0 ≤ C₂₀) (hc₁₅ : 0 ≤ c₁₅) (hmm : 0 < mm) (hE₀ : 0 ≤ E₀) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hLr : 1 ≤ Lr) (hM : 1 ≤ M) (hx : 1 ≤ x) (ha : 0 < a)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ)
    (hs₁ : s₁ = M * x * a / Lr) (hs₀ : s₀ = M * x * a) (hhq : hq = 1 / x)
    (hZ : (Z.card : ℝ) ≤ 10 ^ 4 * M ^ 4 * x ^ 4) (hZs : Zs.card ≤ Z.card)
    (hcond : cond → x ≤ Lt) (hq' : ¬ cond → Lr ^ q = x / Lr) :
    partsRHS Z Zs κ aN
      (C * (1 + C₂₀ / mm) ^ 2 * E₀ * Real.exp (-(δ / 2) * (s₁ / (8 * a))) * η)
      (B * (C * (1 + C₂₀ / mm) ^ 2 * (1600 * (c₁₅ * mm) ^ 2) * Real.exp (-(δ / 2) * (s₁ / (8 * a))) * η))
      (C / mm * E₀ * η * Real.exp (-(δ / 2) * max 0 (s₁ / 2 / a - 3 / 2)))
      (B * (C / mm * (1600 * (c₁₅ * mm) ^ 2) * η * Real.exp (-(δ / 2) * max 0 ((s₁ / 2 - 3 * a) / a - 3 / 2))))
      (C / mm * E₀ * η)
      (if cond then B * (C / mm * (1600 * (c₁₅ * mm) ^ 2) * η) else 0)
      (if cond then 0 else 1 / 2 * Lr ^ q - 2)
      (C / mm * E₀ * hq * η * Real.exp (-(δ / 2) * max 0 (s₀ / a - 3 / 2)))
      (B * (C / mm * (1600 * (c₁₅ * mm) ^ 2) * hq * η * Real.exp (-(δ / 2) * max 0 ((s₀ - 3 * a) / a - 3 / 2)))) ≤
    aN + scaleW κ C C₂₀ mm δ Lr M * (E₀ + B * (1600 * (c₁₅ * mm) ^ 2)) * η / x +
      (if cond then C / mm * (E₀ + B * (1600 * (c₁₅ * mm) ^ 2)) * η * (tailC * (10 ^ 4 * M ^ 4 * Lt ^ 4)) else 0) := by
  have hcT := one_le_tailC
  unfold partsRHS tailCount scaleW
  unfold tailC at hcT ⊢
  generalize (2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) = cT at hcT ⊢
  generalize (2 : ℝ) ^ 9 * (6 * Real.log 2 + 1) = κc at hκ ⊢
  have e0 : Real.exp (-(κ - κc) * 0) = 1 := by rw [mul_zero, Real.exp_zero]
  rw [e0, mul_one]
  have hx0 : 0 < x := by linarith
  have hLr0 : 0 < Lr := by linarith
  have hM0 : 0 < M := by linarith
  have hz : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
  have hzs : (Zs.card : ℝ) ≤ Z.card := by exact_mod_cast hZs
  have hzs0 : (0 : ℝ) ≤ Zs.card := Nat.cast_nonneg _
  have hcT0 : 0 ≤ cT := by linarith
  set z : ℝ := (Z.card : ℝ) with hzd
  set zs : ℝ := (Zs.card : ℝ) with hzsd
  set K : ℝ := 1 + C₂₀ / mm with hKd
  set P : ℝ := 1600 * (c₁₅ * mm) ^ 2 with hPd
  have hK : 0 ≤ K := by positivity
  have hP : 0 ≤ P := by positivity
  have hq0 : 0 ≤ hq := by rw [hhq]; positivity
  have hq1 : hq ≤ 1 := by rw [hhq, div_le_one hx0]; exact hx
  set ex : ℝ := Real.exp (-(δ * M / (16 * Lr)) * x) with hexd
  set E9 : ℝ := Real.exp (9 * δ / 4) with hE9d
  have hex : 0 ≤ ex := (Real.exp_pos _).le
  have hE9 : 1 ≤ E9 := Real.one_le_exp (by positivity)
  -- the exponentials
  set e1 := Real.exp (-(δ / 2) * (s₁ / (8 * a))) with he1d
  set e2 := Real.exp (-(δ / 2) * max 0 (s₁ / 2 / a - 3 / 2)) with he2d
  set e3 := Real.exp (-(δ / 2) * max 0 ((s₁ / 2 - 3 * a) / a - 3 / 2)) with he3d
  set e4 := Real.exp (-(δ / 2) * max 0 (s₀ / a - 3 / 2)) with he4d
  set e5 := Real.exp (-(δ / 2) * max 0 ((s₀ - 3 * a) / a - 3 / 2)) with he5d
  have hMx : M * x / (8 * Lr) ≤ M * x := div_le_self (by positivity) (by linarith)
  have hMx2 : M * x / (8 * Lr) ≤ M * x / (2 * Lr) := div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith)
  have he1 : e1 ≤ E9 * ex := by
    have : e1 = ex := by rw [he1d, hexd, hs₁]; congr 1; field_simp; ring
    rw [this]; exact le_mul_of_one_le_left hex hE9
  have he2 : e2 ≤ E9 * ex := exp_rate_le hδ.le (by
    have : s₁ / 2 / a = M * x / (2 * Lr) := by rw [hs₁]; field_simp
    rw [this]; linarith)
  have he3 : e3 ≤ E9 * ex := exp_rate_le hδ.le (by
    have : (s₁ / 2 - 3 * a) / a = M * x / (2 * Lr) - 3 := by rw [hs₁]; field_simp
    rw [this]; linarith)
  have he4 : e4 ≤ E9 * ex := exp_rate_le hδ.le (by
    have : s₀ / a = M * x := by rw [hs₀]; field_simp
    rw [this]; linarith)
  have he5 : e5 ≤ E9 * ex := exp_rate_le hδ.le (by
    have : (s₀ - 3 * a) / a = M * x - 3 := by rw [hs₀]; field_simp
    rw [this]; linarith)
  have he1' : 0 ≤ e1 := (Real.exp_pos _).le
  have he2' : 0 ≤ e2 := (Real.exp_pos _).le
  have he3' : 0 ≤ e3 := (Real.exp_pos _).le
  have he4' : 0 ≤ e4 := (Real.exp_pos _).le
  have he5' : 0 ≤ e5 := (Real.exp_pos _).le
  have hzc : zs ≤ z * cT := hzs.trans (le_mul_of_one_le_right hz hcT)
  -- the parts `⁽¹⁾`, `⁽²⁾` (treated by the box), `⁽³⁾`
  have t1 : e1 * (C * K ^ 2 * E₀ * η * (z * cT)) ≤ (E9 * ex) * (C * K ^ 2 * E₀ * η * (z * cT)) :=
    mul_le_mul_of_nonneg_right he1 (by positivity)
  have t2 : (e1 * zs) * (B * C * K ^ 2 * P * η) ≤ (E9 * ex * (z * cT)) * (B * C * K ^ 2 * P * η) :=
    mul_le_mul_of_nonneg_right (mul_le_mul he1 hzc hzs0 (by positivity)) (by positivity)
  have t3 : e2 * (C / mm * E₀ * η * (z * cT)) ≤ (E9 * ex) * (C / mm * E₀ * η * (z * cT)) :=
    mul_le_mul_of_nonneg_right he2 (by positivity)
  have t4 : (e3 * zs) * (B * (C / mm) * P * η) ≤ (E9 * ex * (z * cT)) * (B * (C / mm) * P * η) :=
    mul_le_mul_of_nonneg_right (mul_le_mul he3 hzc hzs0 (by positivity)) (by positivity)
  have t5 : (e4 * hq) * (C / mm * E₀ * η * (z * cT)) ≤ (E9 * ex) * (C / mm * E₀ * η * (z * cT)) :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right he4' hq1).trans he4) (by positivity)
  have t6 : (e5 * hq * zs) * (B * (C / mm) * P * η) ≤ (E9 * ex * (z * cT)) * (B * (C / mm) * P * η) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : e5 * hq ≤ E9 * ex := (mul_le_of_le_one_right he5' hq1).trans he5
    exact mul_le_mul this hzc hzs0 (by positivity)
  -- `x⁴e^{−cx} ≤ (5/c)⁵/x`
  have hc1 : 0 < δ * M / (16 * Lr) := by positivity
  have tex : ex * z ≤ 10 ^ 4 * M ^ 4 * ((5 / (δ * M / (16 * Lr))) ^ 5 / x) := by
    calc ex * z ≤ ex * (10 ^ 4 * M ^ 4 * x ^ 4) := mul_le_mul_of_nonneg_left hZ hex
      _ = 10 ^ 4 * M ^ 4 * (x ^ 4 * ex) := by ring
      _ ≤ 10 ^ 4 * M ^ 4 * ((5 / (δ * M / (16 * Lr))) ^ 5 / x) :=
        mul_le_mul_of_nonneg_left (pow4_exp_le hc1 hx0) (by positivity)
  have h80 : 5 / (δ * M / (16 * Lr)) = 80 * Lr / (δ * M) := by field_simp; ring
  rw [h80] at tex
  have hQ : 0 ≤ (C * K ^ 2 + 2 * (C / mm)) * (E₀ + B * P) * η * E9 * cT := by positivity
  have tQ := mul_le_mul_of_nonneg_left tex hQ
  -- the terms treated directly
  have hκ0 : 0 < κ - κc := by linarith
  have tD : C / mm * E₀ * η * (z * (cT * Real.exp (-(κ - κc) * (if cond then 0 else 1 / 2 * Lr ^ q - 2)))) +
      (if cond then B * (C / mm * P * η) else 0) * zs ≤
      C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) * (E₀ + B * P) * η / x +
      (if cond then C / mm * (E₀ + B * P) * η * (cT * (10 ^ 4 * M ^ 4 * Lt ^ 4)) else 0) := by
    by_cases hc : cond
    · simp only [if_pos hc, mul_zero, Real.exp_zero, mul_one]
      have hx4 : x ^ 4 ≤ Lt ^ 4 := pow_le_pow_left₀ hx0.le (hcond hc) 4
      have hz4 : z ≤ 10 ^ 4 * M ^ 4 * Lt ^ 4 := hZ.trans (mul_le_mul_of_nonneg_left hx4 (by positivity))
      have h1 : C / mm * E₀ * η * (z * cT) ≤ C / mm * E₀ * η * (cT * (10 ^ 4 * M ^ 4 * Lt ^ 4)) := by
        have : z * cT ≤ cT * (10 ^ 4 * M ^ 4 * Lt ^ 4) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hz4 hcT0
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : B * (C / mm * P * η) * zs ≤ B * (C / mm * P * η) * (cT * (10 ^ 4 * M ^ 4 * Lt ^ 4)) := by
        have : zs ≤ cT * (10 ^ 4 * M ^ 4 * Lt ^ 4) :=
          hzs.trans (hz4.trans (le_mul_of_one_le_left (by positivity) hcT))
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h3 : 0 ≤ C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) *
          (E₀ + B * P) * η / x := by positivity
      linarith
    · simp only [if_neg hc, zero_mul, add_zero]
      have hq'' := hq' hc
      rw [hq'']
      have hc2 : 0 < (κ - κc) / (2 * Lr) := by positivity
      have hexp : Real.exp (-(κ - κc) * (1 / 2 * (x / Lr) - 2)) =
          Real.exp (2 * (κ - κc)) * Real.exp (-((κ - κc) / (2 * Lr)) * x) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      rw [hexp]
      have h4 := pow4_exp_le hc2 hx0
      have h10 : 5 / ((κ - κc) / (2 * Lr)) = 10 * Lr / (κ - κc) := by field_simp; ring
      rw [h10] at h4
      have hzx : z * Real.exp (-((κ - κc) / (2 * Lr)) * x) ≤ 10 ^ 4 * M ^ 4 * ((10 * Lr / (κ - κc)) ^ 5 / x) := by
        calc z * Real.exp (-((κ - κc) / (2 * Lr)) * x) ≤
            (10 ^ 4 * M ^ 4 * x ^ 4) * Real.exp (-((κ - κc) / (2 * Lr)) * x) :=
              mul_le_mul_of_nonneg_right hZ (Real.exp_pos _).le
          _ = 10 ^ 4 * M ^ 4 * (x ^ 4 * Real.exp (-((κ - κc) / (2 * Lr)) * x)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      have hR : 0 ≤ C / mm * E₀ * η * cT * Real.exp (2 * (κ - κc)) := by positivity
      have := mul_le_mul_of_nonneg_left hzx hR
      have hBP : C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) * E₀ * η / x ≤
          C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) * (E₀ + B * P) * η / x := by
        have h0 : 0 ≤ C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) := by positivity
        have : E₀ * η / x ≤ (E₀ + B * P) * η / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hη) hx0.le
        calc _ = C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) * (E₀ * η / x) := by
              ring
          _ ≤ C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) *
              ((E₀ + B * P) * η / x) := mul_le_mul_of_nonneg_left this h0
          _ = _ := by ring
      have e : C / mm * E₀ * η * (z * (cT * (Real.exp (2 * (κ - κc)) * Real.exp (-((κ - κc) / (2 * Lr)) * x)))) =
          C / mm * E₀ * η * cT * Real.exp (2 * (κ - κc)) * (z * Real.exp (-((κ - κc) / (2 * Lr)) * x)) := by ring
      rw [e]
      refine this.trans (le_trans (le_of_eq ?_) hBP)
      field_simp
  -- assembly
  have hW : (C * K ^ 2 + 2 * (C / mm)) * Real.exp (9 * δ / 4) * (80 * Lr / (δ * M)) ^ 5 * cT * (10 ^ 4 * M ^ 4) *
      (E₀ + B * P) * η / x = (C * K ^ 2 + 2 * (C / mm)) * (E₀ + B * P) * η * E9 * cT *
        (10 ^ 4 * M ^ 4 * ((80 * Lr / (δ * M)) ^ 5 / x)) := by
    rw [hE9d]; ring
  have hsplit : cT * (10 ^ 4 * M ^ 4) * ((C * K ^ 2 + 2 * (C / mm)) * Real.exp (9 * δ / 4) * (80 * Lr / (δ * M)) ^ 5 +
      C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5) * (E₀ + B * P) * η / x =
      (C * K ^ 2 + 2 * (C / mm)) * Real.exp (9 * δ / 4) * (80 * Lr / (δ * M)) ^ 5 * cT * (10 ^ 4 * M ^ 4) *
        (E₀ + B * P) * η / x +
      C / mm * Real.exp (2 * (κ - κc)) * (10 * Lr / (κ - κc)) ^ 5 * cT * (10 ^ 4 * M ^ 4) * (E₀ + B * P) * η / x := by
    ring
  rw [hsplit, hW]
  linarith [t1, t2, t3, t4, t5, t6, tQ, tD]

end RetainedSmallField
end CoreLean
