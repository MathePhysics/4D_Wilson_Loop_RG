module

public import CoreLean.WilsonLoop.Core.StepBoundaryNums

@[expose] public section

/-!
# The radii of rotation and of the boundary fields

Core, `thm:step-density`: the radii of the families of boundary terms are `θ_{i+1} = c_θg_i/ε_i` and `𝔡_{i+1} = c_hg_i²/ε_i`, the same for the families of all scales. The moves of the
earlier boundary terms in a step from the scale `n` are small against the radii of all the scales `i ≤ n`: they are at most a multiple of `α_{0,n}`, they decrease with the factor
`L^{-(n-i)}`, and those of the boundary fields and at the anchors contain also the decay over the collar. The radii of the lower scales are smaller only by powers of `n - i` and of the
logarithm of the coupling (`eq:boundary-potentials-radius`, `eq:boundary-potentials-transport`).

* `StepNumbers.turnRadius`, `StepNumbers.bdFieldRadius`: the radii.
* `exists_gamma_turn`: they are in `(0, τ]`, and the moves are small against them, for small `γ`.
* `exists_gamma_mean`: the conditions of the inner integral on the outer variable, the boundary field, and the mean.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The radius of rotation `θ_i = c_θg_{i-1}/ε_{i-1}` of the scale `i ≥ 1`, continued by the constant above `k + 1`. -/
def StepNumbers.turnRadius (s : StepNumbers) (k : ℕ) (cθ : ℝ) (i : ℕ) : ℝ := cθ * s.g (min (i - 1) k) / s.ε (min (i - 1) k)

/-- The radius of the boundary field `𝔡_i = c_hg_{i-1}²/ε_{i-1}` of the scale `i ≥ 1`, continued by the constant above `k + 1`. -/
def StepNumbers.bdFieldRadius (s : StepNumbers) (k : ℕ) (ch : ℝ) (i : ℕ) : ℝ := ch * s.g (min (i - 1) k) ^ 2 / s.ε (min (i - 1) k)

/-- Powers are bounded by exponentials. -/
theorem exists_pow_le_two_pow (p : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, (2 * ((m : ℝ) + 1)) ^ p * (m + 1) ≤ K * 2 ^ m := by
  have hb : 0 < Real.log 2 / 2 := by have := Real.log_pos one_lt_two; positivity
  have h1 : Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  obtain ⟨K, hK⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1) _ hb).comp h1).bddAbove_range
  refine ⟨max K 1, le_max_right _ _, fun m => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have h2 : x ^ (p + 1) * Real.exp (-(Real.log 2 / 2) * x) ≤ max K 1 := by
    rw [hx]
    exact (hK (mem_range_self m)).trans (le_max_left _ _)
  have h3 : Real.exp (-(Real.log 2 / 2) * x) * (2 * 2 ^ m) = 1 := by
    have h4 : (2 : ℝ) * 2 ^ m = Real.exp (Real.log 2 / 2 * x) := by
      rw [← pow_succ', hx, show Real.log 2 / 2 * (2 * ((m : ℝ) + 1)) = ((m + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring, Real.exp_nat_mul, Real.exp_log two_pos]
    rw [h4, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have h5 : x ^ (p + 1) ≤ max K 1 * (2 * 2 ^ m) := by
    have h6 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ m)
    rwa [mul_assoc, h3, mul_one] at h6
  rw [Real.rpow_add hx0, Real.rpow_one] at h5
  rw [← hx]
  have h7 : x ^ p * ((m : ℝ) + 1) = x ^ p * x / 2 := by rw [hx]; ring
  rw [h7]
  linarith only [h5]

/-- **The radii of rotation and of the boundary fields for small couplings.** They are positive and at most `τ`; and a move of the size `α_{0,n}` at the scale `n` is small against the
radii of rotation, and with the decay over the collar also against those of the boundary fields and against the radii `α_{0,i}` of the anchors, for all the scales `i ≤ n`. -/
theorem exists_gamma_turn (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) {cθ ch cR C₁ C₂ C₃ τ : ℝ} (hcθ : 0 < cθ) (hch : 0 < ch) (hcR : 0 < cR) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hτ : 0 < τ) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → 4 ≤ C.L →
      (∀ i, 0 < s.turnRadius C.k cθ i ∧ s.turnRadius C.k cθ i ≤ τ ∧ 0 < s.bdFieldRadius C.k ch i ∧ s.bdFieldRadius C.k ch i ≤ τ) ∧
      ∀ {n : ℕ}, n < C.k → ∀ i, 1 ≤ i → i ≤ n →
        C₁ * s.α₀ n / (C.L : ℝ) ^ (n - i) ≤ s.turnRadius C.k cθ i * 2⁻¹ ^ (n - i) ∧
        C₂ * (s.α₀ n * Real.exp (-(cR * C.R (n + 1)))) / (C.L : ℝ) ^ (n - i) ≤ s.bdFieldRadius C.k ch i * 2⁻¹ ^ (n + 1 - i) ∧
        C₃ * (s.α₀ n * Real.exp (-(cR * C.R (n + 1)))) / (C.L : ℝ) ^ (n - i) ≤ s.α₀ i * 2⁻¹ ^ (n + 1 - i) := by
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  obtain ⟨K, hK1, hK⟩ := exists_pow_le_two_pow D.p₀
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = D.q₀ + D.p₀ := ⟨_, rfl⟩
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (max 2 (8 / cR))).and
    (((tendsto_rpow_atTop hp₀).eventually_ge_atTop ((2 * cθ + 4 * ch) / (D.A₀ * τ))).and
      ((eventually_radius_le Q (show 0 < cθ / ((C₁ + 1) * D.Cα₀ * D.A₀ * K) by positivity)).and
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero Q 1 one_pos).eventually_le_const (show 0 < ch / (4 * (C₂ + 1) * D.Cα₀ * D.A₀ * K) by positivity) |>.and
          ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 1 one_pos).eventually_le_const (show 0 < 1 / (4 * (C₃ + 1)) by positivity))))))
  refine ⟨min γ₅ 1, lt_min hγ₅ one_pos, (min_le_left _ _).trans_lt hγ1, fun γ hγ hγ5 {s C} hs hL => ?_⟩
  have hγ5' := hγ5.trans (min_le_left _ _)
  have hγl : γ < 1 := hγ5'.trans_lt hγ1
  have hLR : (4 : ℝ) ≤ C.L := by exact_mod_cast hL
  -- the bounds at a scale `l ≤ k`
  have hl : ∀ l ≤ C.k, 0 < s.ĝ l ∧ s.ĝ l ≤ s.g l ∧ s.g l ≤ 2 * s.ĝ l ∧ s.g l ≤ 2 ∧ 2 ≤ logInv (s.ĝ l) ∧ (2 * cθ + 4 * ch) / (D.A₀ * τ) ≤ logInv (s.ĝ l) ^ D.p₀ ∧
      s.ε l = D.A₀ * s.ĝ l * logInv (s.ĝ l) ^ D.p₀ := fun l hl => by
    have hx := hs.ĝ_pos l hl
    have hxγ := hs.ĝ_le l hl
    obtain ⟨h1, h2, -⟩ := H _ hx (hxγ.trans hγ5')
    have h5 : Real.sqrt (3 / 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h6 : s.g l ≤ 2 * s.ĝ l := (hs.g_le_ĝ l hl).trans (mul_le_mul_of_nonneg_right h5 hx.le)
    exact ⟨hx, hs.ĝ_le_g l hl, h6, by linarith only [h6, hxγ.trans hγl.le], (le_max_left _ _).trans h1, h2, hs.ε_eq l hl⟩
  refine ⟨fun i => ?_, fun {n} hn i hi hin => ?_⟩
  · -- the size of the radii
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hl _ (min_le_right (i - 1) C.k)
    unfold StepNumbers.turnRadius StepNumbers.bdFieldRadius
    rw [h7]
    obtain ⟨g, hg⟩ : ∃ g, g = s.g (min (i - 1) C.k) := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = s.ĝ (min (i - 1) C.k) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = logInv (s.ĝ (min (i - 1) C.k)) ^ D.p₀ := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos (by linarith only [h5]) _
    rw [← hy] at h6 ⊢
    rw [← hg] at h2 h3 h4 ⊢
    rw [← hx] at h1 h2 h3 ⊢
    have hg0 : 0 < g := h1.trans_le h2
    have h8 : 2 * cθ + 4 * ch ≤ D.A₀ * τ * y := (div_le_iff₀' (by positivity)).1 h6
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have k1 := mul_le_mul_of_nonneg_left h3 hcθ.le
      have k2 := mul_le_mul_of_nonneg_left h8 h1.le
      have k3 := mul_pos hch h1
      linarith only [k1, k2, k3]
    · rw [div_le_iff₀ (by positivity)]
      have k1 : g ^ 2 ≤ 2 * (2 * x) := by rw [sq]; exact mul_le_mul h4 h3 hg0.le two_pos.le
      have k2 := mul_le_mul_of_nonneg_left k1 hch.le
      have k3 := mul_le_mul_of_nonneg_left h8 h1.le
      have k4 := mul_pos hcθ h1
      linarith only [k2, k3, k4]
  · -- the scale `n` of the step
    have hx := hs.ĝ_pos n hn.le
    have hx' := hs.ĝ_pos (n + 1) hn
    obtain ⟨h1, -, h3, h4, h5⟩ := H _ hx ((hs.ĝ_le n hn.le).trans hγ5')
    obtain ⟨h1', -⟩ := H _ hx' ((hs.ĝ_le (n + 1) hn).trans hγ5')
    have hX := (hs.exp_collar_le hcR hn ((le_max_left _ _).trans h1') ((le_max_right _ _).trans h1')).2
    rw [← eq_exp_logInv hx] at h3
    have hα : s.α₀ n = D.Cα₀ * s.ĝ n * logInv (s.ĝ n) ^ D.q₀ := hs.α₀_eq n hn.le
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = logInv (s.ĝ n) := ⟨_, rfl⟩
    rw [← hℓ] at h1 h3 h4 h5 hX hα
    have hℓ2 : 2 ≤ ℓ := (le_max_left _ _).trans h1
    have hℓ0 : 0 < ℓ := by linarith only [hℓ2]
    -- the scale `l = i - 1` of the radii
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, m = n - (l + 1) := ⟨_, rfl⟩
    have hlk : min (l + 1 - 1) C.k = l := by rw [Nat.add_sub_cancel]; exact min_eq_left (by omega)
    obtain ⟨l1, l2, -, -, l5, -, l7⟩ := hl l (by omega)
    have hnl : (n : ℝ) - l = m + 1 := by
      have e : n = l + (m + 1) := by omega
      rw [e]; push_cast; ring
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hβ : 1 + D.β₀ ≤ 2 := by
      have := D.β₀_le
      have h : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith only [this, h]
    have hβ0 : 0 ≤ 1 + D.β₀ := by linarith only [D.β₀_pos]
    have hsq : ∀ z : ℝ, 0 ≤ z → z ≤ m + 1 → Real.sqrt z ≤ m + 1 := fun z _ h => Real.sqrt_le_iff.2 ⟨by linarith only [hm0], by
      have h8 : (0 : ℝ) ≤ m * (m + 1) := by positivity
      linarith only [h, h8]⟩
    -- the couplings and the logarithms of the two scales
    have hgrow : s.ĝ n ≤ 2 * (m + 1) * s.ĝ l := by
      refine (hs.ĝ_growth l n (by omega) hn.le).trans (mul_le_mul_of_nonneg_right ?_ l1.le)
      exact mul_le_mul hβ (hsq _ (by rw [hnl]; positivity) hnl.le) (Real.sqrt_nonneg _) two_pos.le
    have hlog : logInv (s.ĝ l) ≤ 2 * (m + 1) * ℓ := by
      have h8 := hs.logInv_le_add_log (show l < n by omega) hn.le
      rw [hnl, ← hℓ] at h8
      have h9 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (m + 1) by positivity)
      have h10 := mul_le_mul_of_nonneg_left hℓ2 (show (0 : ℝ) ≤ m by positivity)
      linarith only [h8, h9, h10, hℓ2]
    obtain ⟨y, hy⟩ : ∃ y, y = ℓ ^ D.p₀ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = logInv (s.ĝ l) ^ D.p₀ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = ℓ ^ D.q₀ := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ m := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos hℓ0 _
    have hv0 : 0 < v := by rw [hv]; exact Real.rpow_pos_of_pos (by linarith only [l5]) _
    have hw0 : 0 < w := by rw [hw]; exact Real.rpow_pos_of_pos hℓ0 _
    have hT0 : 0 < T := by rw [hT]; positivity
    have hTm : (m : ℝ) + 1 ≤ T := by rw [hT]; exact_mod_cast Nat.lt_two_pow_self
    have hvm : v * (m + 1) ≤ K * T * y := by
      have h8 : v ≤ (2 * ((m : ℝ) + 1)) ^ D.p₀ * y := by
        rw [hv, hy, ← Real.mul_rpow (by positivity) hℓ0.le]
        exact Real.rpow_le_rpow (by linarith only [l5]) hlog hp₀.le
      have h9 := mul_le_mul_of_nonneg_right h8 (show (0 : ℝ) ≤ m + 1 by positivity)
      have h10 := mul_le_mul_of_nonneg_right (hK m) hy0.le
      rw [← hT] at h10
      linarith only [h9, h10]
    have hwy : ℓ ^ Q = w * y := by rw [hQ, Real.rpow_add hℓ0, hw, hy]
    rw [hwy] at h3 h4
    rw [Real.rpow_zero, one_mul] at h5
    rw [← hw] at hα
    -- the two radii
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = s.turnRadius C.k cθ (l + 1) := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = s.bdFieldRadius C.k ch (l + 1) := ⟨_, rfl⟩
    have hεl : 0 < s.ε l := by rw [l7, ← hv]; positivity
    have hgl : 0 < s.g l := l1.trans_le l2
    have hθ0 : 0 < θ := by rw [hθ, StepNumbers.turnRadius, hlk]; positivity
    have hd0 : 0 < d := by rw [hd, StepNumbers.bdFieldRadius, hlk]; positivity
    have hθv : cθ ≤ θ * (D.A₀ * v) := by
      have h8 : θ * (D.A₀ * s.ĝ l * v) = cθ * s.g l := by
        rw [hv, ← l7, hθ, StepNumbers.turnRadius, hlk]; exact div_mul_cancel₀ _ hεl.ne'
      have h9 := mul_le_mul_of_nonneg_left l2 hcθ.le
      refine le_of_mul_le_mul_right ?_ l1
      linarith only [h8, h9]
    have hdv : ch * s.ĝ l ≤ d * (D.A₀ * v) := by
      have h8 : d * (D.A₀ * s.ĝ l * v) = ch * s.g l ^ 2 := by
        rw [hv, ← l7, hd, StepNumbers.bdFieldRadius, hlk]; exact div_mul_cancel₀ _ hεl.ne'
      have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l1.le l2 2) hch.le
      refine le_of_mul_le_mul_right ?_ l1
      linarith only [h8, h9]
    have hθT : cθ ≤ θ * T * (D.A₀ * K * y) := by
      have h8 : v ≤ K * T * y := (le_mul_of_one_le_right hv0.le (by linarith only [hm0])).trans hvm
      have h9 := mul_le_mul_of_nonneg_left h8 (mul_pos hθ0 hA₀).le
      linarith only [hθv, h9]
    have hdT : ch * s.ĝ n ≤ d * T * (2 * D.A₀ * K * y) := by
      have h8 := mul_le_mul_of_nonneg_left hgrow hch.le
      have h9 := mul_le_mul_of_nonneg_left hdv (show (0 : ℝ) ≤ 2 * (m + 1) by positivity)
      have h10 := mul_le_mul_of_nonneg_left hvm (show 0 ≤ 2 * (d * D.A₀) by positivity)
      linarith only [h8, h9, h10]
    -- the powers of `L`
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C.L : ℝ) ^ m := ⟨_, rfl⟩
    have hqT : T * T ≤ q := by
      rw [hT, hq, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [hLR]) m
    have hq0 : 0 < q := (mul_pos hT0 hT0).trans_le hqT
    obtain ⟨X, hXe⟩ : ∃ X, X = Real.exp (-(cR * C.R (n + 1))) := ⟨_, rfl⟩
    have hX0 : 0 < X := by rw [hXe]; exact Real.exp_pos _
    obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-1 * ℓ) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
    have he1 : e ≤ 1 := by rw [he]; exact Real.exp_le_one_iff.2 (by linarith only [hℓ0])
    rw [← he] at h4 h5 hX
    rw [← hXe] at hX ⊢
    have hXe' : X ≤ e := hX.trans (mul_le_of_le_one_left he0.le he1)
    have hα0 : 0 < s.α₀ n := by rw [hα]; positivity
    have e1 : n + 1 - (l + 1) = m + 1 := by omega
    have key : ∀ {A B : ℝ}, 0 ≤ B → A ≤ T * B → A / q ≤ B * T⁻¹ := fun {A B} hB h => by
      rw [div_le_iff₀ hq0]
      have h8 := mul_le_mul_of_nonneg_left hqT (mul_nonneg hB (inv_pos.2 hT0).le)
      have h9 : B * T⁻¹ * (T * T) = T * B := by field_simp
      linarith only [h, h8, h9]
    rw [← hθ, ← hd, e1, ← hm, ← hq, pow_succ, inv_pow, ← hT]
    refine ⟨key hθ0.le ?_, ?_, ?_⟩
    · have h8 := (le_div_iff₀' (by positivity)).1 h3
      have h9 : C₁ * s.α₀ n * (D.A₀ * K * y) ≤ (C₁ + 1) * D.Cα₀ * D.A₀ * K * (s.ĝ n * (w * y)) := by
        have h10 : 0 ≤ D.Cα₀ * D.A₀ * K * (s.ĝ n * (w * y)) := by positivity
        rw [hα]
        linarith only [h10]
      refine le_of_mul_le_mul_right ?_ (show 0 < D.A₀ * K * y by positivity)
      linarith only [h8, h9, hθT]
    · rw [mul_comm T⁻¹, ← mul_assoc d]
      refine key (by positivity) ?_
      have h8 := (le_div_iff₀' (by positivity)).1 h4
      have h9 : w * y * X ≤ w * y * e := mul_le_mul_of_nonneg_left hXe' (by positivity)
      have h10 : C₂ * (s.α₀ n * X) * (4 * D.A₀ * K * y) ≤ s.ĝ n * (4 * (C₂ + 1) * D.Cα₀ * D.A₀ * K * (w * y * e)) := by
        have k1 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ s.ĝ n * (4 * C₂ * D.Cα₀ * D.A₀ * K) by positivity)
        have k2 : 0 ≤ s.ĝ n * (4 * D.Cα₀ * D.A₀ * K * (w * y * e)) := by positivity
        rw [hα]
        linarith only [k1, k2]
      have h11 := mul_le_mul_of_nonneg_left h8 hx.le
      refine le_of_mul_le_mul_right ?_ (show 0 < 4 * D.A₀ * K * y by positivity)
      linarith only [h10, h11, hdT]
    · rw [mul_comm T⁻¹, ← mul_assoc (s.α₀ (l + 1))]
      have hαl : s.α₀ n ≤ 2 * T * s.α₀ (l + 1) := by
        rcases Nat.eq_or_lt_of_le hin with h | h
        · rw [h]
          exact le_mul_of_one_le_left hα0.le (by linarith only [hTm, hm0])
        · have h8 := hs.radius_le hγl hC₀.le hq₀ h hn.le
          have h9 : s.α₀ (l + 1) = D.Cα₀ * s.ĝ (l + 1) * logInv (s.ĝ (l + 1)) ^ D.q₀ := hs.α₀_eq (l + 1) (by omega)
          have h10 : s.α₀ n = D.Cα₀ * s.ĝ n * logInv (s.ĝ n) ^ D.q₀ := hs.α₀_eq n hn.le
          rw [← h9, ← h10] at h8
          have h11 : 0 ≤ s.α₀ (l + 1) := by
            rw [h9]
            exact mul_nonneg (mul_pos hC₀ (hs.ĝ_pos _ (by omega))).le (Real.rpow_nonneg (by linarith only [(hl (l + 1) (by omega)).2.2.2.2.1]) _)
          have h12 : (n : ℝ) - ((l + 1 : ℕ) : ℝ) = m := by
            have e : n = l + 1 + m := by omega
            rw [e]; push_cast; ring
          refine h8.trans (mul_le_mul_of_nonneg_right ?_ h11)
          exact mul_le_mul hβ ((hsq _ (by rw [h12]; exact hm0) (by rw [h12]; linarith only)).trans hTm) (Real.sqrt_nonneg _) two_pos.le
      have hαl0 : 0 ≤ s.α₀ (l + 1) := nonneg_of_mul_nonneg_right (hα0.le.trans hαl) (by positivity)
      refine key (by positivity) ?_
      have h8 := (le_div_iff₀' (by positivity)).1 h5
      have h9 : 4 * C₃ * X ≤ 1 := by
        have k1 := mul_le_mul_of_nonneg_left hXe' (show 0 ≤ 4 * C₃ by positivity)
        linarith only [h8, k1, he0]
      have h10 := mul_le_mul_of_nonneg_left h9 hα0.le
      linarith only [h10, hαl]

/-- **The outer variable, the boundary field, and the mean of a step from the scale `n`**, in the form of `StepRep.systemAt_inner`: with the threshold `t = ϑ_n/g_n`, an outer variable
of at most `K₂t`, and of at most `K₁t` near the inner bonds, `4C_WK₁ ≤ 1`, and the radii of the scale `n + 1` with `c_θ, c_h ≤ c₀`. The number `c₀` depends on the radius `η` of the
imaginary part of the mean, and `γ` on all of them. -/
theorem exists_gamma_mean (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {CW K₁ K₂ η cR : ℝ} (hCW : 0 < CW) (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) (hη : 0 < η)
    (hW : 4 * (CW * K₁) ≤ 1) (hcR : 0 < cR) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {cθ ch : ℝ}, 0 < cθ → cθ ≤ c₀ → 0 < ch → ch ≤ c₀ → ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem},
      s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → 4 ≤ C.L → ∀ {n : ℕ}, n < C.k → ∀ {t θ δ lam R : ℝ}, t = s.ϑ n / s.g n → θ = s.turnRadius C.k cθ (n + 1) →
      δ = 2 * s.bdFieldRadius C.k ch (n + 1) → 0 ≤ lam → lam ≤ Real.exp (-(cR * C.R (n + 1))) → t ^ 2 ≤ R →
        (0 < t ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 32) ∧ (1 + θ) * (K₂ * t + 5 * ((s.g n)⁻¹ * δ)) < 2 * K₂ * t + 1 ∧
        CW * ((1 + θ) * (K₁ * t + 5 * ((s.g n)⁻¹ * δ)) + lam * ((1 + θ) * (K₂ * t + 5 * ((s.g n)⁻¹ * δ)))) < 1 / 3 * t ∧
        CW * ((1 + θ) * (K₁ * t + 5 * ((s.g n)⁻¹ * δ)) + lam * ((1 + θ) * (K₂ * t + 5 * ((s.g n)⁻¹ * δ)))) / R +
          CW * ((6 * θ * (K₂ * t) + 10 * ((s.g n)⁻¹ * δ)) + lam * (6 * θ * (K₂ * t) + 10 * ((s.g n)⁻¹ * δ))) < η := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  obtain ⟨c₀, hc₀, -, E₀, hE₀, H⟩ := exists_outer_nums hCW hK₁ hK₂ one_pos hη hW
  refine ⟨c₀ * (D.A₀ / D.A₁), by positivity, fun {cθ ch} hθ0 hθ hh0 hh => ?_⟩
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_outer D hp₀ hq₁ (E₁ := E₀) hcR le_rfl le_rfl one_pos
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_turn D hp₀ hq₀ hθ0 hh0 hcR le_rfl le_rfl le_rfl (show (0 : ℝ) < 1 / 64 by norm_num)
  refine ⟨min γ₁ γ₂, lt_min g1 g2, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs hL {n} hn {t θ δ lam R} ht hθ' hδ hl0 hl hR => ?_⟩
  obtain ⟨h1, h2, h3, -, -⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hn
  obtain ⟨r1, r2, r3, r4⟩ := (H₂ γ hγ (hγ5.trans (min_le_right _ _)) hs hL).1 (n + 1)
  rw [← ht] at h1 h2 h3
  have hg : 0 < s.g n := (hs.ĝ_pos n hn.le).trans_le (hs.ĝ_le_g n hn.le)
  have ht0 : 0 < t := by linarith only [h2]
  have hϑ : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn.le
  have hεt : s.ε n = D.A₀ / D.A₁ * (t * s.g n) := by rw [ht, div_mul_cancel₀ _ hg.ne', hϑ]; field_simp
  have hmin : min (n + 1 - 1) C.k = n := by rw [Nat.add_sub_cancel]; exact min_eq_left hn.le
  have e1 : θ = cθ * (D.A₁ / D.A₀) / t := by rw [hθ', StepNumbers.turnRadius, hmin, hεt]; field_simp
  have e2 : (s.g n)⁻¹ * δ = 2 * (ch * (D.A₁ / D.A₀)) / t := by rw [hδ, StepNumbers.bdFieldRadius, hmin, hεt]; field_simp
  have hc : ∀ {c : ℝ}, c ≤ c₀ * (D.A₀ / D.A₁) → c * (D.A₁ / D.A₀) ≤ c₀ := fun {c} h => by
    refine (mul_le_mul_of_nonneg_right h (div_pos hA₁ hA₀).le).trans (le_of_eq ?_)
    field_simp
  have h := H (cθ := cθ * (D.A₁ / D.A₀)) (ch := ch * (D.A₁ / D.A₀)) (by positivity) (hc hθ) (by positivity) (hc hh) h1 hl0 (hl.trans h3) hR
  rw [← e1, ← e2, one_mul] at h
  exact ⟨⟨ht0, hθ' ▸ r1, h.1, by rw [hδ]; linarith only [r3], by rw [hδ]; linarith only [r4]⟩, h.2⟩

end CoreLean.WilsonLoop

end
