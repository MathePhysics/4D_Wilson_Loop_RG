module

public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import CoreLean.WilsonLoop.Core.Collection

/-!
# The depths of the collection

Core (`BALABAN_CORE.tex`): the scales `m_j = j + D_j` at which the terms of the operation are
collected, for an admissible system of parameters.

* `CollectionRadii.eq_succ_of_collectScale_eq`, `CollectionRadii.card_collectScale_le_two`:
  `lem:collection-count`, at most two scales have the same `m_j`, and two such scales are
  consecutive.
* `CollectionRadii.depthConstant`, `CollectionRadii.pow_depth_le`, `CollectionRadii.sub_le_of_lt_depth`,
  `CollectionRadii.card_filter_lt_depth_le`: `lem:collection-depth`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} {R : CollectionRadii}

theorem one_le_log_L (C : CubeSystem) : 1 ≤ Real.log C.L := by
  have h3 : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  rw [Real.le_log_iff_exp_le (by linarith only [h3])]
  linarith only [h3, Real.exp_one_lt_d9]

/-- `log ĝ_j^{-2} ≤ log ĝ_{j'}^{-2} + log(2p)` for `j' = j + p`, `p ≥ 1`. -/
theorem StepNumbers.IsAdmissible.logInv_le_add_log (h : s.IsAdmissible D C) {j j' : ℕ}
    (hjj' : j < j') (hj' : j' ≤ C.k) :
    logInv (s.ĝ j) ≤ logInv (s.ĝ j') + Real.log (2 * ((j' : ℝ) - j)) := by
  have hp : (0 : ℝ) < (j' : ℝ) - j := sub_pos.2 (by exact_mod_cast hjj')
  have h1 := h.ĝ_pos j (by omega)
  have h2 := h.ĝ_pos j' hj'
  have h0 : 0 < 1 + D.β₀ := by linarith only [D.β₀_pos]
  have hsq : s.ĝ j' ^ 2 ≤ 2 * ((j' : ℝ) - j) * s.ĝ j ^ 2 := by
    calc s.ĝ j' ^ 2 ≤ ((1 + D.β₀) * Real.sqrt ((j' : ℝ) - j) * s.ĝ j) ^ 2 :=
          pow_le_pow_left₀ h2.le (h.ĝ_growth j j' hjj' hj') 2
      _ = (1 + D.β₀) ^ 2 * ((j' : ℝ) - j) * s.ĝ j ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
      _ ≤ 2 * ((j' : ℝ) - j) * s.ĝ j ^ 2 := by
          have := (StepNumbers.one_add_β₀_sq (D := D))
          gcongr
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  rw [logInv_eq, logInv_eq]
  push_cast at hlog
  linarith only [hlog]

namespace CollectionRadii

/-- One of the three inequalities on the radii in `eq:collection-depth`, moved to a lower scale. -/
private theorem radius_step {L b ϑ x y ρb : ℝ} (hL : 3 ≤ L) (hb : b ^ 2 ≤ 2)
    (hϑ : 0 < ϑ) (hx : 0 < x) {d p : ℕ} (hp : 2 ≤ p) (h : (L ^ d)⁻¹ * ρb ≤ ϑ * y)
    (hyx : y ≤ b * Real.sqrt p * x) : (L ^ (d + (p - 1)))⁻¹ * ρb ≤ ϑ * x := by
  have hL0 : 0 < L := by linarith only [hL]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hB : b * Real.sqrt ((2 + q : ℕ) : ℝ) ≤ L ^ (2 + q - 1) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (2 + q - 1), pow_mul]
    have h9 : (9 : ℝ) ≤ L ^ 2 := by
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
    have hbern : 1 + ((1 + q : ℕ) : ℝ) * 8 ≤ (1 + 8) ^ (1 + q) :=
      one_add_mul_le_pow (by norm_num) _
    have h9' : (1 + 8 : ℝ) ^ (1 + q) ≤ (L ^ 2) ^ (1 + q) :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h9]) _
    rw [show 2 + q - 1 = 1 + q by omega]
    have h2 : b ^ 2 * ((2 + q : ℕ) : ℝ) ≤ 2 * ((2 + q : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    push_cast at h2 hbern ⊢
    linarith only [h2, hbern, h9', hq]
  rw [pow_add, mul_inv, mul_right_comm]
  calc (L ^ d)⁻¹ * ρb * (L ^ (2 + q - 1))⁻¹
      ≤ ϑ * (b * Real.sqrt ((2 + q : ℕ) : ℝ) * x) * (L ^ (2 + q - 1))⁻¹ := by
        refine mul_le_mul_of_nonneg_right (h.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hyx hϑ.le
    _ ≤ ϑ * (L ^ (2 + q - 1) * x) * (L ^ (2 + q - 1))⁻¹ := by gcongr
    _ = ϑ * x := by field_simp

/-- **`lem:collection-count`**, the main step: for radii with
`ρ_{a,g} ≤ (1 + β₀)(g - i)^{1/2} ρ_{a,i}` for `i < g`, two scales `j < j'` with `m_j = m_{j'}` are
consecutive. -/
theorem eq_succ_of_collectScale_eq (h : s.IsAdmissible D C)
    (hγ : 2 * D.r / Real.log C.L ≤ logInv D.γ)
    (hρ₀ : ∀ i g, i < g → g ≤ C.k →
      R.ρ₀ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₀ i)
    (hρ₁ : ∀ i g, i < g → g ≤ C.k →
      R.ρ₁ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₁ i)
    (hρ₂ : ∀ i g, i < g → g ≤ C.k →
      R.ρ₂ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₂ i)
    {j j' : ℕ} (hjj' : j < j') (hj' : j' ≤ C.k) (hm : R.collectScale C j = R.collectScale C j') :
    j' = j + 1 := by
  by_contra hne
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hjj'
  set d := R.depth C (j + p + 1) with hd
  have hD : R.depth C j = d + (p + 1) := by
    have : j + R.depth C j = j + p + 1 + d := hm
    omega
  have hd1 : 1 ≤ d := one_le_depth _
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hlogL := one_le_log_L C
  have hdep := isDepth_depth (R := R) (C := C) (j + p + 1)
  have hcast : (((j + p + 1 : ℕ) : ℝ) - j) = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
  -- `D_j - 1` satisfies the conditions of the depth
  refine absurd (depth_le_of_isDepth (R := R) (C := C) (j := j) (D := d + (p + 1 - 1)) (by omega)
    { M_mul_R_le := ?_, ρbar₀_le := ?_, ρbar₁_le := ?_, ρbar₂_le := ?_ }) (by omega)
  · have h1 := CubeSystem.M_mul_R_le_pow_iff.1 hdep.M_mul_R_le
    refine CubeSystem.M_mul_R_le_pow_iff.2 ?_
    have hr0 : 0 ≤ D.r := by linarith only [D.two_le_r]
    have hr : 0 < D.r := by linarith only [D.two_le_r]
    set y := logInv (s.ĝ (j + p + 1)) with hy
    have hγy : 2 * D.r / Real.log C.L ≤ y := hγ.trans (h.logInv_ge hj')
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hγy
    have hp2 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    set l := Real.log (2 * ((p + 1 : ℕ) : ℝ)) with hl
    have hl2 : l ≤ 2 * p := by
      rw [hl, Real.log_mul (by norm_num) (by positivity)]
      have h2 := Real.log_two_lt_d9
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity)
      push_cast at h3 ⊢
      linarith only [h2, h3, hp2]
    have hl0 : 0 ≤ l := Real.log_nonneg (by push_cast; linarith only [hp2])
    have hx : logInv (s.ĝ j) ≤ y + l := by
      have := h.logInv_le_add_log hjj' hj'
      rwa [hcast] at this
    have hx0 : 0 ≤ logInv (s.ĝ j) := hy0.le.trans (h.logInv_le hjj'.le hj')
    have hkey : logInv (s.ĝ j) ^ D.r ≤ (C.L : ℝ) ^ (C.eR (j + p + 1) + p) := by
      have e1 : y + l ≤ y * Real.exp (l / y) := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l / y)) hy0.le
        have e : y * (l / y + 1) = y + l := by field_simp; ring
        rwa [e] at this
      have e2 : l / y * D.r ≤ Real.log C.L * p := by
        have : D.r / y ≤ Real.log C.L / 2 := by
          rw [div_le_iff₀ (by linarith only [hlogL])] at hγy
          rw [div_le_div_iff₀ hy0 two_pos]
          linarith only [hγy]
        calc l / y * D.r = l * (D.r / y) := by ring
          _ ≤ 2 * p * (Real.log C.L / 2) := mul_le_mul hl2 this (by positivity) (by positivity)
          _ = Real.log C.L * p := by ring
      calc logInv (s.ĝ j) ^ D.r ≤ (y * Real.exp (l / y)) ^ D.r :=
            Real.rpow_le_rpow hx0 (hx.trans e1) hr0
        _ = y ^ D.r * Real.exp (l / y * D.r) := by
            rw [Real.mul_rpow hy0.le (Real.exp_pos _).le, ← Real.exp_mul]
        _ ≤ (C.L : ℝ) ^ C.eR (j + p + 1) * Real.exp (Real.log C.L * p) :=
            mul_le_mul (h.R_least _ hj').1 (Real.exp_le_exp.2 e2) (Real.exp_pos _).le (by positivity)
        _ = (C.L : ℝ) ^ (C.eR (j + p + 1) + p) := by
            rw [pow_add, Real.exp_mul, Real.exp_log (by linarith only [hL]), Real.rpow_natCast]
    have := (h.R_least j (by omega)).2 hkey
    omega
  · have := hρ₀ j (j + p + 1) hjj' hj'
    rw [hcast] at this
    exact radius_step hL (StepNumbers.one_add_β₀_sq (D := D)) R.θ_pos (R.ρ₀_pos j) (by omega) hdep.ρbar₀_le this
  · have := hρ₁ j (j + p + 1) hjj' hj'
    rw [hcast] at this
    exact radius_step hL (StepNumbers.one_add_β₀_sq (D := D)) R.θ_pos (R.ρ₁_pos j) (by omega) hdep.ρbar₁_le this
  · have := hρ₂ j (j + p + 1) hjj' hj'
    rw [hcast] at this
    have h2 := radius_step hL (StepNumbers.one_add_β₀_sq (D := D)) one_pos (R.ρ₂_pos j) (by omega)
      (by rw [one_mul]; exact hdep.ρbar₂_le) this
    rwa [one_mul] at h2

/-- **`lem:collection-count`**: for every `m` there are at most two scales `j` with `m_j = m`. -/
theorem card_collectScale_le_two (h : s.IsAdmissible D C)
    (hγ : 2 * D.r / Real.log C.L ≤ logInv D.γ)
    (hρ₀ : ∀ i g, i < g → g ≤ C.k →
      R.ρ₀ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₀ i)
    (hρ₁ : ∀ i g, i < g → g ≤ C.k →
      R.ρ₁ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₁ i)
    (hρ₂ : ∀ i g, i < g → g ≤ C.k →
      R.ρ₂ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₂ i) (m : ℕ) :
    #{j ∈ range (C.k + 1) | R.collectScale C j = m} ≤ 2 := by
  by_contra hcon
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hcon)
  simp only [mem_filter, mem_range] at ha hb hc
  have key : ∀ i i', i < C.k + 1 ∧ R.collectScale C i = m → i' < C.k + 1 ∧ R.collectScale C i' = m →
      i < i' → i' = i + 1 := fun i i' hi hi' hlt ↦
    eq_succ_of_collectScale_eq h hγ hρ₀ hρ₁ hρ₂ hlt (by omega) (hi.2.trans hi'.2.symm)
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  have h3 := key a c ha hc
  have h4 := key c a hc ha
  have h5 := key b c hb hc
  have h6 := key c b hc hb
  omega

variable (D C R) in
/-- **The constant `C_D`** of `lem:collection-depth`, for the radii `ρ_{0,i} = α_{0,i}/f`,
`ρ_{1,i} = α_{1,i}/f`, and `ρ_{2,i} = c ρ_{0,i}`. -/
def depthConstant (f c : ℝ) : ℝ :=
  C.L * max 1 (max (C.L * C.M * (2 * D.r / Real.exp 1) ^ D.r)
    (max (R.ρbar₀ * f / (R.θ * D.Cα₀)) (max (R.ρbar₁ * f / (R.θ * D.Cα₁))
      (R.ρbar₂ * f / (c * D.Cα₀)))))

theorem L_le_depthConstant (f c : ℝ) : (C.L : ℝ) ≤ R.depthConstant D C f c :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_left _ _)

/-- **`lem:collection-depth`**, the depths: `L^{D_j} ≤ C_D / ĝ_j`. -/
theorem pow_depth_le (h : s.IsAdmissible D C) (hγ : D.γ ≤ Real.exp (-(1 / 2))) (hq₀ : 0 ≤ D.q₀)
    (hq₁ : 0 ≤ D.q₁) {f c : ℝ} (hf : 0 < f) (hc : 0 < c) {j : ℕ} (hj : j ≤ C.k)
    (hρ₀ : R.ρ₀ j = s.α₀ j / f) (hρ₁ : R.ρ₁ j = s.α₁ j / f) (hρ₂ : R.ρ₂ j = c * R.ρ₀ j) :
    (C.L : ℝ) ^ R.depth C j ≤ R.depthConstant D C f c / s.ĝ j := by
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hL0 : (0 : ℝ) < C.L := by linarith only [hL]
  have hg := h.ĝ_pos j hj
  have hr : 0 < D.r := by linarith only [D.two_le_r]
  have hCα₀ := D.Cα₀_pos
  have hCα₁ := D.Cα₁_pos
  have hθ := R.θ_pos
  -- `log ĝ_j^{-2} ≥ 1`
  have hlogg : Real.log (s.ĝ j) ≤ -(1 / 2) := by
    rw [Real.log_le_iff_le_exp hg]
    exact (h.ĝ_le j hj).trans hγ
  have hx1 : 1 ≤ logInv (s.ĝ j) := by rw [logInv_eq]; linarith only [hlogg]
  set x := logInv (s.ĝ j) with hx
  have hx0 : 0 < x := by linarith only [hx1]
  by_contra hcon
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (two_le_depth (R := R) (C := C) j)
  rw [hd, show 2 + d = (1 + d) + 1 by ring, pow_succ, not_le, depthConstant, mul_div_assoc,
    mul_comm, mul_lt_mul_iff_of_pos_right hL0, div_lt_iff₀ hg, max_lt_iff, max_lt_iff, max_lt_iff,
    max_lt_iff] at hcon
  obtain ⟨-, hR, h0, h1, h2⟩ := hcon
  have hP : (0 : ℝ) < (C.L : ℝ) ^ (1 + d) := by positivity
  have hrad₀ : D.Cα₀ * s.ĝ j / f ≤ R.ρ₀ j := by
    rw [hρ₀, h.α₀_eq j hj]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hx1 hq₀)) hf.le
  have hrad₁ : D.Cα₁ * s.ĝ j / f ≤ R.ρ₁ j := by
    rw [hρ₁, h.α₁_eq j hj]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hx1 hq₁)) hf.le
  refine absurd (depth_le_of_isDepth (R := R) (C := C) (j := j) (D := 1 + d) (by omega)
    { M_mul_R_le := ?_, ρbar₀_le := ?_, ρbar₁_le := ?_, ρbar₂_le := ?_ }) (by omega)
  · -- `R_j ≤ L x^r` and `x^r ≤ (2r/e)^r / ĝ_j`
    have hRj : (C.R j : ℝ) ≤ C.L * x ^ D.r := by
      have hx1r : 1 ≤ x ^ D.r := Real.one_le_rpow hx1 hr.le
      rw [CubeSystem.R, Nat.cast_pow]
      rcases Nat.eq_zero_or_pos (C.eR j) with h0 | h0
      · rw [h0, pow_zero]; exact one_le_mul_of_one_le_of_one_le (by linarith only [hL]) hx1r
      · have hlt : (C.L : ℝ) ^ (C.eR j - 1) < x ^ D.r := by
          by_contra hge
          have := (h.R_least j hj).2 (not_lt.1 hge)
          omega
        obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [he, Nat.succ_sub_one] at hlt
        rw [he, pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left hlt.le hL0.le
    have hxr : x ^ D.r * s.ĝ j ≤ (2 * D.r / Real.exp 1) ^ D.r := by
      have e1 : x ≤ 2 * D.r / Real.exp 1 * Real.exp (x / (2 * D.r)) := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / (2 * D.r) - 1))
          (show 0 ≤ 2 * D.r by linarith only [hr])
        rw [Real.exp_sub] at this
        calc x = 2 * D.r * (x / (2 * D.r) - 1 + 1) := by field_simp; ring
          _ ≤ _ := this
          _ = _ := by ring
      have e2 : Real.exp (x / (2 * D.r)) ^ D.r = (s.ĝ j)⁻¹ := by
        rw [← Real.exp_mul, show x / (2 * D.r) * D.r = -Real.log (s.ĝ j) by
          rw [hx, logInv_eq]; field_simp, Real.exp_neg, Real.exp_log hg]
      calc x ^ D.r * s.ĝ j
          ≤ (2 * D.r / Real.exp 1 * Real.exp (x / (2 * D.r))) ^ D.r * s.ĝ j :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0.le e1 hr.le) hg.le
        _ = (2 * D.r / Real.exp 1) ^ D.r := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, e2, inv_mul_cancel_right₀ hg.ne']
    have hM : (0 : ℝ) ≤ C.M := Nat.cast_nonneg _
    have : ((C.M * C.R j : ℕ) : ℝ) ≤ ((C.L ^ (1 + d) : ℕ) : ℝ) := by
      push_cast
      refine le_of_mul_le_mul_right ?_ hg
      calc (C.M : ℝ) * C.R j * s.ĝ j ≤ C.M * (C.L * x ^ D.r) * s.ĝ j := by gcongr
        _ = C.L * C.M * (x ^ D.r * s.ĝ j) := by ring
        _ ≤ C.L * C.M * (2 * D.r / Real.exp 1) ^ D.r := by gcongr
        _ ≤ (C.L : ℝ) ^ (1 + d) * s.ĝ j := hR.le
    exact_mod_cast this
  · rw [inv_mul_le_iff₀ hP]
    rw [div_lt_iff₀ (by positivity)] at h0
    have := mul_le_mul_of_nonneg_left hrad₀ (mul_pos hP hθ).le
    refine le_trans (le_of_mul_le_mul_right ?_ hf) (this.trans_eq (by ring))
    calc R.ρbar₀ * f ≤ _ := h0.le
      _ = _ := by field_simp
  · rw [inv_mul_le_iff₀ hP]
    rw [div_lt_iff₀ (by positivity)] at h1
    have := mul_le_mul_of_nonneg_left hrad₁ (mul_pos hP hθ).le
    refine le_trans (le_of_mul_le_mul_right ?_ hf) (this.trans_eq (by ring))
    calc R.ρbar₁ * f ≤ _ := h1.le
      _ = _ := by field_simp
  · rw [inv_mul_le_iff₀ hP, hρ₂]
    rw [div_lt_iff₀ (by positivity)] at h2
    have := mul_le_mul_of_nonneg_left hrad₀ (mul_pos hP hc).le
    refine le_trans (le_of_mul_le_mul_right ?_ hf) (this.trans_eq (by ring))
    calc R.ρbar₂ * f ≤ _ := h2.le
      _ = _ := by field_simp

/-- **`lem:collection-depth`**, the scales which are not yet collected: a scale `j ≤ n` with
`n - j < D_j` satisfies `n - j ≤ log(2 C_D² ĝ_n^{-2}) / log L`. -/
theorem sub_le_of_lt_depth (h : s.IsAdmissible D C) (hγ : D.γ ≤ Real.exp (-(1 / 2)))
    (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {f c : ℝ} (hf : 0 < f) (hc : 0 < c) {j n : ℕ} (hjn : j ≤ n)
    (hn : n ≤ C.k) (hρ₀ : R.ρ₀ j = s.α₀ j / f) (hρ₁ : R.ρ₁ j = s.α₁ j / f)
    (hρ₂ : R.ρ₂ j = c * R.ρ₀ j) (hlt : n - j < R.depth C j) :
    ((n - j : ℕ) : ℝ) ≤
      Real.log (2 * R.depthConstant D C f c ^ 2 * (s.ĝ n)⁻¹ ^ 2) / Real.log C.L := by
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hL0 : (0 : ℝ) < C.L := by linarith only [hL]
  have hgn := h.ĝ_pos n hn
  have hgj := h.ĝ_pos j (hjn.trans hn)
  have hCD : 1 ≤ R.depthConstant D C f c := (by linarith only [hL] : (1 : ℝ) ≤ C.L).trans
    (L_le_depthConstant f c)
  set K := R.depthConstant D C f c with hK
  have hK0 : 0 < K := by linarith only [hCD]
  rw [le_div_iff₀ (by linarith only [one_le_log_L C]), ← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  rcases Nat.eq_zero_or_pos (n - j) with h0 | h0
  · rw [h0, pow_zero]
    have hg1 : s.ĝ n ≤ 1 := (h.ĝ_le n hn).trans (hγ.trans (Real.exp_le_one_iff.2 (by norm_num)))
    have h1 : 1 ≤ (s.ĝ n)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hgn).2 hg1)
    have h2 : 1 ≤ K ^ 2 := one_le_pow₀ hCD
    have h3 := one_le_mul_of_one_le_of_one_le h2 h1
    linarith only [h3]
  · set t := n - j with ht
    have hcast : ((n : ℝ) - j) = t := by rw [ht, Nat.cast_sub hjn]
    have hgr := h.ĝ_growth j n (by omega) hn
    rw [hcast] at hgr
    -- `L^t ĝ_n ≤ (1 + β₀) t^{1/2} C_D`
    have h1 : (C.L : ℝ) ^ t * s.ĝ n ≤ (1 + D.β₀) * Real.sqrt t * K := by
      have hp := (pow_le_pow_right₀ (by linarith only [hL] : (1 : ℝ) ≤ C.L) hlt.le).trans
        (pow_depth_le h hγ hq₀ hq₁ hf hc (hjn.trans hn) hρ₀ hρ₁ hρ₂)
      rw [le_div_iff₀ hgj] at hp
      have hβ : 0 ≤ (1 + D.β₀) * Real.sqrt t :=
        mul_nonneg (by linarith only [D.β₀_pos]) (Real.sqrt_nonneg _)
      calc (C.L : ℝ) ^ t * s.ĝ n ≤ (C.L : ℝ) ^ t * ((1 + D.β₀) * Real.sqrt t * s.ĝ j) := by gcongr
        _ = (1 + D.β₀) * Real.sqrt t * ((C.L : ℝ) ^ t * s.ĝ j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp hβ
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)] at h2
    have htL : (t : ℝ) ≤ (C.L : ℝ) ^ t := by
      exact_mod_cast (Nat.lt_pow_self C.toScales.one_lt_L).le
    have h3 : ((C.L : ℝ) ^ t) ^ 2 * s.ĝ n ^ 2 ≤ (C.L : ℝ) ^ t * (2 * K ^ 2) :=
      h2.trans (by
        have h4 := StepNumbers.one_add_β₀_sq (D := D)
        calc (1 + D.β₀) ^ 2 * t * K ^ 2 ≤ 2 * (C.L : ℝ) ^ t * K ^ 2 := by gcongr
          _ = (C.L : ℝ) ^ t * (2 * K ^ 2) := by ring)
    rw [sq ((C.L : ℝ) ^ t), mul_assoc, mul_le_mul_iff_right₀ (by positivity)] at h3
    rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]

/-- **`lem:collection-depth`**: the number of the scales `j ≤ n` with `n - j < D_j` is at most
`1 + log(2 C_D² ĝ_n^{-2}) / log L`. -/
theorem card_filter_lt_depth_le (h : s.IsAdmissible D C) (hγ : D.γ ≤ Real.exp (-(1 / 2)))
    (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {f c : ℝ} (hf : 0 < f) (hc : 0 < c) {n : ℕ} (hn : n ≤ C.k)
    (hρ₀ : ∀ j ≤ n, R.ρ₀ j = s.α₀ j / f) (hρ₁ : ∀ j ≤ n, R.ρ₁ j = s.α₁ j / f)
    (hρ₂ : ∀ j ≤ n, R.ρ₂ j = c * R.ρ₀ j) :
    (#{j ∈ range (n + 1) | n - j < R.depth C j} : ℝ) ≤
      1 + Real.log (2 * R.depthConstant D C f c ^ 2 * (s.ĝ n)⁻¹ ^ 2) / Real.log C.L := by
  set B := Real.log (2 * R.depthConstant D C f c ^ 2 * (s.ĝ n)⁻¹ ^ 2) / Real.log C.L with hB
  have hmem : ∀ j ≤ n, n - j < R.depth C j → ((n - j : ℕ) : ℝ) ≤ B := fun j hj hlt ↦
    sub_le_of_lt_depth h hγ hq₀ hq₁ hf hc hj hn (hρ₀ j hj) (hρ₁ j hj) (hρ₂ j hj) hlt
  have hB0 : 0 ≤ B := by
    have := hmem n le_rfl (by have := one_le_depth (R := R) (C := C) n; omega)
    simpa using this
  have hcard : #{j ∈ range (n + 1) | n - j < R.depth C j} ≤ #(range (⌊B⌋₊ + 1)) := by
    refine card_le_card_of_injOn (n - ·) (fun j hj ↦ ?_) fun j hj j' hj' hjj' ↦ ?_
    · obtain ⟨hj, hlt⟩ := mem_filter.1 hj
      have hj := mem_range.1 hj
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hmem j (by omega) hlt))))
    · have h1 := mem_range.1 (mem_filter.1 hj).1
      have h2 := mem_range.1 (mem_filter.1 hj').1
      simp only at hjj'
      omega
  rw [card_range] at hcard
  have h1 : (#{j ∈ range (n + 1) | n - j < R.depth C j} : ℝ) ≤ ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have h2 := Nat.floor_le hB0
  push_cast at h1
  linarith only [h1, h2]

end CollectionRadii

end CoreLean.WilsonLoop

end
