module

public import CoreLean.WilsonLoop.Core.CreatedNumbers
public import CoreLean.WilsonLoop.Core.CollectionDepths
public import CoreLean.WilsonLoop.Core.StepOuterNums

@[expose] public section

/-!
# The numbers of the new boundary terms for small couplings

Core, the proof of `thm:step-density`, "The constants which are chosen after the block sizes". The numbers of the inner integral of a step at the arguments of a new boundary term are
chosen in this order: the bound `η` of the imaginary part of the mean, from the constants of the activities; the numbers `c_θ`, `c_h` of the radii, from `η`; and `γ`.

* `epsHm_le_ratio_of_le_one`: the bound of `ε^m_H` with the factors of the imaginary part of the mean.
* `exists_inner_nums`: the conditions of the activities, with an arbitrary bound `β` for the terms of the inner integral.
* `exists_gamma_outer`: for small `γ` the threshold `E = ϑ_n/g_n` is large, the contributions of the bonds at the distance of the collar are at most `E⁻²`, the tail is at most `ϑ_n`,
  and the radii of the pairs leave room for the factor `E²`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open WalkFamilies.ActStep WalkFamilies

/-- The number `ε^m_H` at a mean with an imaginary part, `θ ≤ 1`. -/
theorem epsHm_le_ratio_of_le_one {cA E₀ κ L M Cw x t θ : ℝ} (hcA : 0 < cA) (hL : 0 < L) (hM : 0 < M) (hx : 0 ≤ x) (hθ : θ ≤ 1) (hw : wM cA M t ≤ Cw * x) :
    epsHm cA E₀ x κ L M t θ ≤ Real.exp (2 ^ 9 + 32) * (createdRatio cA E₀ κ L M Cw * x) := by
  have h7 := PolymerGrid.D7_pos
  have hw0 : 0 ≤ wM cA M t := (Real.exp_pos _).le
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * L ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) * (M ^ (8 : ℕ) / cA) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 : epsHm cA E₀ x κ L M t θ = Real.exp (2 ^ 9 * θ) * (P * x + Q * (Real.exp (32 * θ) * wM cA M t)) := by
    unfold epsHm epsH
    rw [hP, hQ]
    ring
  have h2 : createdRatio cA E₀ κ L M Cw = P + Q * Cw := by unfold createdRatio; rw [hP, hQ]
  have h3 : Real.exp (2 ^ 9 * θ) ≤ Real.exp (2 ^ 9) := Real.exp_le_exp.2 (by linarith only [hθ])
  have h4 : Real.exp (32 * θ) ≤ Real.exp 32 := Real.exp_le_exp.2 (by linarith only [hθ])
  have h5 : (1 : ℝ) ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
  have h6 : 0 ≤ Q * (Cw * x) := mul_nonneg hQ0 (hw0.trans hw)
  have h8 : P * x + Q * (Real.exp (32 * θ) * wM cA M t) ≤ Real.exp 32 * (P * x + Q * (Cw * x)) := by
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul h4 hw hw0 (Real.exp_pos 32).le) hQ0
    have k2 := le_mul_of_one_le_left (mul_nonneg hP0 hx) h5
    have k3 : Real.exp 32 * (P * x + Q * (Cw * x)) = Real.exp 32 * (P * x) + Q * (Real.exp 32 * (Cw * x)) := by ring
    rw [k3]
    exact add_le_add k2 k1
  rw [h1, h2, Real.exp_add]
  refine (mul_le_mul h3 h8 (by positivity) (Real.exp_pos _).le).trans (le_of_eq ?_)
  ring

/-- **The conditions of the inner integral at the arguments of a boundary term.** For every bound `β > 0` there are a radius `η` of the imaginary part of the mean and a number `τ`
such that the terms `𝖤^ã(X)` are at most `β` if the potentials are at most `x ≤ τ` and the Gaussian factor is at most `C_wx`. -/
theorem exists_inner_nums {cA E₀ κ L M Cw Cθ β : ℝ} (hcA : 0 < cA) (hL : 0 < L) (hM : 0 < M) (hCw : 0 ≤ Cw) (hCθ : 0 ≤ Cθ) (hβ : 0 < β) :
    ∃ η τ : ℝ, 0 < η ∧ 0 < τ ∧ Cθ * η ^ 2 ≤ 1 ∧ ∀ x, 0 < x → x ≤ τ → 2 * x * M ^ (8 : ℕ) ≤ cA ∧ ∀ t, wM cA M t ≤ Cw * x →
      2 ^ 11 * epsHm cA E₀ x κ L M t (Cθ * η ^ 2) ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) ∧
      2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ x κ L M t (Cθ * η ^ 2) ≤ β := by
  have h7 := PolymerGrid.c7_pos
  have hC7 := PolymerGrid.C7_pos
  obtain ⟨Cr, hCr⟩ : ∃ y, y = Real.exp (2 ^ 9 + 32) * createdRatio cA E₀ κ L M Cw := ⟨_, rfl⟩
  have hCr0 : 0 < Cr := by rw [hCr]; exact mul_pos (Real.exp_pos _) (createdRatio_pos hcA hL hM hCw)
  have hη : Cθ * (1 / (1 + Cθ)) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    have h1 : 0 ≤ Cθ ^ 2 := sq_nonneg _
    linarith only [h1, hCθ]
  refine ⟨1 / (1 + Cθ), min (cA / (2 * M ^ (8 : ℕ))) (min (PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) / (2 ^ 11 * Cr)) (β / (2 ^ 11 * PolymerGrid.C7 * Cr))),
    by positivity, by positivity, hη, fun x hx hxτ => ⟨?_, fun t ht => ?_⟩⟩
  · have h1 := (le_div_iff₀' (by positivity)).1 (hxτ.trans (min_le_left _ _))
    linarith only [h1]
  · have h1 := epsHm_le_ratio_of_le_one (E₀ := E₀) (κ := κ) hcA hL hM hx.le hη ht
    have h2 : epsHm cA E₀ x κ L M t (Cθ * (1 / (1 + Cθ)) ^ 2) ≤ Cr * x := h1.trans (le_of_eq (by rw [hCr]; ring))
    have h3 := (le_div_iff₀' (by positivity)).1 (hxτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 := (le_div_iff₀' (by positivity)).1 (hxτ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 ^ 11 * PolymerGrid.C7)
    exact ⟨by linarith only [h2, h3], by linarith only [h4, h5]⟩

/-- The width of the collar is at least `ℓ²`, `ℓ = log ĝ_{n+1}^{-2}`, so that the decay over the collar is faster than every power of the coupling of the step. -/
theorem StepNumbers.IsAdmissible.exp_collar_le {D : ThresholdData} {s : StepNumbers} {C : CubeSystem} (hs : s.IsAdmissible D C) {cR : ℝ} (hcR : 0 < cR) {n : ℕ} (hn : n < C.k)
    (h2 : 2 ≤ logInv (s.ĝ (n + 1))) (h8 : 8 / cR ≤ logInv (s.ĝ (n + 1))) : logInv (s.ĝ n) ≤ 2 * logInv (s.ĝ (n + 1)) ∧
      Real.exp (-(cR * C.R (n + 1))) ≤ Real.exp (-1 * logInv (s.ĝ n)) * Real.exp (-1 * logInv (s.ĝ n)) := by
  have hℓℓ := hs.logInv_le_add_log (Nat.lt_succ_self n) hn
  have hR : logInv (s.ĝ (n + 1)) ^ D.r ≤ (C.R (n + 1) : ℝ) := by
    have h := (hs.R_least (n + 1) hn).1
    refine le_trans (show _ ≤ (C.L : ℝ) ^ C.eR (n + 1) from h) (le_of_eq ?_)
    rw [show C.R (n + 1) = C.L ^ C.eR (n + 1) from rfl]
    push_cast
    rfl
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = logInv (s.ĝ n) := ⟨_, rfl⟩
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ, ℓ = logInv (s.ĝ (n + 1)) := ⟨_, rfl⟩
  rw [← hℓ] at hℓℓ ⊢
  rw [← hℓ'] at hℓℓ hR h2 h8 ⊢
  have hlog : Real.log (2 * (((n + 1 : ℕ) : ℝ) - n)) ≤ 1 := by
    rw [show (2 : ℝ) * (((n + 1 : ℕ) : ℝ) - n) = 2 by push_cast; ring]
    linarith only [Real.log_two_lt_d9]
  have hdbl : ℓ ≤ 2 * ℓ' := by linarith only [hℓℓ, hlog, h2]
  have h0 : 0 < ℓ' := by linarith only [h2]
  refine ⟨hdbl, ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h5 : ℓ' ^ 2 ≤ (C.R (n + 1) : ℝ) := by
    refine le_trans ?_ hR
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [h2]) D.two_le_r
  have h6 : 8 ≤ cR * ℓ' := (div_le_iff₀' hcR).1 h8
  have h7 := mul_le_mul_of_nonneg_left h5 hcR.le
  have h9 := mul_le_mul_of_nonneg_right h6 h0.le
  have h10 : cR * ℓ' * ℓ' = cR * ℓ' ^ 2 := by ring
  linarith only [h7, h9, h10, hdbl, h0]

/-- **The thresholds and the collar for small couplings.** Let `E = ϑ_n/g_n`. For small `γ` it is at least a given number, the decay over the collar `R_{n+1}` with the rate `c_R`
is at most `E⁻²`, also with the constant of the tail, `C_tE²e^{-c_RR_{n+1}} ≤ ϑ_n`, and the radii of the pairs of the scale `n + 1` leave room for `C_s + E²` sources. -/
theorem exists_gamma_outer (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) {E₁ cR Ct Cs cs : ℝ} (hcR : 0 < cR) (hCt : 0 ≤ Ct) (hCs : 0 ≤ Cs) (hcs : 0 < cs) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {n : ℕ}, n < C.k → E₁ ≤ s.ϑ n / s.g n ∧ 1 ≤ s.ϑ n / s.g n ∧ Real.exp (-(cR * C.R (n + 1))) ≤ 1 / (s.ϑ n / s.g n) ^ 2 ∧
        Ct * Real.exp (-(cR * C.R (n + 1))) * (s.ϑ n / s.g n) ^ 2 ≤ s.ϑ n ∧ (Cs + (s.ϑ n / s.g n) ^ 2) * (s.α₀ (n + 1) + s.α₁ (n + 1)) ≤ cs := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hC₀ := D.Cα₀_pos
  have hC₁ := D.Cα₁_pos
  have hK : 0 < (Cs + D.A₁ ^ 2 * (2 ^ D.p₀) ^ 2) * (D.Cα₀ + D.Cα₁) := by positivity
  have hE := ((tendsto_rpow_atTop hp₀).const_mul_atTop (show 0 < 2 / 3 * D.A₁ by positivity)).eventually_ge_atTop (max E₁ 1)
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * D.p₀) 1 one_pos).eventually_le_const
    (show 0 < min (1 / D.A₁ ^ 2) (1 / ((Ct + 1) * D.A₁)) by positivity)
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (max 2 (8 / cR))).and (hE.and (hT.and
    (eventually_radius_le (D.q₀ + 2 * D.p₀) (div_pos hcs hK)))))
  refine ⟨γ₅, hγ₅, hγ1, fun γ hγ hγ5 {s C} hs {n} hn => ?_⟩
  have hx := hs.ĝ_pos n hn.le
  have hx' := hs.ĝ_pos (n + 1) hn
  have hg : 0 < s.g n := hx.trans_le (hs.ĝ_le_g n hn.le)
  obtain ⟨h1, h2, h3, -⟩ := H _ hx ((hs.ĝ_le n hn.le).trans hγ5)
  obtain ⟨h1', -, -, h4'⟩ := H _ hx' ((hs.ĝ_le (n + 1) hn).trans hγ5)
  rw [← eq_exp_logInv hx'] at h4'
  have hexp := eq_exp_logInv hx
  obtain ⟨hdbl, hXℓ⟩ := hs.exp_collar_le hcR hn ((le_max_left _ _).trans h1') ((le_max_right _ _).trans h1')
  have hα₀ : s.α₀ (n + 1) = D.Cα₀ * s.ĝ (n + 1) * logInv (s.ĝ (n + 1)) ^ D.q₀ := hs.α₀_eq (n + 1) hn
  have hα₁ : s.α₁ (n + 1) = D.Cα₁ * s.ĝ (n + 1) * logInv (s.ĝ (n + 1)) ^ D.q₀ := hq₁ ▸ hs.α₁_eq (n + 1) hn
  have hϑ : s.ϑ n = D.A₁ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := by
    have h8 : s.ε n = D.A₀ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := hs.ε_eq n hn.le
    have h9 : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn.le
    rw [h9, h8]; field_simp
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = logInv (s.ĝ n) := ⟨_, rfl⟩
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ, ℓ = logInv (s.ĝ (n + 1)) := ⟨_, rfl⟩
  rw [← hℓ] at h1 h2 h3 hexp hϑ hdbl hXℓ
  rw [← hℓ'] at h1' h4' hα₀ hα₁ hdbl
  have hℓ2 : 2 ≤ ℓ := (le_max_left _ _).trans h1
  have hℓ2' : 2 ≤ ℓ' := (le_max_left _ _).trans h1'
  have hℓ0 : 0 < ℓ := by linarith only [hℓ2]
  have hℓ0' : 0 < ℓ' := by linarith only [hℓ2']
  -- the threshold
  obtain ⟨E, hE'⟩ : ∃ E, E = s.ϑ n / s.g n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ℓ ^ D.p₀ := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos hℓ0 _
  rw [← hy] at hϑ h2
  have hEg : E * s.g n = D.A₁ * s.ĝ n * y := by rw [hE', div_mul_cancel₀ _ hg.ne', hϑ]
  have hElo : 2 / 3 * D.A₁ * y ≤ E := by
    have h5 : Real.sqrt (3 / 2) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h6 : s.g n ≤ 3 / 2 * s.ĝ n := (hs.g_le_ĝ n hn.le).trans (mul_le_mul_of_nonneg_right h5 hx.le)
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 / 3 * D.A₁ * y by positivity)
    refine le_of_mul_le_mul_right ?_ hg
    linarith only [h7, hEg]
  have hEhi : E ≤ D.A₁ * y := by
    have h7 := mul_le_mul_of_nonneg_left (hs.ĝ_le_g n hn.le) (show 0 ≤ D.A₁ * y by positivity)
    refine le_of_mul_le_mul_right ?_ hg
    linarith only [h7, hEg]
  have hE1 : max E₁ 1 ≤ E := h2.trans hElo
  have hE0 : 0 < E := zero_lt_one.trans_le ((le_max_right _ _).trans hE1)
  have hE2 : E ^ 2 ≤ D.A₁ ^ 2 * y ^ 2 := (pow_le_pow_left₀ hE0.le hEhi 2).trans_eq (mul_pow _ _ _)
  have hyy : y ^ 2 = ℓ ^ (2 * D.p₀) := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
  -- the decay over the collar
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(cR * C.R (n + 1))) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  rw [← hX] at hXℓ
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-1 * ℓ) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by rw [he]; exact Real.exp_le_one_iff.2 (by linarith only [hℓ0])
  rw [← he, ← hyy] at h3
  rw [← he] at hXℓ
  have h3a := (le_div_iff₀' (by positivity)).1 (h3.trans (min_le_left _ _))
  have h3b := (le_div_iff₀' (by positivity)).1 (h3.trans (min_le_right _ _))
  have hee : e ≤ s.ĝ n := by
    rw [hexp, he]
    exact Real.exp_le_exp.2 (by linarith only [hℓ0])
  have hy1 : 1 ≤ y := by rw [hy]; exact Real.one_le_rpow (by linarith only [hℓ2]) hp₀.le
  rw [← hE', ← hX]
  refine ⟨(le_max_left _ _).trans hE1, (le_max_right _ _).trans hE1, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h5 : X * E ^ 2 ≤ e * e * (D.A₁ ^ 2 * y ^ 2) := mul_le_mul hXℓ hE2 (sq_nonneg _) (mul_nonneg he0.le he0.le)
    have h6 : e * e * (D.A₁ ^ 2 * y ^ 2) = e * (D.A₁ ^ 2 * (y ^ 2 * e)) := by ring
    have h7 := mul_le_mul_of_nonneg_left h3a he0.le
    linarith only [h5, h6, h7, he1]
  · have h5 : X * E ^ 2 ≤ e * e * (D.A₁ ^ 2 * y ^ 2) := mul_le_mul hXℓ hE2 (sq_nonneg _) (mul_nonneg he0.le he0.le)
    have h6 := mul_le_mul_of_nonneg_left h5 hCt
    have h7 : Ct * (e * e * (D.A₁ ^ 2 * y ^ 2)) ≤ e * D.A₁ * ((Ct + 1) * D.A₁ * (y ^ 2 * e)) := by
      have h8 : e * D.A₁ * ((Ct + 1) * D.A₁ * (y ^ 2 * e)) = Ct * (e * e * (D.A₁ ^ 2 * y ^ 2)) + e * e * (D.A₁ ^ 2 * y ^ 2) := by ring
      have h9 : 0 ≤ e * e * (D.A₁ ^ 2 * y ^ 2) := by positivity
      linarith only [h8, h9]
    have h8 := mul_le_mul_of_nonneg_left h3b (mul_nonneg he0.le hA₁.le)
    have h9 : e * D.A₁ ≤ s.ϑ n := by
      rw [hϑ]
      have k1 := mul_le_mul_of_nonneg_left hee hA₁.le
      have k2 := le_mul_of_one_le_right (mul_pos hA₁ hx).le hy1
      linarith only [k1, k2]
    linarith only [h6, h7, h8, h9]
  · -- the room for the sources
    obtain ⟨z, hz⟩ : ∃ z, z = ℓ' ^ (2 * D.p₀) := ⟨_, rfl⟩
    have hz1 : 1 ≤ z := by rw [hz]; exact Real.one_le_rpow (by linarith only [hℓ2']) (by linarith only [hp₀])
    have h5 : y ^ 2 ≤ (2 ^ D.p₀) ^ 2 * z := by
      have h6 : y ≤ 2 ^ D.p₀ * ℓ' ^ D.p₀ := by
        rw [hy, ← Real.mul_rpow (by norm_num) hℓ0'.le]
        exact Real.rpow_le_rpow hℓ0.le hdbl hp₀.le
      refine (pow_le_pow_left₀ hy0.le h6 2).trans (le_of_eq ?_)
      rw [mul_pow, hz]
      congr 1
      rw [← Real.rpow_natCast (ℓ' ^ D.p₀), ← Real.rpow_mul hℓ0'.le]; congr 1; push_cast; ring
    have h6 : Cs + E ^ 2 ≤ (Cs + D.A₁ ^ 2 * (2 ^ D.p₀) ^ 2) * z := by
      have k1 := mul_le_mul_of_nonneg_left h5 (sq_nonneg D.A₁)
      have k2 := le_mul_of_one_le_right hCs hz1
      linarith only [hE2, k1, k2]
    have h7 : s.α₀ (n + 1) + s.α₁ (n + 1) = (D.Cα₀ + D.Cα₁) * (s.ĝ (n + 1) * ℓ' ^ D.q₀) := by rw [hα₀, hα₁]; ring
    have h8 : 0 ≤ (D.Cα₀ + D.Cα₁) * (s.ĝ (n + 1) * ℓ' ^ D.q₀) :=
      mul_nonneg (add_pos hC₀ hC₁).le (mul_nonneg hx'.le (Real.rpow_nonneg hℓ0'.le _))
    rw [h7]
    refine (mul_le_mul_of_nonneg_right h6 h8).trans ?_
    have h9 := (le_div_iff₀' hK).1 h4'
    rw [Real.rpow_add hℓ0', ← hz] at h9
    refine le_trans (le_of_eq ?_) h9
    ring

end CoreLean.WilsonLoop

end
