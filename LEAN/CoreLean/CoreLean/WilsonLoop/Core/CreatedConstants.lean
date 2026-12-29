module

public import CoreLean.WilsonLoop.Core.CreatedTerms
public import CoreLean.WilsonLoop.Core.AdmissibleParams

/-!
# The size of the created terms

`lem:step-r-constants` (Core, `BALABAN_CORE.tex`): for an admissible system of parameters, and terms at the scales `j` with
`n - N_s < j ≤ n` and the bounds `ϱ_j = ĝ_j^{κ₀}`, the bound of `prop:step-r-family` is at most
`C_⋆N_s²(log ĝ_n^{-2})^{p₀-q₀}ϱ_{n+1}`, hence at most `½ϱ_{n+1}` for small couplings when `q₀ > p₀ + 2`. The constants are those of
`eq:r-potentials` in Lean.

* `finerConst_le`: `1 + C(Λ, λ, T)` is at most a multiple of `N_s`.
* `createdStar`: the number `C_⋆`; `created_const_le`: the bound; `createdStar_half`: the bound `½ϱ_{n+1}`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages

/-- With `λT ≤ 1`, `T ≤ C_aρ_n`, `Λ ≤ C_Λ/ρ_j`, and `ρ_n ≤ (2N_s)^{1/2}ρ_j`. -/
theorem finerConst_le {Λ lam T M ρn ρj Ca CΛ Ns : ℝ} (hM : 0 < M) (hlam : lam = 2 ^ 22 * M) (hT : 0 ≤ T) (hlT : lam * T ≤ 1)
    (hTa : T ≤ Ca * ρn) (hρj : 0 < ρj) (hCa : 0 ≤ Ca) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ CΛ / ρj) (hCΛ : 0 ≤ CΛ)
    (hρ : ρn ≤ Real.sqrt (2 * Ns) * ρj) (hNs : 1 ≤ Ns) :
    1 + finerConst Λ lam T (M / 2) ≤ Ns * (2 ^ 94 + 2 ^ 8 * (CΛ * lam * Ca) ^ 2) := by
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hs0 : 0 ≤ Real.sqrt (2 * Ns) := Real.sqrt_nonneg _
  have h1 : (4096 * lam * T) ^ 4 ≤ 2 ^ 48 := by
    have h2 : 4096 * lam * T ≤ 4096 := by rw [mul_assoc]; linarith only [hlT]
    calc _ ≤ (4096 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ = 2 ^ 48 := by norm_num
  have h3 : Λ * T ≤ CΛ * Ca * Real.sqrt (2 * Ns) := by
    calc Λ * T ≤ CΛ / ρj * (Ca * (Real.sqrt (2 * Ns) * ρj)) :=
          mul_le_mul hΛ (hTa.trans (mul_le_mul_of_nonneg_left hρ hCa)) hT (div_nonneg hCΛ hρj.le)
      _ = CΛ * Ca * Real.sqrt (2 * Ns) := by field_simp
  have h4 : (8 * Λ * lam * T) ^ 2 ≤ 2 ^ 7 * Ns * (CΛ * lam * Ca) ^ 2 := by
    have h5 : 8 * Λ * lam * T ≤ 8 * lam * (CΛ * Ca * Real.sqrt (2 * Ns)) := by
      calc 8 * Λ * lam * T = 8 * lam * (Λ * T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc _ ≤ (8 * lam * (CΛ * Ca * Real.sqrt (2 * Ns))) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      _ = 64 * (CΛ * lam * Ca) ^ 2 * Real.sqrt (2 * Ns) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith only [hNs])]; ring
  have h6 : (lam / (M / 2)) ^ 4 = 2 ^ 92 := by
    rw [hlam, show 2 ^ 22 * M / (M / 2) = 2 ^ 23 by field_simp]; norm_num
  have h7 : (2 : ℝ) ^ 94 ≤ Ns * 2 ^ 94 := le_mul_of_one_le_left (by positivity) hNs
  unfold finerConst
  rw [h6]
  have h8 : (1 : ℝ) + 2 * (2 ^ 48 + 2 ^ 92) ≤ 2 ^ 94 := by norm_num
  linarith only [h1, h4, h7, h8]

/-- **The number `C_⋆`** of `eq:step-r-constants`. -/
def createdStar (cζ E₀ CΛ lam Ca Cb Cc f c Cα : ℝ) : ℝ :=
  2 ^ 53 * PolymerGrid.C7 * PolymerGrid.D7 * Cc * (1 + 3 * cζ) * (2 ^ 94 + 2 ^ 8 * (CΛ * lam * Ca) ^ 2) * Cb * f / (E₀ * (c * Cα))

variable {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} {S : SeqDom} {n : ℕ}

/-- The growth of the radii `ρ₂ = cα₀/f` (`lem:factor-field`(i)). -/
theorem StepNumbers.IsAdmissible.α₀_growth (h : s.IsAdmissible D C) (hγ : D.γ < 1) (hq₀ : 0 ≤ D.q₀) {j : ℕ} (hjn : j ≤ n)
    (hn : n ≤ C.k) {Ns : ℝ} (hNs : 1 ≤ Ns) (hj : ((n - j : ℕ) : ℝ) ≤ Ns) (hα : 0 ≤ s.α₀ j) :
    s.α₀ n ≤ Real.sqrt (2 * Ns) * s.α₀ j := by
  rcases hjn.eq_or_lt with rfl | hlt
  · exact le_mul_of_one_le_left hα (Real.one_le_sqrt.2 (by linarith only [hNs]))
  · have h1 := h.radius_le hγ D.Cα₀_pos.le hq₀ hlt hn
    rw [← h.α₀_eq n hn, ← h.α₀_eq j (hjn.trans hn)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hα)
    rw [Real.sqrt_mul zero_le_two, show (n : ℝ) - j = ((n - j : ℕ) : ℝ) from (Nat.cast_sub hjn).symm]
    exact mul_le_mul (by linarith only [D.β₀_le]) (Real.sqrt_le_sqrt hj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **`lem:step-r-constants`** (`eq:step-r-constants`): the number of the bound `eq:step-r-bound` is at most
`C_⋆N_s²(log ĝ_n^{-2})^{p₀-q₀}ϱ_{n+1}`. The scales `j` of the terms are those of `J`; the number `Λ` of the trivial coordinates is at most
`C_Λ/ρ_{2,j}` for one of the scales. -/
theorem created_const_le (h : s.IsAdmissible D C) (hγ : D.γ < 1) (hq₀ : 0 ≤ D.q₀) (hn : n < C.k) {f c : ℝ} (hf : 0 < f) (hc : 0 < c)
    {Ns : ℕ} (hNs : 1 ≤ Ns) {J : Finset (Fin (n + 1))} (hJ : ∀ j ∈ J, n < (j : ℕ) + Ns) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {ϱ : Fin (n + 1) → ℝ} (hϱ0 : ∀ j ∈ J, 0 ≤ ϱ j) (hϱ : ∀ j ∈ J, ϱ j ≤ s.ĝ j ^ κ₀) {m : MoveNums} {η cζ E₀ εH εV' εW Ca Cb Cc CΛ : ℝ} (hT0 : 0 ≤ m.T)
    (hT : m.T ≤ Ca * (c * (s.α₀ n / f))) (hlT : finerLam S * m.T ≤ 1) (hts : 1 / 2 * (c * (s.α₀ n / f)) ≤ m.ts) (hη0 : 0 ≤ η)
    (hη : η ≤ Cb * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀)) (hεV' : 0 < εV') (hεH0 : 0 ≤ εH) (hεH : εH / εV' ≤ Cc) (hE₀ : 0 < E₀) (hCa : 0 ≤ Ca)
    (hCΛ : 0 ≤ CΛ) (hcζ : 0 ≤ cζ) (hΛ0 : 0 ≤ m.Λ) (hΛ : J.Nonempty → ∃ j ∈ J, m.Λ ≤ CΛ / (c * (s.α₀ j / f)))
    (hεW : εW = createdConst S m η cζ (∑ j ∈ J, ϱ j) / E₀) :
    2 ^ 13 * PolymerGrid.C7 * εH * (εW / εV') ≤
      createdStar cζ E₀ CΛ (finerLam S) Ca Cb Cc f c D.Cα₀ * (Ns : ℝ) ^ 2 * logInv (s.ĝ n) ^ (D.p₀ - D.q₀) * s.ĝ (n + 1) ^ κ₀ := by
  have hgn := h.ĝ_pos n hn.le
  have hgn' := h.ĝ_pos (n + 1) hn
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = logInv (s.ĝ n) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ, logInv_eq]
    linarith only [Real.log_neg hgn ((h.ĝ_le n hn.le).trans_lt hγ)]
  have hα : ∀ j ≤ n, 0 < s.α₀ j := fun j hj => by
    have h1 := h.ĝ_pos j (hj.trans hn.le)
    rw [h.α₀_eq j (hj.trans hn.le)]
    refine mul_pos (mul_pos D.Cα₀_pos h1) (Real.rpow_pos_of_pos ?_ _)
    rw [logInv_eq]
    linarith only [Real.log_neg h1 ((h.ĝ_le j (hj.trans hn.le)).trans_lt hγ)]
  have hαn := h.α₀_eq n hn.le
  rw [← hℓ] at hη hαn ⊢
  have hC := D.Cα₀_pos
  have hC7 : 0 < PolymerGrid.C7 := div_pos (Real.exp_pos _) PolymerGrid.c7_pos
  have hD7 := PolymerGrid.D7_pos
  have hNsR : (1 : ℝ) ≤ Ns := by exact_mod_cast hNs
  have hϱ1 : 0 < s.ĝ (n + 1) ^ κ₀ := Real.rpow_pos_of_pos hgn' _
  have hts0 : 0 < 1 / 2 * (c * (s.α₀ n / f)) := mul_pos (by norm_num) (mul_pos hc (div_pos (hα n le_rfl) hf))
  have hp0 : 0 < s.ĝ n * ℓ ^ D.p₀ := mul_pos hgn (Real.rpow_pos_of_pos hℓ0 _)
  have hCb : 0 ≤ Cb := nonneg_of_mul_nonneg_left (hη0.trans hη) hp0
  have hx0 : 0 ≤ εH / εV' := div_nonneg hεH0 hεV'.le
  -- the sum of the numbers `ϱ_j`
  have hsum : ∑ j ∈ J, ϱ j ≤ Ns * s.ĝ (n + 1) ^ κ₀ := by
    have h1 : ∀ j ∈ J, ϱ j ≤ s.ĝ (n + 1) ^ κ₀ := fun j hj => (hϱ j hj).trans
      (Real.rpow_le_rpow (h.ĝ_pos _ (j.is_le.trans hn.le)).le (h.ĝ_le_of_le (j.is_le.trans (Nat.le_succ n)) hn) hκ₀)
    have h2 : #J ≤ Ns := by
      have h3 : J.image (fun j : Fin (n + 1) => (j : ℕ)) ⊆ Finset.Ioc (n - Ns) n ∪ (if n < Ns then {0} else ∅) := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        have h4 := hJ j hj
        have h5 := j.is_le
        by_cases h6 : n < Ns
        · rw [ite_eq_left h6]
          rcases Nat.eq_zero_or_pos (j : ℕ) with h7 | h7
          · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h7)
          · exact Finset.mem_union_left _ (Finset.mem_Ioc.2 ⟨by omega, h5⟩)
        · exact Finset.mem_union_left _ (Finset.mem_Ioc.2 ⟨by omega, h5⟩)
      rw [← Finset.card_image_of_injective J Fin.val_injective]
      refine (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Nat.card_Ioc]
      split_ifs with h6
      · rw [Finset.card_singleton]; omega
      · rw [Finset.card_empty]; omega
    calc ∑ j ∈ J, ϱ j ≤ ∑ _j ∈ J, s.ĝ (n + 1) ^ κ₀ := Finset.sum_le_sum h1
      _ = #J * s.ĝ (n + 1) ^ κ₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Ns * s.ĝ (n + 1) ^ κ₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hϱ1.le
  -- the quotient `η/t_*`
  have hquot : η / m.ts ≤ 2 * Cb * f / (c * D.Cα₀) * ℓ ^ (D.p₀ - D.q₀) := by
    refine (div_le_div₀ (hη0.trans hη) hη hts0 hts).trans (le_of_eq ?_)
    have h1 : ℓ ^ D.q₀ ≠ 0 := (Real.rpow_pos_of_pos hℓ0 _).ne'
    rw [hαn, Real.rpow_sub hℓ0]
    field_simp
  have hK0 : 0 ≤ (2 : ℝ) ^ 94 + 2 ^ 8 * (CΛ * finerLam S * Ca) ^ 2 := by positivity
  have hR0 : 0 ≤ 2 * Cb * f / (c * D.Cα₀) * ℓ ^ (D.p₀ - D.q₀) :=
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos hℓ0 _).le
  have hfin0 := finerConst_nonneg (Λ := m.Λ) (lam := finerLam S) (T := m.T) (c := (S.L : ℝ) ^ S.mM / 2)
  -- the product
  have key : εH / εV' * ((1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) * (η / m.ts) * ∑ j ∈ J, ϱ j) ≤
      Cc * ((Ns * (2 ^ 94 + 2 ^ 8 * (CΛ * finerLam S * Ca) ^ 2)) * (2 * Cb * f / (c * D.Cα₀) * ℓ ^ (D.p₀ - D.q₀)) *
        (Ns * s.ĝ (n + 1) ^ κ₀)) := by
    have hRHS : 0 ≤ (Ns * (2 ^ 94 + 2 ^ 8 * (CΛ * finerLam S * Ca) ^ 2)) * (2 * Cb * f / (c * D.Cα₀) * ℓ ^ (D.p₀ - D.q₀)) *
        (Ns * s.ĝ (n + 1) ^ κ₀) := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) hR0) (by positivity)
    refine (mul_le_mul_of_nonneg_left ?_ hx0).trans (mul_le_mul_of_nonneg_right hεH hRHS)
    rcases J.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty, mul_zero]; exact hRHS
    · obtain ⟨j, hj, hΛj⟩ := hΛ hne
      have h1 := finerConst_le (Λ := m.Λ) (ρn := c * (s.α₀ n / f)) (ρj := c * (s.α₀ j / f)) (Ns := Ns)
        (zero_lt_one.trans_le (one_le_M S)) (rfl : finerLam S = 2 ^ 22 * (S.L : ℝ) ^ S.mM) hT0 hlT hT
        (mul_pos hc (div_pos (hα j j.is_le) hf)) hCa hΛ0 hΛj hCΛ (by
          have h2 := h.α₀_growth hγ hq₀ j.is_le hn.le hNsR (by have := hJ j hj; exact_mod_cast (by omega : n - (j : ℕ) ≤ Ns)) (hα j j.is_le).le
          have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hc hf).le
          calc c * (s.α₀ n / f) = c / f * s.α₀ n := by ring
            _ ≤ _ := h3
            _ = _ := by ring) hNsR
      exact mul_le_mul (mul_le_mul h1 hquot (div_nonneg hη0 (hts0.trans_le hts).le) (mul_nonneg (by positivity) hK0)) hsum
        (Finset.sum_nonneg hϱ0) (mul_nonneg (mul_nonneg (by positivity) hK0) hR0)
  have hfac : 0 ≤ 2 ^ 13 * PolymerGrid.C7 * (2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ)) / E₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_left key hfac
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
  · rw [hεW]; unfold createdConst; field_simp
  · unfold createdStar; field_simp

/-- The bound `½ϱ_{n+1}`, when the couplings are small. -/
theorem createdStar_half {x ℓ ϱ Cs : ℝ} {Ns : ℕ} (hϱ : 0 ≤ ϱ) (hx : x ≤ Cs * (Ns : ℝ) ^ 2 * ℓ * ϱ) (h : 2 * Cs * (Ns : ℝ) ^ 2 * ℓ ≤ 1) :
    x ≤ 1 / 2 * ϱ :=
  hx.trans (mul_le_mul_of_nonneg_right (by linarith only [h]) hϱ)

end CoreLean.WilsonLoop

end
