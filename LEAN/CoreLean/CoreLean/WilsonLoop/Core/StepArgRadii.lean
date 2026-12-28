module

public import CoreLean.WilsonLoop.Core.StepArgNums

@[expose] public section

/-!
# The common choice of the radii of a new term

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density` ("The conditions which hold for small `γ`"): the radii of the arguments of a new term are multiples of
`A = α_{0,n+1} + α_{1,n+1}`, `t₀ = k₁A`, `ν₁ = A`, `γ₀ = k₃A`, with the room `ε = A`, and the bound of the rotations is that of the radius of the scale `n + 1`. All the numbers of a step refer to
this choice.

* `StepNumbers.IsAdmissible.turnRadius_le`: the radii of rotation of two consecutive scales.
* `exists_gamma_stepRadii`: **the choice, with its properties for small `γ`.**
-/

open Finset Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The radii of rotation of the scales `n` and `n + 1`** differ at most by the factor `5/4`: `g_l/ε_l` is `(A₀ log^{p₀})^{-1}` up to the factor `(3/2)^{1/2}`. -/
theorem StepNumbers.IsAdmissible.turnRadius_le {D : ThresholdData} {s : StepNumbers} {C : CubeSystem} (hs : s.IsAdmissible D C) (hp₀ : 0 ≤ D.p₀) (hγ : D.γ < 1) {cθ : ℝ} (hcθ : 0 ≤ cθ) {n : ℕ}
    (hn : n < C.k) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n + 1) : s.turnRadius C.k cθ m ≤ 5 / 4 * s.turnRadius C.k cθ (n + 1) := by
  have hA₀ := D.A₀_pos
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hln : l ≤ n := Nat.le_of_succ_le_succ hm
  have hl : l ≤ C.k := hln.trans hn.le
  have hmono : ∀ j ≤ n, l ≤ j → s.ĝ l ≤ s.ĝ j := fun j hj hlj => by
    induction j, hlj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hs.ĝ_mono j ((Nat.lt_of_succ_le hj).trans hn))
  have hx := hs.ĝ_pos l hl
  have hy := hs.ĝ_pos n hn.le
  have hlog : 0 < logInv (s.ĝ n) := by
    have h1 := Real.log_neg hy ((hs.ĝ_le n hn.le).trans_lt hγ)
    rw [logInv_eq]
    linarith only [h1]
  have hY0 : 0 < logInv (s.ĝ n) ^ D.p₀ := Real.rpow_pos_of_pos hlog _
  have hY : logInv (s.ĝ n) ^ D.p₀ ≤ logInv (s.ĝ l) ^ D.p₀ := Real.rpow_le_rpow hlog.le (logInv_anti hx (hmono n le_rfl hln)) hp₀
  have h5 : Real.sqrt (3 / 2) ≤ 5 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h6 : s.g l ≤ 5 / 4 * s.ĝ l := (hs.g_le_ĝ l hl).trans (mul_le_mul_of_nonneg_right h5 hx.le)
  have h7 := hs.ĝ_le_g n hn.le
  unfold StepNumbers.turnRadius
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, min_eq_left hl, min_eq_left hn.le, hs.ε_eq l hl, hs.ε_eq n hn.le]
  obtain ⟨Y, hYe⟩ : ∃ Y, Y = logInv (s.ĝ n) ^ D.p₀ := ⟨_, rfl⟩
  obtain ⟨Z, hZe⟩ : ∃ Z, Z = logInv (s.ĝ l) ^ D.p₀ := ⟨_, rfl⟩
  rw [← hYe, ← hZe] at hY
  rw [← hYe] at hY0
  rw [← hYe, ← hZe]
  have hZ0 : 0 < Z := hY0.trans_le hY
  have k1 : cθ * s.g l / (D.A₀ * s.ĝ l * Z) ≤ cθ * (5 / 4) / (D.A₀ * Y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 := mul_le_mul (mul_le_mul_of_nonneg_left h6 hcθ) (mul_le_mul_of_nonneg_left hY hA₀.le) (by positivity) (by positivity)
    exact e1.trans (le_of_eq (by ring))
  have k2 : cθ * (5 / 4) / (D.A₀ * Y) ≤ 5 / 4 * (cθ * s.g n / (D.A₀ * s.ĝ n * Y)) := by
    refine le_of_le_of_eq (b := 5 / 4 * (cθ * s.g n) / (D.A₀ * s.ĝ n * Y)) ?_ (mul_div_assoc _ _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 5 / 4 * cθ * (D.A₀ * Y))
    exact (le_of_eq (by ring)).trans (e1.trans (le_of_eq (by ring)))
  exact k1.trans k2

/-- **The common choice of the radii of a new term**, for small `γ`: `t₀ = k₁A`, `ν₁ = A`, `γ₀ = k₃A` with `A = α_{0,n+1} + α_{1,n+1}`, the bound `θ = (5/4)θ_{n+1}` of the rotations and the larger
bound `θ' = 2θ_{n+1}`. The backgrounds are regular with the numbers `C_τ ε_l`, and the pairs have the radii `α_{0,l}/f`, `α_{1,l}/f`. All the radii are at most `c`, also after multiplication with the
radius `(ϑ_n/g_n)² + C_s` of the parameters of the walks. -/
theorem exists_gamma_stepRadii (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) (hpq : D.p₀ ≤ D.q₀) {f CJ Cτ k₁ k₃ Cs c cθ ch τr : ℝ} (hf : 1 ≤ f) (hCJ : 1 ≤ CJ) (hCτ : 0 ≤ Cτ)
    (hk₁ : 0 < k₁) (hCk : Cτ * (D.A₀ / D.Cα₀) ≤ k₁) (hk₃ : k₁ + 1 ≤ k₃) (hCs : 0 ≤ Cs) (hc : 0 < c) (hcθ : 0 < cθ) (hch : 0 < ch) (hτr : 0 < τr) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → 4 ≤ C.L →
      ∀ {n : ℕ}, n < C.k → ∀ {A t₀ ν₁ γ₀ θ θ' : ℝ}, A = s.α₀ (n + 1) + s.α₁ (n + 1) → t₀ = k₁ * A → ν₁ = A → γ₀ = k₃ * A → θ = 5 / 4 * s.turnRadius C.k cθ (n + 1) →
        θ' = s.turnRadius C.k (2 * cθ) (n + 1) →
        (0 < t₀ ∧ 0 < ν₁ ∧ t₀ ≤ γ₀) ∧ (0 ≤ θ ∧ θ < θ' ∧ ∀ m, 1 ≤ m → m ≤ n + 1 → s.turnRadius C.k cθ m ≤ θ) ∧
        (∀ l ≤ n + 1, 0 < s.α₀ l ∧ 0 < s.α₁ l ∧ Cτ * s.ε l ≤ t₀ ∧ s.α₁ l / f ≤ ν₁ ∧ s.α₀ l / f / CJ ≤ γ₀) ∧
        t₀ + (2 * ν₁ + ν₁) + (γ₀ + ν₁) ≤ c ∧ (1 + ((s.ϑ n / s.g n) ^ 2 + Cs)) * (t₀ + (2 * ν₁ + ν₁) + (γ₀ + ν₁)) ≤ c ∧
        (∀ i, 0 < s.turnRadius C.k cθ i ∧ s.turnRadius C.k cθ i ≤ τr ∧ 0 < s.bdFieldRadius C.k ch i ∧ s.bdFieldRadius C.k ch i ≤ τr) := by
  have hk₃0 : 0 < k₃ := by linarith only [hk₁, hk₃]
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_args D hp₀ hq₁ hpq (k₁ := k₁) (k₂ := 4) (k₃ := k₃) hk₁ (by norm_num) hk₃0 hCs hc
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_turn D hp₀ (hp₀.le.trans hpq) (cR := 1) (C₁ := 0) (C₂ := 0) (C₃ := 0) hcθ hch one_pos le_rfl le_rfl le_rfl hτr
  refine ⟨min γ₁ γ₂, lt_min g1 g2, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs hL {n} hn {A t₀ ν₁ γ₀ θ θ'} hA ht hν hγ₀ hθ hθ' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hn hA
  obtain ⟨h7, -⟩ := H₂ γ hγ (hγ5.trans (min_le_right _ _)) hs hL
  have hA0 : 0 < A := by linarith only [h2]
  have hu := (h7 (n + 1)).1
  have e2 : s.turnRadius C.k (2 * cθ) (n + 1) = 2 * s.turnRadius C.k cθ (n + 1) := by unfold StepNumbers.turnRadius; ring
  have e3 : t₀ + (2 * ν₁ + ν₁) + (γ₀ + ν₁) = k₁ * A + 4 * A + k₃ * A := by rw [ht, hν, hγ₀]; ring
  refine ⟨⟨ht ▸ h1, hν ▸ hA0, ?_⟩, ⟨?_, ?_, fun m hm1 hm => ?_⟩, fun l hl => ?_, e3 ▸ h5, e3 ▸ h6, h7⟩
  · rw [ht, hγ₀]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk₃]) hA0.le
  · rw [hθ]; linarith only [hu]
  · rw [hθ, hθ', e2]; linarith only [hu]
  · rw [hθ]
    exact hs.turnRadius_le hp₀.le (hγ5.trans_lt ((min_le_left _ _).trans_lt g1')) hcθ.le hn hm1 hm
  · obtain ⟨a0, a1, a2, a3⟩ := h4 l hl
    have hf0 : 0 < f := one_pos.trans_le hf
    refine ⟨a0, a1, ?_, ?_, ?_⟩
    · rw [ht]
      exact (mul_le_mul_of_nonneg_left a3 hCτ).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hCk hA0.le))
    · rw [hν]
      exact (div_le_self a1.le hf).trans (by linarith only [a0, a2])
    · rw [hγ₀]
      have b1 : s.α₀ l / f / CJ ≤ A := (div_le_self (by positivity) hCJ).trans ((div_le_self a0.le hf).trans (by linarith only [a1, a2]))
      exact b1.trans (le_mul_of_one_le_left hA0.le (by linarith only [hk₁, hk₃]))

end CoreLean.WilsonLoop

end
