module

public import CoreLean.RetainedPropagatorCorollary

@[expose] public section

/-! Common scale and separation thresholds for the nearby-data result. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages MultiscaleAverages

noncomputable section

/-- The box, base, and critical results can use one block size and one
separation. Increasing these thresholds preserves the propagator coefficients. -/
theorem retained_nearby_common_parameters {L : ℕ} (hL : 1 < (L : ℝ))
    (P : RetainedPropagatorCorollaryParameters L) (mBox R₁ : ℕ) (hR : 21 * L ≤ R₁) :
    ∃ Q : RetainedPropagatorCorollaryParameters L, mBox ≤ Q.size.m₁ ∧ Q.size.R_sf = R₁ := by
  let S := P.size
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((R₁ : ℝ) * (L : ℝ)^S.m_sf) hL
  let e := max S.m₀ n
  let m := max S.m₁ mBox
  let Mstar := (L : ℝ)^m
  have he₀ : e - S.m₀ + S.m₀ = e := Nat.sub_add_cancel (le_max_left _ _)
  have hpow : (L : ℝ) * (L : ℝ) ^ (e - S.m₀) * (L : ℝ)^S.m₀ = (L : ℝ)^(e + 1) := by
    rw [mul_assoc, ← pow_add, he₀, pow_succ']
  have hM : S.Mstar ≤ Mstar :=
    ((le_max_left _ _).trans S.m₁_least.1).trans (pow_le_pow_right₀ hL.le (le_max_left _ _))
  have hE : (R₁ : ℝ) * (L : ℝ)^S.m_sf ≤ (L : ℝ)^e := (hn.le.trans (pow_le_pow_right₀ hL.le (le_max_right _ _)))
  have hRleast : IsLeast {r : ℕ | (L : ℝ)^e ≤ (L : ℝ)^r * (L : ℝ)^S.m₀} (e - S.m₀) := by
    constructor
    · change (L : ℝ)^e ≤ (L : ℝ)^(e - S.m₀) * (L : ℝ)^S.m₀
      rw [← pow_add, he₀]
    · intro n hn
      change (L : ℝ)^e ≤ (L : ℝ)^n * (L : ℝ)^S.m₀ at hn
      rw [← pow_add] at hn
      have he := (pow_le_pow_iff_right₀ hL).1 hn
      omega
  have hmLeast : IsLeastPropagatorExponent L
      (max Mstar ((L : ℝ) * (L : ℝ)^(e - S.m₀) * (L : ℝ)^S.m₀)) (max m (e + 1)) := by
    change IsLeast {n : ℕ | max Mstar
      ((L : ℝ) * (L : ℝ)^(e - S.m₀) * (L : ℝ)^S.m₀) ≤ (L : ℝ)^n} (max m (e + 1))
    rw [hpow]
    constructor
    · exact max_le (pow_le_pow_right₀ hL.le (le_max_left _ _)) (pow_le_pow_right₀ hL.le (le_max_right _ _))
    · intro n hn
      change max Mstar ((L : ℝ)^(e + 1)) ≤ (L : ℝ)^n at hn
      exact max_le ((pow_le_pow_iff_right₀ hL).1 ((le_max_left _ _).trans hn))
        ((pow_le_pow_iff_right₀ hL).1 ((le_max_right _ _).trans hn))
  let newSizes : RetainedPropagatorCorollarySizes L :=
    { S with
      R_sf := R₁
      R_sf_ge := hR
      ρ₀star := (L : ℝ)^e
      ρ₀star_ge := hE
      Mstar := Mstar
      r₀ := e - S.m₀
      r₀_least := hRleast
      m₁ := max m (e + 1)
      m₁_least := hmLeast }
  let Q : RetainedPropagatorCorollaryParameters L :=
    { P with size := newSizes, Mstar_ge := P.Mstar_ge.trans hM }
  exact ⟨Q, (le_max_right _ _).trans (le_max_left _ _), rfl⟩

theorem nearby_level_size (S : SeqDom) (hm : 2 ≤ S.mM)
    (hWalk : 10 * S.L ^ S.mM < S.L ^ S.mT) (j : ℕ) :
    4 * hS S + 4 ≤ nn (hS S) S.mT S.k j := by
  have hmT : 2 ≤ S.mT := by
    by_contra! hass
    have hpow := Nat.pow_le_pow_right S.Lpos (show S.mT ≤ S.mM by omega)
    omega
  have hExp : 2 ≤ S.mT + (S.k - j) := by omega
  have hPow := Nat.pow_le_pow_right S.Lpos hExp
  have hL := L_eq S
  have h3 := S.three_le_L
  rw [nn, ← L_eq]
  nlinarith only [hL, h3, hPow]


end

end CoreLean.WalkLocal