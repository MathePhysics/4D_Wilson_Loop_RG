module

public import CoreLean.WilsonLoop.Core.PlainOperationSmall

/-!
# The margins of the comparison disc at the collection radii

Core, `lem:kept-pieces`, the choice of `Z` and `eq:kept-pieces-age`.
The move at the scale of the relic uses the factor `4⁻¹ ^ (n - m)` from
the age. For the rotation and boundary field we keep a quarter of
the spatial exponential to compare with their smaller radii.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- One disc for the field, the anchor and the boundary readings.
Here `A` bounds the prefactors of their decays, including the constants
of the boundary row estimate. The extra factor two in the distance
condition puts the evaluation point strictly inside the disc. -/
theorem StepFrame.plainDiscMargins (Φ : StepFrame C G)
    {θ A : ℝ} (hθ : 0 < θ) (hθa : 16 * θ ≤ C.anchorConst) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m : ℕ}, m < n →
    ∀ {β δ d : ℝ}, (1 + β) ^ 2 ≤ 2 → 0 ≤ δ → 4 ≤ 27 * δ * C.M → 0 ≤ d →
    let ρ := Φ.c.collection.ρ₂
    (∀ i < n, ρ n ≤ (1 + β) * Real.sqrt ↑(n - i) * ρ i) →
    θ * ρ m ≤ Φ.θmv m →
    27 * C.M * (↑(n - m) - (2 : ℝ)) ≤ d →
    2 * K * Real.exp (-(δ * d / 2)) ≤ ρ n →
    let Z := ρ n * Real.exp (δ * d / 2) / K
    let ts := θ * ρ m * 4⁻¹ ^ (n - m) / 4
    let b := A * Real.exp (-(δ * d))
    1 < Z ∧ 0 < ts ∧ 8 * (ts * (1 / 2)) ≤ Φ.θmv m * 4⁻¹ ^ (n - m) ∧
    Z * b ≤ ts / 2 * (1 / 2) ∧ Z * b ≤ C.anchorConst * ρ m / 256 ∧
    ∀ i ≤ m, 27 * C.M * (↑(n - i) - (2 : ℝ)) ≤ d →
      ∀ T : ℝ, Real.exp (-(δ * d / 4)) * ρ i ≤ T →
      Z * b ≤ T * 2⁻¹ ^ (m - i) / 6144 := by
  let K := max (128 * Real.exp 2 * A / θ) (1 + 6144 * (4 * Real.exp 1) * A)
  have hK₁ : 1 + 6144 * (4 * Real.exp 1) * A ≤ K := le_max_right _ _
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hK₁
  have hK₂ : 128 * Real.exp 2 * A ≤ K * θ := (div_le_iff₀ hθ).1 (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro n m hm β δ d hβ hδ hM hd₀ ρ hg hmv hd hroom Z ts b
  have hρ (i) : 0 < ρ i := Φ.c.collection.ρ₂_pos i
  have hZ : 1 < Z := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hroom
    exact (lt_div_iff₀ hK).2 (by linarith only [hroom, hK])
  have he := kept_move_radius (a := n - m) (by omega) hβ (hρ n).le (hρ m)
    (hg m hm) hδ hM hd hd₀ (c := 1) one_pos hθ hA hK hK₂
  simp only [one_mul] at he
  have hzb : Z * b ≤ ts / 2 * (1 / 2) := he.2.2
  refine ⟨hZ, he.1, he.2.1.trans (mul_le_mul_of_nonneg_right hmv (by positivity)), hzb,
    hzb.trans ?_, ?_⟩
  · have ht : (4⁻¹ : ℝ) ^ (n - m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ht' := mul_le_of_le_one_right (mul_nonneg hθ.le (hρ m).le) ht
    unfold ts
    linarith only [ht', mul_le_mul_of_nonneg_right hθa (hρ m).le]
  intro i hi hdi T hT
  have hage := anchorReaction_age (a := n - i) (by omega) hβ (hρ i).le (hg i (hi.trans_lt hm))
  have hd' : ↑(n - i) - (2 : ℝ) ≤ δ * d / 4 := by
    rcases le_total (↑(n - i) : ℝ) 2 with h | h
    · linarith only [h, mul_nonneg hδ hd₀]
    · linarith only [mul_le_mul_of_nonneg_left hdi hδ,
        mul_le_mul_of_nonneg_right hM (sub_nonneg.2 h)]
  have hw : Real.exp (-(δ * d / 4)) ≤ Real.exp 1 * Real.exp (-(↑(n - i) - 1 : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hd']
  have hw' : Real.exp (-(δ * d / 4)) * ρ n ≤
      4 * Real.exp 1 * 2⁻¹ ^ (m - i) * ρ i := by
    have hpow : (2⁻¹ : ℝ) ^ (n - i) ≤ 2⁻¹ ^ (m - i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hm.le i)
    refine (mul_le_mul_of_nonneg_right hw (hρ n).le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hage (Real.exp_pos _).le).trans ?_
    have ht := mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos 1).le (hρ i).le)
    linarith only [ht]
  have hexp : Real.exp (δ * d / 2) * Real.exp (-(δ * d)) =
      Real.exp (-(δ * d / 4)) * Real.exp (-(δ * d / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hT₀ := (mul_nonneg (Real.exp_pos _).le (hρ i).le).trans hT
  calc Z * b = Real.exp (-(δ * d / 4)) * (Real.exp (-(δ * d / 4)) * ρ n) * A / K := by
        unfold Z b
        rw [← mul_assoc (Real.exp (-(δ * d / 4))) (Real.exp (-(δ * d / 4))) (ρ n), ← hexp]
        ring
    _ ≤ Real.exp (-(δ * d / 4)) * (4 * Real.exp 1 * 2⁻¹ ^ (m - i) * ρ i) * A / K := by
        gcongr
    _ = Real.exp (-(δ * d / 4)) * ρ i * 2⁻¹ ^ (m - i) * (4 * Real.exp 1 * A / K) := by ring
    _ ≤ T * 2⁻¹ ^ (m - i) * (1 / 6144) := by
        have hk : 4 * Real.exp 1 * A / K ≤ 1 / 6144 :=
          (div_le_iff₀ hK).2 (by linarith only [hK₁])
        exact mul_le_mul (mul_le_mul_of_nonneg_right hT (by positivity)) hk
          (by positivity) (by positivity)
    _ = _ := by ring

end CoreLean.WilsonLoop

end
