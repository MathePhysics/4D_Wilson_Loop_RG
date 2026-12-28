module

public import CoreLean.RetainedBlockSize

@[expose] public section

/-! # The block size `M(κ, 𝗆)` of `prop:localised-action`

BALABAN_CORE.tex, `prop:localised-action`: "for every `κ ≥ κ_l` and every `𝗆 ∈ (0, a₆]` there are numbers `C₁₀(κ, 𝗆)`
and `M(κ, 𝗆)`, the latter being the least power of `L` which is at least the number `M_*(2^{10}κ)` of
Definition `def:block-size` and satisfies `C₂₀e^{-½δ₆M} ≤ 𝗆`", with `κ_l = 2^{15}`.

Both conditions are lower bounds on `M` (`LocCondition.mono`), so `M(κ, 𝗆)` exists for `𝗆 > 0`, `δ₆ > 0`
(`exists_locCondition`), and every power `M ≥ M(κ, 𝗆)` of `L` satisfies them (`locCondition_of_le`).
* `kappaL`, `LocCondition`, `exists_locCondition`, `mLoc`, `Mloc`, `Mloc_condition`, `Mloc_le`,
  `locCondition_of_le`.
* `exists_linear_pow_mul_exp`, `exists_pow_between`, `exists_Mstar_linear`: the bound `M_*(κ₁) ≤ CL(1 + κ₁)`. -/

open Real

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- `κ_l = 2^{15}`. -/
def kappaL : ℝ := 2 ^ 15

/-- **A lower bound of `M` which is linear in `s`** makes `AM^pe^{-aM}` smaller than `e^{-s}`: half the exponential rate absorbs the power. -/
theorem exists_linear_pow_mul_exp (p : ℕ) {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ M : ℝ, C * (1 + s) ≤ M → A * (M ^ p * Real.exp (-a * M)) ≤ Real.exp (-s) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |A| * ((2 / a) ^ p * (Nat.factorial p : ℝ)) + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact le_add_of_nonneg_left (by positivity)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB1
  refine ⟨max 1 (2 / a * (1 + Real.log B)), le_max_left _ _, fun s hs M hM => ?_⟩
  have h1 : 2 / a * (1 + Real.log B) * (1 + s) ≤ M := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hs])).trans hM
  have hM0 : 0 ≤ M := le_trans (by positivity) h1
  have hx : 0 ≤ a / 2 * M := by positivity
  -- the exponent
  have h2 : Real.log B + s ≤ a / 2 * M := by
    have h3 := mul_le_mul_of_nonneg_left h1 (half_pos ha).le
    have h4 : a / 2 * (2 / a * (1 + Real.log B) * (1 + s)) = (1 + Real.log B) * (1 + s) := by field_simp
    have h5 : 0 ≤ Real.log B * s := mul_nonneg hlog hs
    linarith only [h3, h4, h5]
  -- the power
  have h6 : M ^ p ≤ (2 / a) ^ p * (Nat.factorial p : ℝ) * Real.exp (a / 2 * M) := by
    have h7 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial p : ℝ))).1 (Real.pow_div_factorial_le_exp (a / 2 * M) hx p)
    calc M ^ p = (2 / a) ^ p * (a / 2 * M) ^ p := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ (2 / a) ^ p * (Real.exp (a / 2 * M) * (Nat.factorial p : ℝ)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring
  calc A * (M ^ p * Real.exp (-a * M)) ≤ |A| * (M ^ p * Real.exp (-a * M)) := mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    _ ≤ |A| * ((2 / a) ^ p * (Nat.factorial p : ℝ) * Real.exp (a / 2 * M) * Real.exp (-a * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le) (abs_nonneg A)
    _ = |A| * ((2 / a) ^ p * (Nat.factorial p : ℝ)) * Real.exp (-(a / 2 * M)) := by
        rw [show -(a / 2 * M) = a / 2 * M + -a * M by ring, Real.exp_add]; ring
    _ ≤ B * Real.exp (-(a / 2 * M)) := mul_le_mul_of_nonneg_right (by rw [hB]; exact le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
    _ = Real.exp (Real.log B + -(a / 2 * M)) := by rw [Real.exp_add, Real.exp_log hB0]
    _ ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith only [h2])

/-- **Rounding up to a power of `L`** costs a factor `L`. -/
theorem exists_pow_between {L : ℕ} (hL : 1 < L) {T : ℝ} (hT : 1 ≤ T) : ∃ m : ℕ, T ≤ (L : ℝ) ^ m ∧ (L : ℝ) ^ m ≤ L * T := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hT (by exact_mod_cast hL : (1 : ℝ) < L)
  exact ⟨n + 1, h2.le, by rw [pow_succ']; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)⟩

namespace BlockSizeData

variable (D : BlockSizeData)

/-- **The block size `M_*(κ₁)` is at most linear in `κ₁`**: every power of `L` above `C(1 + κ₁)` is at least `M_*(κ₁)`. -/
theorem exists_Mstar_linear :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ₁ : ℝ, 0 ≤ κ₁ → ∀ m : ℕ, C * (1 + κ₁) ≤ (D.L : ℝ) ^ m → (D.Mstar κ₁ : ℝ) ≤ (D.L : ℝ) ^ m := by
  have hδ := D.rates.δM_pos
  obtain ⟨C, hC1, hA, hB, hE, hF⟩ : ∃ C : ℝ, 1 ≤ C ∧ max ((20 + 2 * D.RW) * D.L) D.R₁ * D.Mw ≤ C ∧ (D.L : ℝ) ^ 2 * D.Mc ≤ C ∧
      blockR1 D.L (1 / 4) D.rates.δM / 27 ≤ C ∧ max (2 ^ 14) (16 * Real.log D.L) / D.rates.δM ≤ C :=
    ⟨max 1 (max (max ((20 + 2 * D.RW) * D.L) D.R₁ * D.Mw) (max ((D.L : ℝ) ^ 2 * D.Mc) (max (blockR1 D.L (1 / 4) D.rates.δM / 27)
      (max (2 ^ 14) (16 * Real.log D.L) / D.rates.δM)))), by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨C, hC1, fun κ₁ hκ m hm => ?_⟩
  have h1 : C ≤ C * (1 + κ₁) := le_mul_of_one_le_right (zero_le_one.trans hC1) (by linarith only [hκ])
  have h2 : D.threshold κ₁ ≤ (D.L : ℝ) ^ m := by
    refine max_le ((hA.trans h1).trans hm) (max_le ((hB.trans h1).trans hm) (max_le ((hE.trans h1).trans hm) (le_trans ?_ hm)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hF (by linarith only [hκ]))
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (max_le ?_ ?_) hδ.le
    · exact mul_le_mul (le_max_left _ _) (by linarith only) hκ (le_trans (by norm_num) (le_max_left _ _))
    · exact (le_max_right _ _).trans (le_mul_of_one_le_right (le_trans (by norm_num) (le_max_left _ _)) (by linarith only [hκ]))
  exact_mod_cast D.Mstar_le (D.condition_of_threshold_le h2)

/-- The two conditions on `M(κ, mm)`: `M ≥ M_*(2^{10}κ)` and `C₂₀e^{-½δ₆M} ≤ mm`. -/
def LocCondition (C₂₀ δ₆ κ mm M : ℝ) : Prop :=
  (D.Mstar (2 ^ 10 * κ) : ℝ) ≤ M ∧ C₂₀ * Real.exp (-(δ₆ / 2) * M) ≤ mm

/-- **Both conditions are lower bounds on `M`.** -/
theorem LocCondition.mono {C₂₀ δ₆ κ mm M M' : ℝ} (hδ : 0 ≤ δ₆) (hC : 0 ≤ C₂₀)
    (h : D.LocCondition C₂₀ δ₆ κ mm M) (hM : M ≤ M') : D.LocCondition C₂₀ δ₆ κ mm M' := by
  refine ⟨h.1.trans hM, le_trans ?_ h.2⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have : δ₆ / 2 * M ≤ δ₆ / 2 * M' := mul_le_mul_of_nonneg_left hM (by linarith)
  linarith

/-- **A power of `L` with both conditions exists** for `mm > 0` and `δ₆ > 0`. -/
theorem exists_locCondition {C₂₀ δ₆ κ mm : ℝ} (hδ : 0 < δ₆) (hmm : 0 < mm) :
    ∃ m : ℕ, D.LocCondition C₂₀ δ₆ κ mm ((D.L : ℝ) ^ m) := by
  have hL : (1 : ℝ) < D.L := by exact_mod_cast (show 1 < D.L by have := D.three_le_L; omega)
  -- a threshold above which `C₂₀e^{-½δ₆M} ≤ mm`: `M ≥ 2|log(mm/(|C₂₀| + 1))|/δ₆`
  set C := |C₂₀| + 1 with hCdef
  have hC : 0 < C := by positivity
  set T : ℝ := max (D.Mstar (2 ^ 10 * κ) : ℝ) (2 * |Real.log (mm / C)| / δ₆) with hT
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt T hL
  refine ⟨m, (le_max_left _ _).trans hm.le, ?_⟩
  have h2 : 2 * |Real.log (mm / C)| / δ₆ ≤ (D.L : ℝ) ^ m := (le_max_right _ _).trans hm.le
  have h3 : |Real.log (mm / C)| ≤ δ₆ / 2 * (D.L : ℝ) ^ m := by
    rw [div_le_iff₀ hδ] at h2
    linarith
  have h4 : -(δ₆ / 2) * (D.L : ℝ) ^ m ≤ Real.log (mm / C) := by
    have := neg_abs_le (Real.log (mm / C))
    linarith
  have h5 : Real.exp (-(δ₆ / 2) * (D.L : ℝ) ^ m) ≤ mm / C := by
    calc Real.exp (-(δ₆ / 2) * (D.L : ℝ) ^ m) ≤ Real.exp (Real.log (mm / C)) := Real.exp_le_exp.2 h4
      _ = mm / C := Real.exp_log (div_pos hmm hC)
  have h6 : C₂₀ ≤ C := by have := le_abs_self C₂₀; linarith
  calc C₂₀ * Real.exp (-(δ₆ / 2) * (D.L : ℝ) ^ m) ≤ C * Real.exp (-(δ₆ / 2) * (D.L : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ ≤ C * (mm / C) := mul_le_mul_of_nonneg_left h5 hC.le
    _ = mm := by field_simp

open Classical in
/-- The exponent of `M(κ, mm)` (`0` if the conditions cannot hold). -/
def mLoc (C₂₀ δ₆ κ mm : ℝ) : ℕ :=
  if h : ∃ m : ℕ, D.LocCondition C₂₀ δ₆ κ mm ((D.L : ℝ) ^ m) then Nat.find h else 0

/-- **`M(κ, mm)`**, the least power of `L` with both conditions. -/
def Mloc (C₂₀ δ₆ κ mm : ℝ) : ℕ := D.L ^ D.mLoc C₂₀ δ₆ κ mm

theorem Mloc_condition {C₂₀ δ₆ κ mm : ℝ} (hδ : 0 < δ₆) (hmm : 0 < mm) :
    D.LocCondition C₂₀ δ₆ κ mm (D.Mloc C₂₀ δ₆ κ mm) := by
  classical
  have h := D.exists_locCondition (C₂₀ := C₂₀) (κ := κ) hδ hmm
  unfold Mloc mLoc
  rw [dif_pos h]
  push_cast
  exact Nat.find_spec h

/-- `M(κ, mm)` is the least power of `L` with both conditions. -/
theorem Mloc_le {C₂₀ δ₆ κ mm : ℝ} {m : ℕ} (h : D.LocCondition C₂₀ δ₆ κ mm ((D.L : ℝ) ^ m)) :
    D.Mloc C₂₀ δ₆ κ mm ≤ D.L ^ m := by
  classical
  have he : ∃ m : ℕ, D.LocCondition C₂₀ δ₆ κ mm ((D.L : ℝ) ^ m) := ⟨m, h⟩
  unfold Mloc mLoc
  rw [dif_pos he]
  exact Nat.pow_le_pow_right (by have := D.three_le_L; omega) (Nat.find_min' _ h)

/-- **Every `M ≥ M(κ, mm)` satisfies both conditions**; in particular `M ≥ M_*(2^{10}κ)`, so that `M` is a block size
of `def:block-size` with `κ₁ = 2^{10}κ` when it is a power of `L`. -/
theorem locCondition_of_le {C₂₀ δ₆ κ mm M : ℝ} (hδ : 0 < δ₆) (hmm : 0 < mm) (hC : 0 ≤ C₂₀)
    (hM : (D.Mloc C₂₀ δ₆ κ mm : ℝ) ≤ M) : D.LocCondition C₂₀ δ₆ κ mm M :=
  (D.Mloc_condition hδ hmm).mono D hδ.le hC hM

/-- A power `M ≥ M(κ, mm)` of `L` is a block size of `def:block-size` for `κ₁ = 2^{10}κ`. -/
theorem isBlockSize_of_Mloc_le {C₂₀ δ₆ κ mm : ℝ} (hδ : 0 < δ₆) (hmm : 0 < mm) (hC : 0 ≤ C₂₀) {M : ℕ}
    (hpow : ∃ m : ℕ, M = D.L ^ m) (hM : D.Mloc C₂₀ δ₆ κ mm ≤ M) : D.IsBlockSize (2 ^ 10 * κ) M := by
  refine ⟨hpow, ?_⟩
  have h := (D.locCondition_of_le (κ := κ) hδ hmm hC (M := (M : ℝ)) (by exact_mod_cast hM)).1
  exact_mod_cast h

end BlockSizeData

end RetainedSmallField
end CoreLean
