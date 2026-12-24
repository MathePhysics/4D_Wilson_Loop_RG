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
  `locCondition_of_le`. -/

open Real

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- `κ_l = 2^{15}`. -/
def kappaL : ℝ := 2 ^ 15

namespace BlockSizeData

variable (D : BlockSizeData)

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
