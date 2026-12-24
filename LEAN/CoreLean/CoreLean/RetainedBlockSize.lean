module

public import CoreLean.SummationBound

@[expose] public section

/-!
# The block size of Section 10 (`def:block-size`)

`def:block-size` of BALABAN_CORE.tex (`caba3218c234`, line 7291) fixes one block size `M`, a power of `L` with
`M ≥ M_*(κ₁)`, where `M_*(κ₁)` is the least power of `L` with the four conditions `eq:block-size`.

The rate `δ_M` is the smallest of `2^{-35}δ₀`, `δ₂`, `δ₆`, `δ_ac` and `2^{-20}δ` for
`δ ∈ {δ_D, θ_Γ, δ_U, θ_U, δ_I, δ₅}`. These are the rates of `thm:propagators`, `thm:background-field`,
`prop:near-derivatives`, `lem:action-coefficient`, `lem:perturbed-block-inverse`, `lem:block-inverse-walks`,
`lem:unit-form-walks`, `lem:unit-inverse-walks`, `lem:unit-second-entry`, and `prop:parameter-field`. Most of
these results are in Section 10 or later and are not yet formalised. **All of them therefore enter as
parameters** (`BlockSizeRates`). By the manuscript each depends on `L` and `G` only and not on `M`. The
numbers `R_W`, `R₁`, `M_w`, `M_c` of the first two conditions also enter as parameters (`BlockSizeData`),
with the same dependence. The number `r₁(α, δ) = max{1, (16 log L + 4)/(αδ)}` is that of `lem:summation`
(`Summation.ContSeq.r1`, see `blockR1_eq_r1`).

Proved:
* `exists_blockSize_condition`: a power of `L` satisfying `eq:block-size` exists, so `M_*(κ₁)` is defined.
* `blockSize_condition`: every power `M ≥ M_*(κ₁)` of `L` satisfies `eq:block-size`, since every condition
  is a lower bound on `M`.
* `blockSize_consequences`: the conditions of the paragraph after the definition. For a rate `δ ≥ δ_M` and
  `α ≥ 1/4` these are `27M ≥ r₁(α, δ)`, `27δM ≥ 16 log L`, `δM ≥ 2^{14}κ₁`, `δ(M - 2) ≥ 4 log L` and `δM ≥ 1`.
-/

open Real

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- The number `r₁(α, δ) = max{1, (16 log L + 4)/(αδ)}` of `lem:summation`. -/
def blockR1 (L : ℕ) (α δ : ℝ) : ℝ := max 1 ((16 * Real.log L + 4) / (α * δ))

/-- `blockR1` is the number `r₁` of `lem:summation` (`Summation.ContSeq.r1`) for every sequence with this `L`. -/
theorem blockR1_eq_r1 {p : ℝ} [Fact (0 < p)] (C : Summation.ContSeq p) (α δ : ℝ) :
    blockR1 C.L α δ = C.r1 α δ := rfl

/-- `r₁(α, δ)` decreases in `α` and in `δ` (for `α, δ > 0` and `L ≥ 1`). -/
theorem blockR1_anti {L : ℕ} (hL : 1 ≤ L) {α α' δ δ' : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hαα' : α ≤ α') (hδδ' : δ ≤ δ') : blockR1 L α' δ' ≤ blockR1 L α δ := by
  unfold blockR1
  refine max_le_max le_rfl ?_
  have hlog : 0 ≤ 16 * Real.log L + 4 := by
    have : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
    linarith
  exact div_le_div_of_nonneg_left hlog (mul_pos hα hδ) (mul_le_mul hαα' hδδ' hδ.le (hα.le.trans hαα'))

/-- The rates entering `δ_M`. They are parameters, each depending on `L` and `G` only (`def:block-size`):
`δ₀` of `thm:propagators`, `δ₂` of `thm:background-field`, `δ₆` of `prop:near-derivatives`, `δ_ac` of
`lem:action-coefficient`, and `δ_D`, `θ_Γ`, `δ_U`, `θ_U`, `δ_I`, `δ₅` of `lem:perturbed-block-inverse`,
`lem:block-inverse-walks`, `lem:unit-form-walks`, `lem:unit-inverse-walks`, `lem:unit-second-entry`, and
`prop:parameter-field`. -/
structure BlockSizeRates where
  δ₀ : ℝ
  δ₂ : ℝ
  δ₆ : ℝ
  δac : ℝ
  δD : ℝ
  θΓ : ℝ
  δU : ℝ
  θU : ℝ
  δI : ℝ
  δ₅ : ℝ
  δ₀_pos : 0 < δ₀
  δ₂_pos : 0 < δ₂
  δ₆_pos : 0 < δ₆
  δac_pos : 0 < δac
  δD_pos : 0 < δD
  θΓ_pos : 0 < θΓ
  δU_pos : 0 < δU
  θU_pos : 0 < θU
  δI_pos : 0 < δI
  δ₅_pos : 0 < δ₅

namespace BlockSizeRates

variable (ρ : BlockSizeRates)

/-- `δ_M`: the smallest of `2^{-35}δ₀`, `δ₂`, `δ₆`, `δ_ac`, and `2^{-20}δ` for
`δ ∈ {δ_D, θ_Γ, δ_U, θ_U, δ_I, δ₅}`. -/
def δM : ℝ :=
  min (2⁻¹ ^ 35 * ρ.δ₀) (min ρ.δ₂ (min ρ.δ₆ (min ρ.δac
    (2⁻¹ ^ 20 * min ρ.δD (min ρ.θΓ (min ρ.δU (min ρ.θU (min ρ.δI ρ.δ₅))))))))

theorem δM_pos : 0 < ρ.δM := by
  have := ρ.δ₀_pos; have := ρ.δ₂_pos; have := ρ.δ₆_pos; have := ρ.δac_pos; have := ρ.δD_pos
  have := ρ.θΓ_pos; have := ρ.δU_pos; have := ρ.θU_pos; have := ρ.δI_pos; have := ρ.δ₅_pos
  unfold δM
  positivity

end BlockSizeRates

/-- The data of `def:block-size`: `L`, the rates, and the numbers `R_W`, `R₁`, `M_w` (of
`def:parameter-operators`(i)) and `M_c` (of `def:minimal-sequence`). They depend on `L` and `G` only. -/
structure BlockSizeData where
  L : ℕ
  three_le_L : 3 ≤ L
  rates : BlockSizeRates
  RW : ℝ
  R₁ : ℝ
  Mw : ℝ
  Mc : ℝ

namespace BlockSizeData

variable (D : BlockSizeData)

/-- The four conditions `eq:block-size` on a block size `M`:
`M ≥ max{(20 + 2R_W)L, R₁}M_w`, `M ≥ L²M_c`, `27M ≥ r₁(1/4, δ_M)`, and `δ_M M ≥ max{2^{14}κ₁, 16 log L}`. -/
def Condition (κ₁ M : ℝ) : Prop :=
  max ((20 + 2 * D.RW) * D.L) D.R₁ * D.Mw ≤ M ∧ (D.L : ℝ) ^ 2 * D.Mc ≤ M ∧
    blockR1 D.L (1 / 4) D.rates.δM ≤ 27 * M ∧ max (2 ^ 14 * κ₁) (16 * Real.log D.L) ≤ D.rates.δM * M

/-- The threshold below which no condition of `eq:block-size` can hold. -/
def threshold (κ₁ : ℝ) : ℝ :=
  max (max ((20 + 2 * D.RW) * D.L) D.R₁ * D.Mw)
    (max ((D.L : ℝ) ^ 2 * D.Mc) (max (blockR1 D.L (1 / 4) D.rates.δM / 27)
      (max (2 ^ 14 * κ₁) (16 * Real.log D.L) / D.rates.δM)))

/-- Every `M` above the threshold satisfies `eq:block-size`. -/
theorem condition_of_threshold_le {κ₁ M : ℝ} (h : D.threshold κ₁ ≤ M) : D.Condition κ₁ M := by
  have hδ := D.rates.δM_pos
  unfold threshold at h
  refine ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h, ?_, ?_⟩
  · have h' : blockR1 D.L (1 / 4) D.rates.δM / 27 ≤ M :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h
    linarith
  · have h' : max (2 ^ 14 * κ₁) (16 * Real.log D.L) / D.rates.δM ≤ M :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h
    rw [div_le_iff₀ hδ] at h'
    linarith

/-- Every condition of `eq:block-size` is a lower bound on `M`. -/
theorem Condition.mono {κ₁ M M' : ℝ} (h : D.Condition κ₁ M) (hM : M ≤ M') : D.Condition κ₁ M' := by
  have hδ := D.rates.δM_pos
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨h₁.trans hM, h₂.trans hM, h₃.trans (by linarith), h₄.trans (mul_le_mul_of_nonneg_left hM hδ.le)⟩

/-- **A power of `L` satisfying `eq:block-size` exists**, so `M_*(κ₁)` is defined. -/
theorem exists_blockSize_condition (κ₁ : ℝ) : ∃ m : ℕ, D.Condition κ₁ ((D.L : ℝ) ^ m) := by
  have hL : (1 : ℝ) < D.L := by exact_mod_cast (show 1 < D.L by have := D.three_le_L; omega)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (D.threshold κ₁) hL
  exact ⟨m, D.condition_of_threshold_le hm.le⟩

open Classical in
/-- The exponent of `M_*(κ₁)`: the least `m` with `eq:block-size` for `L^m`. -/
def mStar (κ₁ : ℝ) : ℕ := Nat.find (D.exists_blockSize_condition κ₁)

/-- `M_*(κ₁)`, the least power of `L` with `eq:block-size`. -/
def Mstar (κ₁ : ℝ) : ℕ := D.L ^ D.mStar κ₁

theorem Mstar_condition (κ₁ : ℝ) : D.Condition κ₁ (D.Mstar κ₁) := by
  classical
  unfold Mstar
  push_cast
  exact Nat.find_spec (D.exists_blockSize_condition κ₁)

/-- `M_*(κ₁)` is the least power of `L` with `eq:block-size`. -/
theorem Mstar_le {κ₁ : ℝ} {m : ℕ} (h : D.Condition κ₁ ((D.L : ℝ) ^ m)) : D.Mstar κ₁ ≤ D.L ^ m := by
  classical
  unfold Mstar
  exact Nat.pow_le_pow_right (by have := D.three_le_L; omega) (Nat.find_min' _ h)

/-- **`def:block-size`**: `M` is a power of `L` with `M ≥ M_*(κ₁)`. -/
def IsBlockSize (κ₁ : ℝ) (M : ℕ) : Prop := (∃ m : ℕ, M = D.L ^ m) ∧ D.Mstar κ₁ ≤ M

/-- Every block size of `def:block-size` satisfies the four conditions `eq:block-size`. -/
theorem blockSize_condition {κ₁ : ℝ} {M : ℕ} (hM : D.IsBlockSize κ₁ M) : D.Condition κ₁ M :=
  have h : ((D.Mstar κ₁ : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM.2
  Condition.mono D (D.Mstar_condition κ₁) h

/-- **The consequences stated after `def:block-size`.** For `κ₁ ≥ 1`, a block size `M`, a rate `δ ≥ δ_M` and
`α ≥ 1/4`: `27M ≥ r₁(α, δ)`, `27δM ≥ 16 log L`, `δM ≥ 2^{14}κ₁`, `δ(M - 2) ≥ 4 log L` and `δM ≥ 1`. The fourth
uses `M ≥ L²M_c ≥ 3`, that is `M_c ≥ 1/3`; `M_c ≥ 1` holds for the actual `M_c`, a power of `L`. -/
theorem blockSize_consequences {κ₁ : ℝ} (hκ₁ : 1 ≤ κ₁) (hMc : 1 ≤ D.Mc) {M : ℕ} (hM : D.IsBlockSize κ₁ M)
    {δ α : ℝ} (hδ : D.rates.δM ≤ δ) (hα : 1 / 4 ≤ α) :
    blockR1 D.L α δ ≤ 27 * M ∧ 16 * Real.log D.L ≤ 27 * δ * M ∧ 2 ^ 14 * κ₁ ≤ δ * M ∧
      4 * Real.log D.L ≤ δ * ((M : ℝ) - 2) ∧ 1 ≤ δ * M := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := D.blockSize_condition hM
  have hδM := D.rates.δM_pos
  have hδ0 : 0 < δ := hδM.trans_le hδ
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast (show 1 ≤ D.L by have := D.three_le_L; omega)
  have hlog : 0 ≤ Real.log D.L := Real.log_nonneg hL1
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hδMM : D.rates.δM * M ≤ δ * M := mul_le_mul_of_nonneg_right hδ hM0
  have hA : 2 ^ 14 * κ₁ ≤ δ * M := ((le_max_left _ _).trans h₄).trans hδMM
  have hB : 16 * Real.log D.L ≤ δ * M := ((le_max_right _ _).trans h₄).trans hδMM
  have hM3 : (3 : ℝ) ≤ M := by
    have hL9 : (9 : ℝ) ≤ (D.L : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ D.L := by exact_mod_cast D.three_le_L
      nlinarith
    nlinarith
  refine ⟨(blockR1_anti (by have := D.three_le_L; omega) (by norm_num) hδM hα hδ).trans h₃, ?_, hA, ?_, ?_⟩
  · nlinarith
  · have : δ * M / 4 ≤ δ * ((M : ℝ) - 2) := by nlinarith
    linarith
  · nlinarith

end BlockSizeData

end RetainedSmallField
end CoreLean
