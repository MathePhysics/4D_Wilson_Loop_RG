module

public import CoreLean.WilsonLoop.Core.CollectedSum
public import CoreLean.WilsonLoop.Core.CollectionDepths

@[expose] public section

/-!
# The constants of the collected families

Core (`BALABAN_CORE.tex`), `eq:collected-constant` and the proof of `thm:collected-step`(i): with the bounds `ϱ_j ≤ ĝ_j^{κ₀}` and the depths of
`lem:collection-depth` the constant `eq:collected-bound` of the collected family of a scale `j` is at most `¼E^c₀ĝ_j^{κ₀-4}`, and at most two scales are
collected at one scale (`lem:collection-count`).

* `collectedConst_le`: one scale; `sum_collectedConst_le`: **the sum over the scales collected at `n + 1` is at most `½E^c_{n+1}`.**
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} {R : CollectionRadii}

/-- **The constant of one collected family** is at most `¼E^c₀ĝ_m^{κ₀-4}` for every scale `m ≥ j`. -/
theorem collectedConst_le (h : s.IsAdmissible D C) (hγ : D.γ ≤ Real.exp (-(1 / 2))) (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {f c : ℝ} (hf : 0 < f)
    (hc : 0 < c) {j m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) (hρ₀ : R.ρ₀ j = s.α₀ j / f) (hρ₁ : R.ρ₁ j = s.α₁ j / f) (hρ₂ : R.ρ₂ j = c * R.ρ₀ j)
    {κ κ₀ E₀c : ℝ} (hκ₀ : 4 ≤ κ₀) (hE : 2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * R.depthConstant D C f c ^ 4 ≤ E₀c) {ϱ : ℕ → ℝ}
    (hϱ : ϱ j ≤ s.ĝ j ^ κ₀) : collectedConst C κ (R.depth C) ϱ j ≤ E₀c * s.ĝ m ^ (κ₀ - 4) / 4 := by
  have hg := h.ĝ_pos j (hjm.trans hm)
  have hL0 : (0 : ℝ) ≤ C.L := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) := mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)
  have hE0 : 0 ≤ E₀c := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one))
    (Real.exp_pos _).le) (Even.pow_nonneg (by decide) _)) hE
  have h1 := R.pow_depth_le h hγ hq₀ hq₁ hf hc (hjm.trans hm) hρ₀ hρ₁ hρ₂
  -- the power of the depth against four powers of the coupling
  have h2 : (C.L : ℝ) ^ (4 * R.depth C j) * s.ĝ j ^ κ₀ ≤ R.depthConstant D C f c ^ 4 * s.ĝ j ^ (κ₀ - 4) := by
    have h3 : (C.L : ℝ) ^ (4 * R.depth C j) ≤ (R.depthConstant D C f c / s.ĝ j) ^ 4 := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hL0 _) h1 4
    have h4 : s.ĝ j ^ κ₀ = s.ĝ j ^ (κ₀ - 4) * s.ĝ j ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hg]; norm_num
    refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hg.le _)).trans (le_of_eq ?_)
    rw [h4, div_pow, mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero 4 hg.ne'), mul_comm]
  have h5 : s.ĝ j ^ (κ₀ - 4) ≤ s.ĝ m ^ (κ₀ - 4) := Real.rpow_le_rpow hg.le (h.ĝ_le_of_le hjm hm) (sub_nonneg.2 hκ₀)
  calc collectedConst C κ (R.depth C) ϱ j
      ≤ 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * C.L ^ (4 * R.depth C j) * s.ĝ j ^ κ₀ :=
        mul_le_mul_of_nonneg_left hϱ (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (pow_nonneg hL0 _))
    _ = 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * ((C.L : ℝ) ^ (4 * R.depth C j) * s.ĝ j ^ κ₀) := mul_assoc _ _ _
    _ ≤ 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * (R.depthConstant D C f c ^ 4 * s.ĝ j ^ (κ₀ - 4)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hK (Real.exp_pos _).le)
    _ = 2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * R.depthConstant D C f c ^ 4 * s.ĝ j ^ (κ₀ - 4) / 4 := by
        generalize (2 : ℝ) ^ (6 * 2 ^ 10) = y; ring
    _ ≤ E₀c * s.ĝ m ^ (κ₀ - 4) / 4 := div_le_div_of_nonneg_right (mul_le_mul hE h5 (Real.rpow_nonneg hg.le _) hE0) (by norm_num)

/-- **The sum of the constants of the families collected at the scale `m`** is at most `½E^c_m`, `E^c_m = E^c₀ĝ_m^{κ₀-4}`: at most two scales are collected
at one scale. -/
theorem sum_collectedConst_le (h : s.IsAdmissible D C) (hγr : 2 * D.r / Real.log C.L ≤ logInv D.γ) (hγ : D.γ ≤ Real.exp (-(1 / 2)))
    (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {f c : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hg₀ : ∀ i g, i < g → g ≤ C.k → R.ρ₀ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₀ i)
    (hg₁ : ∀ i g, i < g → g ≤ C.k → R.ρ₁ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₁ i)
    (hg₂ : ∀ i g, i < g → g ≤ C.k → R.ρ₂ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₂ i) {m : ℕ} (hm : m ≤ C.k)
    (hρ₀ : ∀ j ≤ m, R.ρ₀ j = s.α₀ j / f) (hρ₁ : ∀ j ≤ m, R.ρ₁ j = s.α₁ j / f) (hρ₂ : ∀ j ≤ m, R.ρ₂ j = c * R.ρ₀ j)
    {κ κ₀ E₀c : ℝ} (hκ₀ : 4 ≤ κ₀) (hE : 2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * R.depthConstant D C f c ^ 4 ≤ E₀c) {ϱ : ℕ → ℝ}
    (hϱ : ∀ j ≤ m, ϱ j ≤ s.ĝ j ^ κ₀) :
    ∑ i : CollectIdx (R.depth C) m, collectedConst C κ (R.depth C) ϱ i.1 ≤ E₀c * s.ĝ m ^ (κ₀ - 4) / 2 := by
  have hE0 : 0 ≤ E₀c := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one))
    (Real.exp_pos _).le) (Even.pow_nonneg (by decide) _)) hE
  have hcard : (Fintype.card (CollectIdx (R.depth C) m) : ℝ) ≤ 2 := by
    rw [Fintype.card_coe]
    have h1 := R.card_collectScale_le_two h hγr hg₀ hg₁ hg₂ m
    have h2 : #((range m).filter fun j => 1 ≤ j ∧ j + R.depth C j = m) ≤ #{j ∈ range (C.k + 1) | R.collectScale C j = m} :=
      card_le_card fun j hj => by
        obtain ⟨hj1, -, hj2⟩ := mem_filter.1 hj
        exact mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hj1; omega), hj2⟩
    exact_mod_cast h2.trans h1
  have h0 : 0 ≤ E₀c * s.ĝ m ^ (κ₀ - 4) / 4 := div_nonneg (mul_nonneg hE0 (Real.rpow_nonneg (h.ĝ_pos m hm).le _)) (by norm_num)
  refine (sum_le_card_nsmul univ _ (E₀c * s.ĝ m ^ (κ₀ - 4) / 4) fun i _ => ?_).trans ?_
  · have hi := i.spec.1.le
    exact collectedConst_le h hγ hq₀ hq₁ hf hc hi hm (hρ₀ _ hi) (hρ₁ _ hi) (hρ₂ _ hi) hκ₀ hE (hϱ _ hi)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard h0).trans (le_of_eq ?_)
    ring

end CoreLean.WilsonLoop
