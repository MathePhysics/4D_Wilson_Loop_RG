module

public import CoreLean.RetainedUnitLatticeKernel

@[expose] public section

/-! # `thm:unit-lattice`(ii): the size of `Cδ_bX`

`Cδ_bX = δ_bX − Σ_{c ∈ 𝖼'}δ_{b₀(c)}(Lq_c)⁻¹L(Q̃δ_bX)(c)` (for `b ∈ 𝖻'^*`). Since `‖(Lq_c)⁻¹‖ ≤ 2L³`,
`‖L(Q̃B)(c)‖ ≤ ‖B‖_c/r₀`, and the boxes `B¹(c)` cover a bond at most eight times (`sum_normC_sq_le`),
`Σ_{b'}‖(Cδ_bX)(b')‖ ≤ (1 + 16L³/r₀)‖X‖`, and the same bound holds in `ℓ²`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- `‖δ_bY‖_c` is `‖Y‖` if `b` is a bond of `B¹(c)` and `0` otherwise. -/
lemma normC_deltaB_le {n : ℕ} [NeZero n] {h : ℕ} (y : Site n) (μ : Fin 4) (b : Fin 4 × Site n) (Y : Mat) :
    normC y h μ (deltaB b Y) = if BondBc y h μ b.1 b.2 then ‖Y‖ else 0 := by
  classical
  unfold normC
  split_ifs with hb
  · have e : restrictC y h μ (deltaB b Y) = deltaB b Y := by
      funext ν z
      by_cases hbz : BondBc y h μ ν z
      · rw [restrictC_of_bond hbz]
      · rw [restrictC_of_not_bond hbz, deltaB_apply, if_neg]
        rintro ⟨h1, h2⟩
        exact hbz (by rw [h1, h2]; exact hb)
    rw [e, norm_deltaB]
  · rw [restrictC_deltaB_of_not hb, norm_zero]

/-- `Σ_b ‖δ_{b₀}Y(b)‖ = ‖Y‖`. -/
lemma sum_norm_deltaB {n : ℕ} [NeZero n] (b₀ : Fin 4 × Site n) (Y : Mat) :
    ∑ b : Fin 4 × Site n, ‖deltaB (N := N) b₀ Y b.1 b.2‖ = ‖Y‖ := by
  classical
  rw [Finset.sum_eq_single b₀]
  · rw [deltaB_apply, if_pos ⟨rfl, rfl⟩]
  · intro b _ hb
    rw [deltaB_apply, if_neg, norm_zero]
    rintro ⟨h1, h2⟩
    exact hb (Prod.ext h1 h2)
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- `Σ_b ‖δ_{b₀}Y(b)‖² = ‖Y‖²`. -/
lemma sum_norm_sq_deltaB {n : ℕ} [NeZero n] (b₀ : Fin 4 × Site n) (Y : Mat) :
    ∑ b : Fin 4 × Site n, ‖deltaB (N := N) b₀ Y b.1 b.2‖ ^ 2 = ‖Y‖ ^ 2 := by
  classical
  rw [Finset.sum_eq_single b₀]
  · rw [deltaB_apply, if_pos ⟨rfl, rfl⟩]
  · intro b _ hb
    rw [deltaB_apply, if_neg, norm_zero]
    · ring
    rintro ⟨h1, h2⟩
    exact hb (Prod.ext h1 h2)
  · intro h'; exact absurd (Finset.mem_univ _) h'

variable {G : GaugeGroup N} {h m k j : ℕ} {rM : ℝ}

/-- `B'^*`-restriction of a single-bond form: `δ_bY` or `0`. -/
lemma restrictStar_deltaB (σ : CoordSetting G (r0 h rM) h m k j) (b : Fin 4 × FineL h m k j) (X : Mat) :
    ∃ Y : Mat, ‖Y‖ ≤ ‖X‖ ∧ σ.restrictStar (deltaB b X) = deltaB b Y := by
  classical
  by_cases hb : b ∈ σ.bStar
  · refine ⟨X, le_rfl, ?_⟩
    funext ν z
    simp only [CoordSetting.restrictStar]
    split_ifs with h'
    · rfl
    · rw [deltaB_apply, if_neg]
      rintro ⟨h1, h2⟩
      exact h' (by rw [h1, h2]; exact hb)
  · refine ⟨0, by simp, ?_⟩
    funext ν z
    simp only [CoordSetting.restrictStar, map_zero]
    split_ifs with h'
    · rw [deltaB_apply, if_neg]
      · rfl
      rintro ⟨h1, h2⟩
      exact hb (by rw [← show (ν, z) = b from Prod.ext h1 h2]; exact h')
    · rfl

/-- `Σ_{c ∈ 𝖼'}‖δ_bY‖_c ≤ 8‖Y‖`: the norm at `c` is `‖Y‖` or `0`, and `Σ_c‖δ_bY‖_c² ≤ 8‖Y‖²`. -/
lemma sum_normC_deltaB_le (σ : CoordSetting G (r0 h rM) h m k j) (hj : j < k) (b : Fin 4 × FineL h m k j)
    (Y : Mat) : ∑ c ∈ σ.cset, normC (cm h m k j c) h c.1 (deltaB b Y) ≤ 8 * ‖Y‖ := by
  by_cases hY : Y = 0
  · subst hY
    simp only [map_zero, norm_zero, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun c _ => ?_)
    unfold normC
    rw [← restrictCL_apply, map_zero, norm_zero]
  have hY0 : 0 < ‖Y‖ := norm_pos_iff.2 hY
  have hsq := sum_normC_sq_le σ hj (deltaB b Y)
  rw [sum_norm_sq_deltaB] at hsq
  have hpt : ∀ c, normC (cm h m k j c) h c.1 (deltaB b Y) =
      normC (cm h m k j c) h c.1 (deltaB b Y) ^ 2 / ‖Y‖ := fun c => by
    rw [normC_deltaB_le]
    split_ifs
    · field_simp
    · simp
  calc ∑ c ∈ σ.cset, normC (cm h m k j c) h c.1 (deltaB b Y)
      = (∑ c ∈ σ.cset, normC (cm h m k j c) h c.1 (deltaB b Y) ^ 2) / ‖Y‖ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => hpt c
    _ ≤ 8 * ‖Y‖ ^ 2 / ‖Y‖ := div_le_div_of_nonneg_right hsq hY0.le
    _ = 8 * ‖Y‖ := by field_simp

/-- **The `ℓ¹` size of `Cδ_bX`**: `Σ_{b'}‖(Cδ_bX)(b')‖ ≤ (1 + 16L³/r₀)‖X‖`. -/
theorem sum_norm_Cmap_deltaB_le (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
    (hrM : 0 < rM) (b : Fin 4 × FineL h m k j) (X : Mat) :
    ∑ b' : Fin 4 × FineL h m k j, ‖σ.Cmap (deltaB b X) b'.1 b'.2‖ ≤ (1 + 16 * Lr h ^ 3 / r0 h rM) * ‖X‖ := by
  have hr := r0_pos (h := h) hrM
  obtain ⟨Y, hYX, hY⟩ := restrictStar_deltaB σ b X
  set D : Fin 4 × CoarseL h m k j → Mat := fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar (deltaB b X)) c
    with hD
  have hC : ∀ b' : Fin 4 × FineL h m k j, ‖σ.Cmap (deltaB b X) b'.1 b'.2‖ ≤
      ‖deltaB b Y b'.1 b'.2‖ + ‖σ.hmap D b'.1 b'.2‖ := fun b' => by
    have e : σ.Cmap (deltaB b X) = σ.restrictStar (deltaB b X) - σ.hmap D := rfl
    rw [e, Pi.sub_apply, Pi.sub_apply, hY]
    exact norm_sub_le _ _
  have hq : ∀ c ∈ σ.cset, ‖σ.qinv c (D c)‖ ≤ 2 * Lr h ^ 3 / r0 h rM * normC (cm h m k j c) h c.1 (deltaB b Y) :=
    fun c hc => by
      have H := coordBondHyp σ hh hm hj hc
      have h1 := (coord_linearising_i σ hh hm hj hrM hc).2.2.2.1
      have h2 : ‖D c‖ ≤ normC (cm h m k j c) h c.1 (deltaB b Y) / r0 h rM := by
        simp only [hD, CoordSetting.Qt, hY]
        exact LQt_bound H hrM _
      calc ‖σ.qinv c (D c)‖ ≤ ‖σ.qinv c‖ * ‖D c‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * Lr h ^ 3) * (normC (cm h m k j c) h c.1 (deltaB b Y) / r0 h rM) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by unfold Lr; positivity)
        _ = _ := by ring
  have hL0 : 0 ≤ 2 * Lr h ^ 3 / r0 h rM := by unfold Lr; positivity
  calc ∑ b' : Fin 4 × FineL h m k j, ‖σ.Cmap (deltaB b X) b'.1 b'.2‖
      ≤ ∑ b' : Fin 4 × FineL h m k j, (‖deltaB b Y b'.1 b'.2‖ + ‖σ.hmap D b'.1 b'.2‖) :=
        Finset.sum_le_sum fun b' _ => hC b'
    _ = ‖Y‖ + ∑ b' : Fin 4 × FineL h m k j, ‖σ.hmap D b'.1 b'.2‖ := by
        rw [Finset.sum_add_distrib, sum_norm_deltaB]
    _ ≤ ‖Y‖ + ∑ c ∈ σ.cset, ‖σ.qinv c (D c)‖ := add_le_add le_rfl (sum_hmap_le σ D)
    _ ≤ ‖Y‖ + ∑ c ∈ σ.cset, 2 * Lr h ^ 3 / r0 h rM * normC (cm h m k j c) h c.1 (deltaB b Y) :=
        add_le_add le_rfl (Finset.sum_le_sum fun c hc => hq c hc)
    _ = ‖Y‖ + 2 * Lr h ^ 3 / r0 h rM * ∑ c ∈ σ.cset, normC (cm h m k j c) h c.1 (deltaB b Y) := by
        rw [Finset.mul_sum]
    _ ≤ ‖Y‖ + 2 * Lr h ^ 3 / r0 h rM * (8 * ‖Y‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_normC_deltaB_le σ hj b Y) hL0)
    _ = (1 + 16 * Lr h ^ 3 / r0 h rM) * ‖Y‖ := by ring
    _ ≤ (1 + 16 * Lr h ^ 3 / r0 h rM) * ‖X‖ :=
        mul_le_mul_of_nonneg_left hYX (by unfold Lr; positivity)

/-- **The `ℓ²` size of `Cδ_bX`**: `Σ_{b'}‖(Cδ_bX)(b')‖² ≤ ((1 + 16L³/r₀)‖X‖)²`. -/
theorem sum_norm_sq_Cmap_deltaB_le (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
    (hrM : 0 < rM) (b : Fin 4 × FineL h m k j) (X : Mat) :
    ∑ b' : Fin 4 × FineL h m k j, ‖σ.Cmap (deltaB b X) b'.1 b'.2‖ ^ 2 ≤
      ((1 + 16 * Lr h ^ 3 / r0 h rM) * ‖X‖) ^ 2 := by
  have h1 := sum_norm_Cmap_deltaB_le σ hh hm hj hrM b X
  have h0 : 0 ≤ ∑ b' : Fin 4 × FineL h m k j, ‖σ.Cmap (deltaB b X) b'.1 b'.2‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ∑ b' : Fin 4 × FineL h m k j, ‖σ.Cmap (deltaB b X) b'.1 b'.2‖ ^ 2
      ≤ (∑ b' : Fin 4 × FineL h m k j, ‖σ.Cmap (deltaB b X) b'.1 b'.2‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ _ := pow_le_pow_left₀ h0 h1 2

end RetainedUnit
end CoreLean

end
