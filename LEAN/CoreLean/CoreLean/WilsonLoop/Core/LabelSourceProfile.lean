module

public import CoreLean.WilsonLoop.Core.SourceProfile

/-!
# The profile of the sources in the unit of the label

Core, the proof of `prop:membership-moves` (the three kinds of sites) and `eq:excess-room`: the profile of the sources of the second link, measured in the unit of the layer of the label.

* `RadiusGrowth.sqrt_spacing_mul_le`: the root of the ratio of two units compensates the growth of the radii.
* `Label.AreSmallOld.labelUnit_mul_sourceProfile_le`: the profile in the unit `a_l` of the label is at most `(A + B√((1 + 1/c)/ϱ))2^{-(n-l)}ρ_{0,l}`, if `R_i ≥ ϱ`.
* `Label.AreSmallOld.oldUnit_mul_sourceProfile_le`: in a component the profile in the unit `a_h` of the old region is at most `(A + B)ϱ^{-1/2}ρ_{0,h}`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The root of the ratio of two units compensates the growth of the radii** (Core, `lem:factor-field`(i)): `(a_l/a_n)^{1/2}ρ_n ≤ 2^{-(n-l)}ρ_l` for `l ≤ n` and `L ≥ 16`. -/
theorem RadiusGrowth.sqrt_spacing_mul_le {S : Scales} (hL : 16 ≤ S.L) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hgr : RadiusGrowth ρ) {l n : ℕ} (hln : l ≤ n) :
    Real.sqrt (S.spacing l / S.spacing n) * ρ n ≤ 2⁻¹ ^ (n - l) * ρ l := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hL₁ : (16 : ℝ) ≤ S.L := by exact_mod_cast hL
  obtain ⟨k, rfl⟩ : ∃ k, n = l + k := ⟨n - l, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hg : ρ (l + k) ≤ 2 ^ k * ρ l := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp
    · have h₁ := hgr l (l + k) (by omega)
      rw [Nat.add_sub_cancel_left] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (hρ l))
      linarith only [pow_pos (show (0 : ℝ) < 2 by norm_num) k]
  have hq : S.spacing l / S.spacing (l + k) ≤ ((4 : ℝ)⁻¹ ^ k) ^ 2 := by
    have e : S.spacing l / S.spacing (l + k) = (S.L : ℝ)⁻¹ ^ k := by
      rw [S.spacing_div_spacing, zpow_sub₀ hL₀.ne', zpow_natCast, zpow_natCast, pow_add, inv_pow]
      field_simp
    rw [e, ← pow_mul, mul_comm k 2, pow_mul]
    refine pow_le_pow_left₀ (inv_nonneg.2 hL₀.le) ?_ k
    rw [show ((4 : ℝ)⁻¹) ^ 2 = (16 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hL₁
  have hs : Real.sqrt (S.spacing l / S.spacing (l + k)) ≤ (4 : ℝ)⁻¹ ^ k := Real.sqrt_le_iff.2 ⟨by positivity, hq⟩
  calc Real.sqrt (S.spacing l / S.spacing (l + k)) * ρ (l + k) ≤ (4 : ℝ)⁻¹ ^ k * (2 ^ k * ρ l) := mul_le_mul hs hg (hρ _) (by positivity)
    _ = 2⁻¹ ^ k * ρ l := by
      rw [← mul_assoc, ← mul_pow]
      norm_num

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {ρ₀ : ℕ → ℝ} {A B c ϱ : ℝ}
include h𝒳

/-- Outside the components the layer of the new sequence is that of the label. -/
theorem sc_chainNewSeq_of_notMem {x : Site C.size} (hx : x ∉ ℓ.treatedRegion 𝒳) : (h𝒳.chainNewSeq hL).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x := by
  refine le_antisymm ?_ ?_
  · refine (ℓ.toDomainSeq.toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).2 ?_)
    have h : x ∈ ℓ.chainNewΩ P.toOperationParams 𝒳 ((h𝒳.chainNewSeq hL).toDomSeq.sc x) := (DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).1 ((h𝒳.chainNewSeq hL).toDomSeq.mem_sc x)
    rw [chainNewΩ] at h
    split_ifs at h with hj
    · exact (mem_chainOldΩ_of_notMem_treatedRegion hx).1 ((mem_union.1 h).resolve_right hx)
    · exact absurd h (notMem_empty x)
  · refine ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).2 ?_)
    have h : x ∈ ℓ.Ω (ℓ.toDomainSeq.toDomSeq.sc x) := (DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).1 (ℓ.toDomainSeq.toDomSeq.mem_sc x)
    exact chainOldΩ_subset_chainNewΩ _ (h𝒳.Ω_subset_chainOldΩ _ h)

/-- **The profile of the sources in the unit of the label** (Core, the proof of `prop:membership-moves`, the three kinds of sites; `eq:excess-room`): at a site of the layer `l` of the label it is at most `(A + B√((1 + 1/c)/ϱ))2^{-(n-l)}ρ_{0,l}`, if `R_i ≥ ϱ` for all `i ≤ n`.
Outside the components the two layers agree. In a component the ratio `a_l/a_n` compensates the growth of the radii with its root, and with the other root it makes the decay from the box small. -/
theorem labelUnit_mul_sourceProfile_le (hc : 0 < c) (hϱ : 0 < ϱ) (hR : ∀ i ≤ n, ϱ ≤ C.R i) (hρ : ∀ i, 0 ≤ ρ₀ i) (hgr : RadiusGrowth ρ₀) (hA : 0 ≤ A) (hB : 0 ≤ B) (x : Site C.size) :
    ℓ.toDomainSeq.spacingAt x / (h𝒳.chainOldSeq hL).spacingAt x * h𝒳.sourceProfile hL ρ₀ c A B x ≤
      (A + B * Real.sqrt ((1 + 1 / c) / ϱ)) * (2⁻¹ ^ (n - ℓ.toDomainSeq.toDomSeq.sc x) * ρ₀ (ℓ.toDomainSeq.toDomSeq.sc x)) := by
  have ho : 0 < (h𝒳.chainOldSeq hL).spacingAt x := (h𝒳.chainOldSeq hL).spacingAt_pos x
  have hs' : 0 < (h𝒳.chainNewSeq hL).spacingAt x := (h𝒳.chainNewSeq hL).spacingAt_pos x
  have hs : 0 < ℓ.toDomainSeq.spacingAt x := ℓ.toDomainSeq.spacingAt_pos x
  obtain ⟨t, ht⟩ : ∃ t, t = ℓ.toDomainSeq.spacingAt x / (h𝒳.chainNewSeq hL).spacingAt x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ℓ.boxDecay P.toOperationParams 𝒳 c x := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = h𝒳.layerProfile hL ρ₀ x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2⁻¹ ^ (n - ℓ.toDomainSeq.toDomSeq.sc x) * ρ₀ (ℓ.toDomainSeq.toDomSeq.sc x) := ⟨_, rfl⟩
  have ht₀ : 0 < t := ht ▸ div_pos hs hs'
  have ht₁ : t ≤ 1 := ht ▸ (div_le_one hs').2 (h𝒳.label_spacingAt_le hL x)
  have hb₀ : 0 ≤ b := hb ▸ boxDecay_nonneg
  have hb₁ : b ≤ 1 := hb ▸ boxDecay_le_one hc.le
  have hp₀ : 0 ≤ p := hp ▸ h𝒳.layerProfile_nonneg hL hρ x
  have hts : t ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by rw [pow_two]; exact mul_le_of_le_one_left ht₀.le ht₁)
  -- the root of the ratio of the units
  have h₁ : Real.sqrt t * p ≤ q := by
    by_cases hx : x ∈ ℓ.treatedRegion 𝒳
    · rw [hp, hq, h𝒳.layerProfile_of_mem hL hx, ht, DomainSeq.spacingAt, DomainSeq.spacingAt, h𝒳.sc_chainNewSeq_of_mem hL hx]
      exact RadiusGrowth.sqrt_spacing_mul_le (S := C.toScales) (by omega) hρ hgr (ℓ.sc_le x)
    · have e : (h𝒳.chainNewSeq hL).spacingAt x = ℓ.toDomainSeq.spacingAt x := congrArg C.spacing (h𝒳.sc_chainNewSeq_of_notMem hL hx)
      rw [hp, hq, layerProfile, h𝒳.sc_chainNewSeq_of_notMem hL hx, ht, e, div_self hs.ne', Real.sqrt_one, one_mul]
  -- the decay from the boxes
  have h₂ : t * b ≤ (1 + 1 / c) / ϱ := by
    rw [ht, hb, div_mul_eq_mul_div, div_le_iff₀ hs']
    exact h𝒳.spacing_mul_boxDecay_le hL hc hϱ hR x
  have h₃ : t * b ≤ Real.sqrt t * Real.sqrt ((1 + 1 / c) / ϱ) := by
    rw [← Real.sqrt_mul ht₀.le]
    refine Real.le_sqrt_of_sq_le ?_
    calc (t * b) ^ 2 = t * (b * (t * b)) := by ring
      _ ≤ t * (1 * ((1 + 1 / c) / ϱ)) := mul_le_mul_of_nonneg_left (mul_le_mul hb₁ h₂ (mul_nonneg ht₀.le hb₀) zero_le_one) ht₀.le
      _ = t * ((1 + 1 / c) / ϱ) := by rw [one_mul]
  have e : ℓ.toDomainSeq.spacingAt x / (h𝒳.chainOldSeq hL).spacingAt x * h𝒳.sourceProfile hL ρ₀ c A B x = A * (t * p) + B * (t * b * p) := by
    rw [sourceProfile, ← hb, ← hp, ht]
    field_simp
  rw [e, ← hq]
  calc A * (t * p) + B * (t * b * p) ≤ A * (Real.sqrt t * p) + B * (Real.sqrt t * Real.sqrt ((1 + 1 / c) / ϱ) * p) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hts hp₀) hA) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ hp₀) hB)
    _ = (A + B * Real.sqrt ((1 + 1 / c) / ϱ)) * (Real.sqrt t * p) := by ring
    _ ≤ (A + B * Real.sqrt ((1 + 1 / c) / ϱ)) * q := mul_le_mul_of_nonneg_left h₁ (add_nonneg hA (mul_nonneg hB (Real.sqrt_nonneg _)))

/-- **The profile of the sources in the unit of the old region** (Core, the proof of `prop:third-inside`, the bonds next to `𝒲₂`): at a site of a component it is at most `(A + B)ϱ^{-1/2}ρ_{0,h}` in the unit `a_h`, `h = n - N`, if `R_i ≥ ϱ` for all `i ≤ n`. -/
theorem oldUnit_mul_sourceProfile_le (hc : 0 < c) (hϱ : 0 < ϱ) (hR : ∀ i ≤ n, ϱ ≤ C.R i) (hρ : ∀ i, 0 ≤ ρ₀ i) (hgr : RadiusGrowth ρ₀) (hA : 0 ≤ A) (hB : 0 ≤ B) {x : Site C.size} (hx : x ∈ ℓ.treatedRegion 𝒳) :
    C.spacing (P.oldOrder n) / (h𝒳.chainOldSeq hL).spacingAt x * h𝒳.sourceProfile hL ρ₀ c A B x ≤ (A + B) * Real.sqrt (1 / ϱ) * ρ₀ (P.oldOrder n) := by
  obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 hx
  have hX' := h𝒳 X hX
  have k₁ := hX'.isActive.oldOrder_lt_baseOrder
  have k₂ := hX'.isActive.baseOrder_add_one_lt
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have ho : 0 < (h𝒳.chainOldSeq hL).spacingAt x := (h𝒳.chainOldSeq hL).spacingAt_pos x
  have hn : 0 < C.spacing n := C.spacing_pos n
  have hnew : (h𝒳.chainNewSeq hL).spacingAt x = C.spacing n := congrArg C.spacing (h𝒳.sc_chainNewSeq_of_mem hL hx)
  obtain ⟨t, ht⟩ : ∃ t, t = C.spacing (P.oldOrder n) / C.spacing n := ⟨_, rfl⟩
  have ht₀ : 0 < t := ht ▸ div_pos (C.spacing_pos _) hn
  -- the ratio of the units is at most `1/ϱ`
  have ht₁ : t ≤ 1 / ϱ := by
    have e : C.R (P.baseOrder C n + 1) * C.L ^ (P.baseOrder C n + 1) = C.L ^ n := by
      have h := hX'.M_mul_R_mul_pow_baseOrder_succ_eq
      rw [mul_assoc] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos C.L_pos _) h
    have e' : (C.R (P.baseOrder C n + 1) : ℝ) * (C.L : ℝ) ^ (P.baseOrder C n + 1) = (C.L : ℝ) ^ n := by exact_mod_cast e
    rw [ht, C.spacing_div_spacing, zpow_sub₀ hL₀.ne', zpow_natCast, zpow_natCast, div_le_div_iff₀ (pow_pos hL₀ n) hϱ, one_mul, ← e', mul_comm]
    exact mul_le_mul (hR _ (by omega)) (pow_le_pow_right₀ hL₁ (by omega)) (pow_pos hL₀ _).le (Nat.cast_nonneg _)
  have h₁ : Real.sqrt t * ρ₀ n ≤ ρ₀ (P.oldOrder n) :=
    ht ▸ (RadiusGrowth.sqrt_spacing_mul_le (S := C.toScales) (by omega) hρ hgr (show P.oldOrder n ≤ n by omega)).trans (mul_le_of_le_one_left (hρ _) (pow_le_one₀ (by norm_num) (by norm_num)))
  have e : C.spacing (P.oldOrder n) / (h𝒳.chainOldSeq hL).spacingAt x * h𝒳.sourceProfile hL ρ₀ c A B x = (A + B * ℓ.boxDecay P.toOperationParams 𝒳 c x) * (t * ρ₀ n) := by
    rw [sourceProfile, h𝒳.layerProfile_of_mem hL hx, hnew, ht]
    field_simp
  rw [e]
  have h₂ : t * ρ₀ n ≤ Real.sqrt (1 / ϱ) * ρ₀ (P.oldOrder n) := by
    calc t * ρ₀ n = Real.sqrt t * (Real.sqrt t * ρ₀ n) := by rw [← mul_assoc, Real.mul_self_sqrt ht₀.le]
      _ ≤ Real.sqrt (1 / ϱ) * ρ₀ (P.oldOrder n) := mul_le_mul (Real.sqrt_le_sqrt ht₁) h₁ (mul_nonneg (Real.sqrt_nonneg _) (hρ n)) (Real.sqrt_nonneg _)
  have h₃ : A + B * ℓ.boxDecay P.toOperationParams 𝒳 c x ≤ A + B := by linarith only [mul_le_of_le_one_right hB (boxDecay_le_one (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳) (x := x) hc.le)]
  rw [mul_assoc]
  exact mul_le_mul h₃ h₂ (mul_nonneg ht₀.le (hρ n)) (add_nonneg hA hB)

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
