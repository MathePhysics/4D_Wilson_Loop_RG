module

public import CoreLean.WilsonLoop.Core.ChainSecondBonds
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# The decay from the boxes of the treated components

Core, the proofs of `prop:chain-excess` and `prop:membership-moves` (the three kinds of sites).

A source in the box of a treated component is not small in the unit `a_n` near the box. It is small in the unit of the layer of the label: a site of this layer `l` in the component
has the distance at least `4MR_lL^l` from the box if `l > n₀`, and the unit `a_l ≤ a_{n₀} = a_n / (LR_{n₀+1})` if `l ≤ n₀`.

## Main statements

* `Label.boxDecay`: `sup_z e^{-c|x - z|_∞/L^n}` over the sites `z` of the boxes.
* `Label.exp_mul_boxDecay_le`: this decay with the kernel of a move of the site.
* `Label.AreSmallOld.spacing_mul_boxDecay_le`: the unit of the label's layer times the decay is at most `(1 + 1/c)/ϱ` times the unit of the new sequence, if `R_i ≥ ϱ`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {c d : ℝ} {x y : Site C.size}

variable (ℓ P 𝒳) in
/-- **The decay from the boxes** of the components of `𝒳`: `sup_z e^{-c|x - z|_∞/L^n}` over the sites `z` of the boxes `Λ_X`. It is `0` if there is no box. -/
def boxDecay (c : ℝ) (x : Site C.size) : ℝ :=
  sSup ((fun z : Site C.size ↦ Real.exp (-(c * ((Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n)))) '' {z | z ∈ ℓ.treatedBoxRegion P 𝒳})

theorem boxDecay_nonneg : 0 ≤ ℓ.boxDecay P 𝒳 c x :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ (Real.exp_pos _).le

/-- The decay is at least the value of the kernel at a site of a box. -/
theorem exp_le_boxDecay {z : Site C.size} (hz : z ∈ ℓ.treatedBoxRegion P 𝒳) : Real.exp (-(c * ((Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n))) ≤ ℓ.boxDecay P 𝒳 c x :=
  le_csSup ((ℓ.treatedBoxRegion P 𝒳).finite_toSet.image _).bddAbove ⟨z, hz, rfl⟩

/-- The decay is at most a number which bounds the kernel at all sites of the boxes. -/
theorem boxDecay_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ z ∈ ℓ.treatedBoxRegion P 𝒳, Real.exp (-(c * ((Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n))) ≤ b) : ℓ.boxDecay P 𝒳 c x ≤ b :=
  Real.sSup_le (fun _ ⟨z, hz, e⟩ ↦ e ▸ h z hz) hb

/-- The decay is at most `1`. -/
theorem boxDecay_le_one (hc : 0 ≤ c) : ℓ.boxDecay P 𝒳 c x ≤ 1 :=
  boxDecay_le zero_le_one fun _ _ ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (by positivity)))

/-- **The decay from the boxes at another site**: `e^{-cd}` times the decay at `y` is at most the decay at `x`, if `|x - y|_∞ ≤ dL^n`. -/
theorem exp_mul_boxDecay_le (hc : 0 ≤ c) (hd : (Blocks.dinf x y : ℝ) / (C.L : ℝ) ^ n ≤ d) : Real.exp (-(c * d)) * ℓ.boxDecay P 𝒳 c y ≤ ℓ.boxDecay P 𝒳 c x := by
  have hL : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (by exact_mod_cast C.L_pos) n
  have he : 0 < Real.exp (-(c * d)) := Real.exp_pos _
  rw [← le_div_iff₀' he]
  refine boxDecay_le (div_nonneg boxDecay_nonneg he.le) fun z hz ↦ ?_
  rw [le_div_iff₀' he, ← Real.exp_add]
  refine (Real.exp_le_exp.2 ?_).trans (exp_le_boxDecay (x := x) hz)
  have h₁ : (Blocks.dinf x z : ℝ) ≤ Blocks.dinf x y + Blocks.dinf y z := by exact_mod_cast Blocks.dinf_triangle x y z
  have h₂ : (Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n ≤ d + (Blocks.dinf y z : ℝ) / (C.L : ℝ) ^ n := by
    refine (div_le_div_of_nonneg_right h₁ hL.le).trans ?_
    rw [add_div]
    exact add_le_add_left hd _
  have h₃ := mul_le_mul_of_nonneg_left h₂ hc
  rw [mul_add] at h₃
  linarith only [h₃]

/-- `e^{-t} ≤ 1/s` for `0 < s ≤ t`. -/
private theorem exp_neg_le_one_div {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : Real.exp (-t) ≤ 1 / s := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hs (by linarith only [h, Real.add_one_le_exp t])

section Ratio

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- The unit of the layer of the label is at most that of the new sequence. -/
theorem AreSmallOld.label_spacingAt_le (hL : 28 ≤ C.L) (x : Site C.size) : ℓ.toDomainSeq.spacingAt x ≤ (h𝒳.chainNewSeq hL).spacingAt x :=
  DomainSeq.spacingAt_le_of_Ω_subset (D := h𝒳.chainNewSeq hL) (D' := ℓ.toDomainSeq) (fun i ↦ (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)) x

/-- A site of a treated component lies in the layer `n` of the new sequence. -/
theorem AreSmallOld.sc_chainNewSeq_of_mem (hL : 28 ≤ C.L) (hx : x ∈ ℓ.treatedRegion 𝒳) : (h𝒳.chainNewSeq hL).toDomSeq.sc x = n := by
  have h₁ : n ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc x := ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x n).1 ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).2 (by
    rw [chainNewSeq_Ω, chainNewΩ, ite_eq_left (le_refl n)]
    exact mem_union_right _ hx))
  refine le_antisymm (not_lt.1 fun h ↦ ?_) h₁
  have h₂ : x ∈ (h𝒳.chainNewSeq hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).1 (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x (n + 1)).2 h)
  rw [chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h₂
  exact notMem_empty x h₂

/-- **The unit of the layer of the label times the decay from the boxes is small** (Core, the proof of `prop:membership-moves`, the second and the third kind of sites): at most `(1 + 1/c)/ϱ` times the unit of the new sequence, if `R_i ≥ ϱ`.
Outside the component of the box, and at the sites of the component of a layer `l > n₀`, the distance from the box is at least `4MR_lL^l`; at the others the unit is `a_l ≤ a_n/(LR_{n₀+1})`. -/
theorem AreSmallOld.spacing_mul_boxDecay_le (hL : 28 ≤ C.L) {ϱ : ℝ} (hc : 0 < c) (hϱ : 0 < ϱ) (hR : ∀ i ≤ n, ϱ ≤ C.R i) (x : Site C.size) :
    ℓ.toDomainSeq.spacingAt x * ℓ.boxDecay P 𝒳 c x ≤ (1 + 1 / c) / ϱ * (h𝒳.chainNewSeq hL).spacingAt x := by
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  have hs : 0 < ℓ.toDomainSeq.spacingAt x := ℓ.toDomainSeq.spacingAt_pos x
  have hs' : 0 < (h𝒳.chainNewSeq hL).spacingAt x := (h𝒳.chainNewSeq hL).spacingAt_pos x
  have hle := h𝒳.label_spacingAt_le hL x
  have hcϱ : 0 < c * ϱ := mul_pos hc hϱ
  have hK : (1 + 1 / c) / ϱ = 1 / ϱ + 1 / (c * ϱ) := by field_simp
  have hK₁ : 1 / ϱ ≤ (1 + 1 / c) / ϱ := by rw [hK]; linarith only [one_div_pos.2 hcϱ]
  have hK₂ : 1 / (c * ϱ) ≤ (1 + 1 / c) / ϱ := by rw [hK]; linarith only [one_div_pos.2 hϱ]
  rw [← le_div_iff₀' hs]
  refine boxDecay_le (div_nonneg (mul_nonneg (one_div_pos.2 hϱ |>.le.trans hK₁) hs'.le) hs.le) fun z hz ↦ ?_
  rw [le_div_iff₀' hs]
  obtain ⟨X, hX, hzX⟩ := mem_treatedBoxRegion.1 hz
  have hX' := h𝒳 X hX
  have h₁ := hX'.isActive.oldOrder_lt_baseOrder
  have h₂ := hX'.isActive.baseOrder_add_one_lt
  have hpow (l : ℕ) : (0 : ℝ) < (C.L : ℝ) ^ l := pow_pos hL₀ l
  have hexp : Real.exp (-(c * ((Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (by positivity)))
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  · -- the site lies in the component of the box
    have hnew : (h𝒳.chainNewSeq hL).spacingAt x = C.spacing n := congrArg C.spacing (h𝒳.sc_chainNewSeq_of_mem hL (mem_treatedRegion.2 ⟨X, hX, hxX⟩))
    obtain ⟨l, hl⟩ : ∃ l, l = ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
    have hln : l ≤ n := hl ▸ ℓ.sc_le x
    have hsl : ℓ.toDomainSeq.spacingAt x = (C.L : ℝ) ^ l / (C.L : ℝ) ^ n * C.spacing n := by
      have e : C.spacing l / C.spacing n = (C.L : ℝ) ^ l / (C.L : ℝ) ^ n := by
        rw [C.spacing_div_spacing, zpow_sub₀ hL₀.ne', zpow_natCast, zpow_natCast]
      rw [← e, div_mul_cancel₀ _ (C.spacing_pos n).ne', hl]
      rfl
    rw [hnew, hsl, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (C.spacing_pos n).le
    rcases le_or_gt l (P.baseOrder C n) with hlb | hlb
    · -- the layers up to `n₀`
      have e : C.R (P.baseOrder C n + 1) * C.L ^ (P.baseOrder C n + 1) = C.L ^ n := by
        have h := hX'.M_mul_R_mul_pow_baseOrder_succ_eq
        rw [mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_left (pow_pos C.L_pos _) h
      have e' : (C.R (P.baseOrder C n + 1) : ℝ) * (C.L : ℝ) ^ (P.baseOrder C n + 1) = (C.L : ℝ) ^ n := by exact_mod_cast e
      refine (mul_le_of_le_one_right (div_nonneg (hpow l).le (hpow n).le) hexp).trans (le_trans ?_ hK₁)
      rw [div_le_div_iff₀ (hpow n) hϱ, one_mul, ← e', mul_comm]
      exact mul_le_mul (hR _ (by omega)) (pow_le_pow_right₀ hL₁ (by omega)) (hpow l).le (Nat.cast_nonneg _)
    · -- the layers above `n₀`
      have hxΩ : x ∈ ℓ.Ω l := ℓ.le_sc_iff.1 hl.le
      have hx₈ : x ∉ ℓ.oldNbhd X (l - 1) 8 := by
        rw [← hX'.sdiff_Ω (l - 1) (by omega) (by omega), show l - 1 + 1 = l by omega]
        exact fun h ↦ (mem_sdiff.1 h).2 hxΩ
      have hz₄ : z ∈ ℓ.oldNbhd X (l - 1) 4 := by
        rcases eq_or_lt_of_le (show P.baseOrder C n ≤ l - 1 by omega) with h | h
        · exact h ▸ hzX
        · exact oldNbhd_mono (by norm_num) (hX'.oldNbhd_subset_oldNbhd h₁.le h (by omega) (by norm_num) hzX)
      have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := l - 1) (by omega) 4 4 z hz₄ x (mem_compl.2 hx₈)
      rw [show l - 1 + 1 = l by omega, Blocks.dinf_comm] at hd
      have hd' : (C.R l : ℝ) * (C.L : ℝ) ^ l ≤ Blocks.dinf x z := by
        have h : C.R l * C.L ^ l ≤ Blocks.dinf x z := by
          have h₃ : C.R l * C.L ^ l ≤ C.M * C.R l * C.L ^ l := by
            rw [mul_assoc]
            exact Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
          omega
        exact_mod_cast h
      have hq : 0 < (C.L : ℝ) ^ l / (C.L : ℝ) ^ n := div_pos (hpow l) (hpow n)
      have hu : c * ϱ * ((C.L : ℝ) ^ l / (C.L : ℝ) ^ n) ≤ c * ((Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n) := by
        rw [mul_assoc, ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (hR l hln) (hpow l).le).trans hd') (hpow n).le) hc.le
      refine (mul_le_mul_of_nonneg_left (exp_neg_le_one_div (mul_pos hcϱ hq) hu) hq.le).trans (le_trans (le_of_eq ?_) hK₂)
      field_simp
  · -- the site lies outside the component of the box
    have hz₀ : z ∈ ℓ.oldNbhd X (n - 1) 0 := hX'.oldNbhd_subset_oldNbhd h₁.le (by omega) (by omega) (by norm_num) hzX
    have hd := hX'.distGE_oldNbhd_last_compl z hz₀ x (mem_compl.2 hxX)
    rw [Blocks.dinf_comm] at hd
    have hd' : (C.R n : ℝ) * (C.L : ℝ) ^ n ≤ Blocks.dinf x z := by
      have h : C.R n * C.L ^ n ≤ Blocks.dinf x z := by
        have h₃ : C.R n * C.L ^ n ≤ C.M * C.R n * C.L ^ n := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
        omega
      exact_mod_cast h
    have hu : c * ϱ ≤ c * ((Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n) := by
      refine mul_le_mul_of_nonneg_left ((hR n le_rfl).trans ?_) hc.le
      rwa [le_div_iff₀ (hpow n)]
    calc ℓ.toDomainSeq.spacingAt x * Real.exp (-(c * ((Blocks.dinf x z : ℝ) / (C.L : ℝ) ^ n)))
        ≤ (h𝒳.chainNewSeq hL).spacingAt x * ((1 + 1 / c) / ϱ) := mul_le_mul hle ((exp_neg_le_one_div hcϱ hu).trans hK₂) (Real.exp_pos _).le hs'.le
      _ = (1 + 1 / c) / ϱ * (h𝒳.chainNewSeq hL).spacingAt x := mul_comm _ _

end Ratio

end CoreLean.WilsonLoop.Label

end
