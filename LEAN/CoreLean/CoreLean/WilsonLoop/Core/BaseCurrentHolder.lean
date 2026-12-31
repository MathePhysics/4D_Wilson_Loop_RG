module

public import CoreLean.WilsonLoop.Core.BaseCurrentUnit
public import CoreLean.WilsonLoop.Core.DomSeqNearScales

/-!
# The Hölder bound of the two-form of a base

The two-form `K = D_U𝐒` of the current of a base is bounded by `τ/a²` in the unit `a`, and the third condition of
a base bounds its increments by `τ/(ab)` times the power of the distance in units of the spacing `b`. This file
puts both into the form of the local Hölder norms, on the cubes of the blocks of the localised sequence and with
the transports of the configuration with the form cut off at `Y` (Core, `eq:base-curl-holder`).

## Main statements

* `CoreLean.WilsonLoop.IsBaseRep.norm_curlForm_le_of_near`: the values on the cube of a block.
* `CoreLean.WilsonLoop.IsBaseRep.norm_curlForm_increment_le`: the increments on the cube of a block.

## References

* Core, `eq:base`, `eq:base-current`, `eq:base-curl-holder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}

/-- **The values of `K` on the cube of a block** `y`, in the unit at `y`. -/
theorem IsBaseRep.norm_curlForm_le_of_near {hG : G.LieInput} (hRM : S.L ≤ R * S.L ^ e) {βd τ : ℝ}
    (hτ : 0 ≤ τ) {U W : Config N S.size} {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (μ ν : Fin 4)
    {y z : Site S.size} (hz : dinf z y ≤ S.L ^ 𝔖.D'.toDomSeq.sc y) :
    ‖𝔖.curlForm U A μ ν z‖ ≤ 2 * (S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt y ^ 2 := by
  have hRM' : (𝔖.D.toDomSeq.L : ℝ) ≤ 𝔖.D.toDomSeq.RM := by
    rw [𝔖.D.toDomSeq_RM]; exact_mod_cast hRM
  have h₁ : 𝔖.D.toDomSeq.sc y ≤ 𝔖.D.toDomSeq.sc z + 1 :=
    𝔖.D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM' (x := z) (y := y)
      (hz.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le y)))
  have h₂ : 𝔖.D.spacingAt y ≤ S.L * 𝔖.D.spacingAt z := by
    change S.spacing (𝔖.D.toDomSeq.sc y) ≤ S.L * S.spacing (𝔖.D.toDomSeq.sc z)
    rw [← S.spacing_succ]
    exact S.spacing_monotone h₁
  have hy := 𝔖.D.spacingAt_pos y
  rw [le_div_iff₀ (pow_pos hy 2), mul_comm]
  calc 𝔖.D.spacingAt y ^ 2 * ‖𝔖.curlForm U A μ ν z‖
      ≤ (S.L * 𝔖.D.spacingAt z) ^ 2 * ‖𝔖.curlForm U A μ ν z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le h₂ 2) (norm_nonneg _)
    _ = (S.L : ℝ) ^ 2 * (𝔖.D.spacingAt z ^ 2 * ‖𝔖.curlForm U A μ ν z‖) := by ring
    _ ≤ (S.L : ℝ) ^ 2 * (2 * τ) :=
        mul_le_mul_of_nonneg_left (hW.sq_mul_norm_curlForm_le hτ μ ν z) (sq_nonneg _)
    _ = _ := by ring

/-- **The transports of the cut-off configuration** along a shortest path of a length of at most the spacing at
`y`, from a site near `y`, differ from those of `U` by `12Lτ|z' - z|₁/b(y)` at most. -/
theorem IsBaseRep.norm_Ad_hol_cutConfig_sub_le [NeZero N] {hG : G.LieInput}
    (hRM' : 2 * S.L ≤ R' * S.L ^ e') {βd τ : ℝ} (hτ : 0 ≤ τ) (hτL : S.L * τ ≤ 1 / 32) {U W : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W)
    {y z z' : Site S.size} {γ : List (Bond S.size)} (hz : dinf z y ≤ S.L ^ 𝔖.D'.toDomSeq.sc y)
    (hd : d1 z z' ≤ S.L ^ 𝔖.D'.toDomSeq.sc y) (hγ : IsShortest z z' γ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad ((𝔖.cutConfig U A).hol γ) Z - Ad (U.hol γ) Z‖ ≤
      12 * (S.L * τ) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc y) * ‖Z‖ := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 𝔖.D'.toDomSeq.sc y := ⟨_, rfl⟩
  rw [← hj] at hz hd ⊢
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := one_pos.trans_le hL
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos hL₀ j
  have h₀ := S.spacing_pos 0
  have hds : (d1 z z' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
  -- the form at a site near the path
  have hform : ∀ (μ : Fin 4) (p : Site S.size), d1 z p ≤ d1 z z' →
      ‖𝔖.cutForm A μ p‖ ≤ S.L * τ / (S.L : ℝ) ^ j := fun μ p hp ↦ by
    unfold LocalisedSetting.cutForm
    split_ifs with hY
    swap
    · rw [norm_zero]; positivity
    have hpy : dinf p y ≤ 2 * S.L ^ j := by
      have h₁ := dinf_triangle p z y
      have h₂ : dinf p z ≤ S.L ^ j := by
        rw [dinf_comm]; exact (dinf_le_d1 z p).trans (hp.trans hd)
      omega
    have hsc : j ≤ 𝔖.D'.toDomSeq.sc p + 1 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · omega
      · rw [hj]
        refine 𝔖.D'.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred (x := p) (y := y) ?_
        rw [𝔖.D'.toDomSeq_RM, ← hj]
        have h₁ : 2 * S.L ^ j ≤ R' * S.L ^ e' * S.L ^ (j - 1) := by
          have h₂ : S.L ^ j = S.L * S.L ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel h]
          rw [h₂, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hRM'
        exact_mod_cast hpy.trans h₁
    have h₁ := hW.unitNorm_le p hY.1
    unfold unitNorm at h₁
    have h₂ : 0 ≤ 𝔖.D.spacingAt p ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A i p‖ := by positivity
    have h₃ : 𝔖.D.spacingAt p * ‖A μ p‖ ≤ τ :=
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun κ ↦ A κ p) μ) (𝔖.D.spacingAt_pos p).le).trans
        (by linarith only [h₁, h₂])
    have h₄ : S.spacing 0 * (S.L : ℝ) ^ j ≤ S.L * 𝔖.D.spacingAt p := by
      have h₅ : S.spacing j ≤ S.L * S.spacing (𝔖.D'.toDomSeq.sc p) := by
        rw [← S.spacing_succ]; exact S.spacing_monotone hsc
      have h₆ : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := S.spacing_eq_pow_mul j
      have h₇ : S.spacing (𝔖.D'.toDomSeq.sc p) ≤ 𝔖.D.spacingAt p := 𝔖.spacingAt_le p
      have h₈ := mul_le_mul_of_nonneg_left h₇ hL₀.le
      linarith only [h₅, h₆, h₈]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le, le_div_iff₀ hLj]
    calc S.spacing 0 * ‖A μ p‖ * (S.L : ℝ) ^ j = S.spacing 0 * (S.L : ℝ) ^ j * ‖A μ p‖ := by ring
      _ ≤ S.L * 𝔖.D.spacingAt p * ‖A μ p‖ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)
      _ = S.L * (𝔖.D.spacingAt p * ‖A μ p‖) := by ring
      _ ≤ S.L * τ := mul_le_mul_of_nonneg_left h₃ hL₀.le
  have hY : ∀ b ∈ γ, ‖AverageHolo.Yb U (𝔖.cutForm A) b‖ ≤ S.L * τ / (S.L : ℝ) ^ j := fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    obtain ⟨p, μ, σ⟩ := b
    cases σ with
    | true => exact hform μ p (h₁ ▸ Nat.le_add_right _ _)
    | false =>
      change ‖-Ad (U μ (p - unit S.size μ))⁻¹ (𝔖.cutForm A μ (p - unit S.size μ))‖ ≤ _
      rw [norm_neg, G.opNorm_Ad (G.carrier.inv_mem (hU μ _))]
      exact hform μ _ (h₂ ▸ Nat.le_add_right _ _)
  have hε : S.L * τ / (S.L : ℝ) ^ j ≤ S.L * τ := div_le_self (by positivity) (one_le_pow₀ hL)
  have hlen : (γ.length : ℝ) = d1 z z' := by exact_mod_cast hγ.2.2
  have hprod : (d1 z z' : ℝ) * (S.L * τ / (S.L : ℝ) ^ j) ≤ S.L * τ := by
    rw [← mul_div_assoc, div_le_iff₀ hLj, mul_comm]
    exact mul_le_mul_of_nonneg_left hds (by positivity)
  have h := WalkFamilies.norm_Ad_hol_move_sub_le G U (𝔖.cutForm A) (ε := S.L * τ / (S.L : ℝ) ^ j)
    (by positivity) (hε.trans hτL) γ (fun b _ ↦ hU.val_mem b) hY
    (by rw [hlen]; linarith only [hprod, hτL]) Z
  refine h.trans_eq ?_
  rw [hlen]
  ring

/-- **The increments of `K` on the cube of a block** `y` (Core, `eq:base-curl-holder`), with the transports of the
configuration with the form cut off at `Y`. -/
theorem IsBaseRep.norm_curlForm_increment_le [NeZero N] {hG : G.LieInput} (hRM : S.L ≤ R * S.L ^ e)
    (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) {βd τ : ℝ} (hβ : 0 ≤ (1 + βd) / 2)
    (hβ₁ : (1 + βd) / 2 ≤ 1) (hτ : 0 ≤ τ) (hτL : S.L * τ ≤ 1 / 32) {U W : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (μ ν : Fin 4)
    {y z z' : Site S.size} {γ : List (Bond S.size)} (hz : dinf z y < S.L ^ 𝔖.D'.toDomSeq.sc y)
    (hz' : dinf z' y < S.L ^ 𝔖.D'.toDomSeq.sc y) (hne : z ≠ z')
    (hd : d1 z z' ≤ S.L ^ 𝔖.D'.toDomSeq.sc y) (hγ : IsShortest z z' γ) :
    ‖Ad ((𝔖.cutConfig U A).hol γ) (𝔖.curlForm U A μ ν z') - 𝔖.curlForm U A μ ν z‖ ≤
      ((d1 z z' : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc y) ^ ((1 + βd) / 2) *
        (6 * (S.L : ℝ) ^ 3 * τ / (𝔖.D.spacingAt y * 𝔖.D'.spacingAt y)) := by
  have hdiff := hW.norm_Ad_hol_cutConfig_sub_le hRM' hτ hτL hU hz.le hd hγ (𝔖.curlForm U A μ ν z')
  have hv := hW.norm_curlForm_le_of_near hRM hτ μ ν hz.le
  have hv' := hW.norm_curlForm_le_of_near hRM hτ μ ν hz'.le
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = (1 + βd) / 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 𝔖.D'.toDomSeq.sc y := ⟨_, rfl⟩
  have hinc := hW.gradIncrement_le
  rw [← hβd] at hβ hβ₁ hinc ⊢
  rw [← hj] at hz hz' hd hdiff ⊢
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := one_pos.trans_le hL
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos hL₀ j
  have ha := 𝔖.D.spacingAt_pos y
  have hb := 𝔖.D'.spacingAt_pos y
  have hba := 𝔖.spacingAt_le y
  have hds : (d1 z z' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
  -- the layer of `y` is not `0`, so that the cube lies in `Y`
  have hj₁ : 1 ≤ j := by
    by_contra h
    have h₁ : j = 0 := by omega
    rw [h₁, pow_zero] at hz hz'
    exact hne ((dinf_eq_zero.1 (Nat.lt_one_iff.1 hz)).trans (dinf_eq_zero.1 (Nat.lt_one_iff.1 hz')).symm)
  have hjk : j ≤ S.k := hj ▸ 𝔖.D'.toDomSeq.sc_le y
  have hRMR : (𝔖.D'.toDomSeq.L : ℝ) ≤ 𝔖.D'.toDomSeq.RM := by
    rw [𝔖.D'.toDomSeq_RM]
    exact_mod_cast (Nat.le_mul_of_pos_left S.L two_pos).trans hRM'
  have hsc : ∀ w, dinf w y < S.L ^ j → j ≤ 𝔖.D'.toDomSeq.sc w + 1 := fun w hw ↦ by
    rw [hj]
    exact 𝔖.D'.toDomSeq.sc_le_succ_of_dinf_le_pow hRMR (x := w) (y := y) (hj ▸ hw.le)
  have hYw : ∀ w, dinf w y < S.L ^ j → w ∈ 𝔖.Y := fun w hw ↦ by
    rcases Nat.lt_or_ge 1 j with h | h
    · have h₁ : w ∈ 𝔖.D'.Ω 1 :=
        (𝔖.D'.toDomSeq.mem_iff w 1).2 (by have := hsc w hw; omega)
      exact hcol w w h₁ (by simp)
    · have h₁ : j = 1 := le_antisymm h hj₁
      have h₂ : y ∈ 𝔖.D'.Ω 1 := (𝔖.D'.toDomSeq.mem_iff y 1).2 (by omega)
      rw [h₁, pow_one] at hw
      exact hcol w y h₂ (by omega)
  have hzY := hYw z hz
  have hzY' := hYw z' hz'
  have hzX' : z' ∈ 𝔖.X := 𝔖.Y_subset_X hzY'
  have hKz : 𝔖.curlForm U A μ ν z = D1 (S.spacing 0 : ℂ) U A μ ν z := ite_eq_left hzY
  have hKz' : 𝔖.curlForm U A μ ν z' = D1 (S.spacing 0 : ℂ) U A μ ν z' := ite_eq_left hzY'
  -- the power of the distance
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (d1 z z' : ℝ) / (S.L : ℝ) ^ j := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hq₁ : q ≤ 1 := by rw [hq]; exact (div_le_one hLj).2 hds
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = q ^ β := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := by rw [ht]; positivity
  have hqt : q ≤ t := by
    rw [ht]
    exact (Real.rpow_one q).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge_of_imp hq₀ hq₁ hβ₁
      (fun h₁ h₂ ↦ by simp at h₂))
  rw [← hq] at hdiff ⊢
  rw [← ht]
  -- the number `m = τ/(ab)`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = τ / (𝔖.D.spacingAt y * 𝔖.D'.spacingAt y) := ⟨_, rfl⟩
  have hm₀ : 0 ≤ m := by rw [hm]; positivity
  have ham : τ / 𝔖.D.spacingAt y ^ 2 ≤ m := by
    rw [hm, sq]
    exact div_le_div_of_nonneg_left hτ (mul_pos ha hb) (mul_le_mul_of_nonneg_left hba ha.le)
  have hval : 2 * (S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt y ^ 2 ≤ 2 * (S.L : ℝ) ^ 2 * m := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ham (by positivity)
  have hgoal : 6 * (S.L : ℝ) ^ 3 * τ / (𝔖.D.spacingAt y * 𝔖.D'.spacingAt y) = 6 * (S.L : ℝ) ^ 3 * m := by
    rw [hm, mul_div_assoc]
  rw [hgoal]
  -- the increment with the transports of `U`
  have hUinc : ‖Ad (U.hol γ) (𝔖.curlForm U A μ ν z') - 𝔖.curlForm U A μ ν z‖ ≤
      4 * (S.L : ℝ) ^ 3 * m * t := by
    by_cases hnear : d1 z z' ≤ S.L ^ 𝔖.D'.toDomSeq.sc z
    · have h₁ := hinc z hzY z' hzX' γ hγ hnear
      have hs := hsc z hz
      have haz : 𝔖.D.spacingAt y ≤ S.L * 𝔖.D.spacingAt z := by
        have hRMR' : (𝔖.D.toDomSeq.L : ℝ) ≤ 𝔖.D.toDomSeq.RM := by
          rw [𝔖.D.toDomSeq_RM]; exact_mod_cast hRM
        have h₂ : 𝔖.D.toDomSeq.sc y ≤ 𝔖.D.toDomSeq.sc z + 1 :=
          𝔖.D.toDomSeq.sc_le_succ_of_dinf_le_pow hRMR' (x := z) (y := y)
            (hz.le.trans (Nat.pow_le_pow_right S.L_pos (hj ▸ 𝔖.sc_le y)))
        change S.spacing (𝔖.D.toDomSeq.sc y) ≤ S.L * S.spacing (𝔖.D.toDomSeq.sc z)
        rw [← S.spacing_succ]
        exact S.spacing_monotone h₂
      have hbz : 𝔖.D'.spacingAt y ≤ S.L * 𝔖.D'.spacingAt z := by
        change S.spacing (𝔖.D'.toDomSeq.sc y) ≤ S.L * S.spacing (𝔖.D'.toDomSeq.sc z)
        rw [← S.spacing_succ]
        exact S.spacing_monotone (hj ▸ hs)
      have hqz : ((d1 z z' : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z) ^ β ≤ S.L * t := by
        have hLz : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z := pow_pos hL₀ _
        have h₂ : (d1 z z' : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z ≤ S.L * q := by
          rw [hq, ← mul_div_assoc, div_le_div_iff₀ hLz hLj]
          have h₃ : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z := by
            rw [← pow_succ']; exact pow_le_pow_right₀ hL hs
          calc _ ≤ (d1 z z' : ℝ) * (S.L * (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z) :=
                mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)
            _ = _ := by ring
        calc _ ≤ (S.L * q) ^ β := Real.rpow_le_rpow (by positivity) h₂ hβ
          _ = (S.L : ℝ) ^ β * t := by rw [Real.mul_rpow hL₀.le hq₀, ht]
          _ ≤ (S.L : ℝ) ^ (1 : ℝ) * t :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hβ₁) ht₀
          _ = _ := by rw [Real.rpow_one]
      have hg : gradIncrement U A z z' γ ≤ (S.L : ℝ) ^ 3 * m * t := by
        have hzz := mul_pos (𝔖.D.spacingAt_pos z) (𝔖.D'.spacingAt_pos z)
        have h₂ : gradIncrement U A z z' γ ≤ τ * (S.L * t) / (𝔖.D.spacingAt z * 𝔖.D'.spacingAt z) := by
          rw [le_div_iff₀ hzz, mul_comm]
          exact h₁.trans (mul_le_mul_of_nonneg_left hqz hτ)
        have h₃ : 1 / (𝔖.D.spacingAt z * 𝔖.D'.spacingAt z) ≤
            (S.L : ℝ) ^ 2 / (𝔖.D.spacingAt y * 𝔖.D'.spacingAt y) := by
          rw [div_le_div_iff₀ hzz (mul_pos ha hb), one_mul]
          calc _ ≤ (S.L * 𝔖.D.spacingAt z) * (S.L * 𝔖.D'.spacingAt z) :=
                mul_le_mul haz hbz hb.le (mul_nonneg hL₀.le (𝔖.D.spacingAt_pos z).le)
            _ = _ := by ring
        calc _ ≤ τ * (S.L * t) * (1 / (𝔖.D.spacingAt z * 𝔖.D'.spacingAt z)) := by
              rw [mul_one_div]; exact h₂
          _ ≤ τ * (S.L * t) * ((S.L : ℝ) ^ 2 / (𝔖.D.spacingAt y * 𝔖.D'.spacingAt y)) :=
              mul_le_mul_of_nonneg_left h₃ (by positivity)
          _ = _ := by rw [hm]; ring
      have hcomp : ∀ i : Fin 4 × Fin 4, ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A i z') -
          gradU (S.spacing 0 : ℂ) U A i z‖ ≤ gradIncrement U A z z' γ := fun i ↦
        norm_le_pi_norm (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A i z') -
          gradU (S.spacing 0 : ℂ) U A i z) i
      have hsplit : Ad (U.hol γ) (D1 (S.spacing 0 : ℂ) U A μ ν z') - D1 (S.spacing 0 : ℂ) U A μ ν z =
          (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A (μ, ν) z') - gradU (S.spacing 0 : ℂ) U A (μ, ν) z) -
          (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A (ν, μ) z') - gradU (S.spacing 0 : ℂ) U A (ν, μ) z) := by
        have h₂ : ∀ w, D1 (S.spacing 0 : ℂ) U A μ ν w =
          gradU (S.spacing 0 : ℂ) U A (μ, ν) w - gradU (S.spacing 0 : ℂ) U A (ν, μ) w := fun _ ↦ rfl
        rw [h₂, h₂, Ad_sub]
        abel
      rw [hKz, hKz', hsplit]
      refine (norm_sub_le _ _).trans ?_
      have h₂ : 0 ≤ (S.L : ℝ) ^ 3 * m * t := by positivity
      linarith only [hcomp (μ, ν), hcomp (ν, μ), hg, h₂]
    · -- the distance is comparable to the spacing at `y`
      have hs := hsc z hz
      have h₁ : 1 ≤ S.L * t := by
        have h₂ : (S.L : ℝ) ^ j ≤ S.L * d1 z z' := by
          have h₃ : S.L ^ j ≤ S.L * d1 z z' := by
            calc S.L ^ j ≤ S.L ^ (𝔖.D'.toDomSeq.sc z + 1) := Nat.pow_le_pow_right S.L_pos hs
              _ = S.L * S.L ^ 𝔖.D'.toDomSeq.sc z := pow_succ' _ _
              _ ≤ S.L * d1 z z' := Nat.mul_le_mul_left _ (by omega)
          exact_mod_cast h₃
        have h₃ : 1 ≤ S.L * q := by
          rw [hq, ← mul_div_assoc, one_le_div hLj]; exact h₂
        exact h₃.trans (mul_le_mul_of_nonneg_left hqt hL₀.le)
      have hhol : ‖Ad (U.hol γ) (𝔖.curlForm U A μ ν z')‖ = ‖𝔖.curlForm U A μ ν z'‖ :=
        G.opNorm_Ad (WalkFamilies.hol_mem_G G fun b _ ↦ hU.val_mem b) _
      refine (norm_sub_le _ _).trans ?_
      rw [hhol]
      have h₂ : 4 * (S.L : ℝ) ^ 2 * m * 1 ≤ 4 * (S.L : ℝ) ^ 2 * m * (S.L * t) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      calc _ ≤ 2 * (S.L : ℝ) ^ 2 * m + 2 * (S.L : ℝ) ^ 2 * m := add_le_add (hv'.trans hval) (hv.trans hval)
        _ = 4 * (S.L : ℝ) ^ 2 * m * 1 := by ring
        _ ≤ _ := h₂
        _ = _ := by ring
  -- the change of the transports
  have hchange : 12 * (S.L * τ) * q * ‖𝔖.curlForm U A μ ν z'‖ ≤ 2 * (S.L : ℝ) ^ 3 * m * t := by
    have h₁ : 12 * (S.L * τ) * q ≤ 1 * t :=
      mul_le_mul (by linarith only [hτL]) hqt hq₀ zero_le_one
    calc _ ≤ 1 * t * (2 * (S.L : ℝ) ^ 2 * m) :=
          mul_le_mul h₁ (hv'.trans hval) (norm_nonneg _) (by positivity)
      _ = 2 * (m * t) * (S.L : ℝ) ^ 2 := by ring
      _ ≤ 2 * (m * t) * (S.L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) (by positivity)
      _ = _ := by ring
  have hsum : Ad ((𝔖.cutConfig U A).hol γ) (𝔖.curlForm U A μ ν z') - 𝔖.curlForm U A μ ν z =
      (Ad ((𝔖.cutConfig U A).hol γ) (𝔖.curlForm U A μ ν z') - Ad (U.hol γ) (𝔖.curlForm U A μ ν z')) +
        (Ad (U.hol γ) (𝔖.curlForm U A μ ν z') - 𝔖.curlForm U A μ ν z) := by abel
  rw [hsum]
  refine (norm_add_le _ _).trans ((add_le_add (hdiff.trans hchange) hUinc).trans_eq ?_)
  ring

end CoreLean.WilsonLoop
