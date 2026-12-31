module

public import CoreLean.WilsonLoop.Core.BaseStepProduct
public import CoreLean.WilsonLoop.Core.ComparisonModulus
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.BoxFrameField

/-!
# Interior regularity of the difference in the common unit

Core, `lem:two-moves-comparison` and `eq:link-product`. Below the second
layer the bound for first differences suffices.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports LatticeKappa AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}
  {e R f P : ℕ} {he : e ≤ S.mT} {hf : f ≤ S.mT}
  {D : DomainSeq S e he R} {E : DomainSeq S f hf P}
  {T : Finset (Site S.size)} {x : Site S.size} {U V₂ : Config N S.size}
  {A H : Form1 N S.size} {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {β m : ℝ}

/-- The constant in the interior estimate in the common layer (`eq:link-product`). -/
def holderDecayCost (S : Scales) (β m : ℝ) : ℝ :=
  (InteriorSchauder.CI β + 2 * S.L) * ((S.L : ℝ) ^ 3 * m)

theorem holderDecayCost_nonneg (hβ : 0 < β) (hβ₁ : β < 1) (hm : 0 ≤ m) :
    0 ≤ holderDecayCost S β m := by
  have := InteriorSchauder.CI_nonneg hβ hβ₁
  unfold holderDecayCost
  positivity

/-- Estimate a single comparison field on the common layer, then reduce the unit. -/
theorem decayInterior [NeZero N] [NeZero R] {V : GField G S.size}
    (hRM : 4 * S.L ≤ R * S.L ^ e) (hm : 0 ≤ m) (hβ : 0 < β) (hβ₁ : β < 1)
    (hH : ∀ y, dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x → comparisonFieldSize V H (D.spacingAt y) y ≤ m)
    (hroom : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size)
    (hg : 2 ≤ D.toDomSeq.sc x →
      HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ D.toDomSeq.sc x))
    {j : ℕ} (hj : j ≤ D.toDomSeq.sc x) :
    IsLinkBound V.toConfig (S.spacing j) j β x H (holderDecayCost S β m) := by
  let s := (S.L : ℝ) ^ 3 * m
  have hL : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
  have hL₀ := one_pos.trans_le hL
  have hs : 0 ≤ s := by unfold s; positivity
  have hI := InteriorSchauder.CI_nonneg hβ hβ₁
  have hc : s ≤ holderDecayCost S β m :=
    le_mul_of_one_le_left hs (by linarith)
  have hloc (y) (hy : dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x) :
      comparisonFieldSize V H (D.spacingAt x) y ≤ s := by
    have hsc : D.toDomSeq.sc x ≤ D.toDomSeq.sc y + 1 := by
      by_cases hz : D.toDomSeq.sc x = 0
      · omega
      apply D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred
      have hp : S.L ^ D.toDomSeq.sc x = S.L * S.L ^ (D.toDomSeq.sc x - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hp, ← mul_assoc] at hy
      rw [D.toDomSeq_RM]
      exact_mod_cast hy.trans (Nat.mul_le_mul_right _ hRM)
    have h := comparisonFieldSize_mono V H (S.spacing_pos _).le (S.spacing_monotone hsc) y
    rw [Scales.spacing_succ] at h
    exact h.trans ((comparisonFieldSize_mul_le V H (S.spacing_pos _).le hL y).trans
      (mul_le_mul_of_nonneg_left (hH y hy) (by positivity)))
  have hb (z) (hz : d1 x z ≤ S.L ^ j) := hloc z (by
    rw [dinf_comm]
    have := (dinf_le_d1 x z).trans (hz.trans (Nat.pow_le_pow_right S.L_pos hj))
    omega)
  have ha := S.spacing_monotone hj
  have hp := S.spacing_pos j
  refine ⟨fun z hz ↦ (unitNorm_mono_unit hp.le ha).trans
    ((unitNorm_le_comparisonFieldSize _ _ (S.spacing_pos _).le _).trans
      ((hb z hz).trans hc)), fun z hz γ hγ ↦ ?_⟩
  rw [← sq]
  by_cases hhigh : 2 ≤ D.toDomSeq.sc x
  · have h := (hg hhigh).sq_mul_gradIncrement_le D hroom hβ hβ₁ hloc
      (hz.trans (Nat.pow_le_pow_right S.L_pos hj)) hγ
    refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2)
      gradIncrement_nonneg).trans h).trans ?_
    change _ ≤ (InteriorSchauder.CI β + 2 * S.L) * s * _
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  by_cases hzero : d1 x z = 0
  · rw [gradIncrement_of_d1_eq_zero hγ hzero, mul_zero]
    exact mul_nonneg (hs.trans hc) (by positivity)
  have hω : 1 / (S.L : ℝ) ≤ ((d1 x z : ℝ) / S.L ^ j) ^ β := by
    refine le_trans ?_ (Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast hz)) hβ₁.le)
    exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hzero)
      (by positivity) ((pow_le_pow_right₀ hL (by omega : j ≤ 1)).trans_eq (pow_one _))
  have bound (y) (hy : d1 x y ≤ S.L ^ j) (i : Fin 4 × Fin 4) :
      S.spacing j ^ 2 * ‖gradU (S.spacing 0 : ℂ) V.toConfig H i y‖ ≤ s :=
    (sq_mul_norm_Dfw_le_comparisonFieldSize V H hp.le y i.1 i.2).trans
      ((comparisonFieldSize_mono V H hp.le ha y).trans (hb y hy))
  refine le_trans (b := 2 * s) ?_ ?_
  · rw [gradIncrement, ← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (le_div_iff₀' (by positivity)).2 ?_
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, G.opNorm_Ad (V.isGField_toConfig.hol_mem γ), two_mul]
    exact add_le_add (bound z hz i) (bound x (by simp [d1_self]) i)
  · calc
      _ = 2 * S.L * s * (1 / (S.L : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hI) hs)
        hω (by positivity) (by positivity)

/-- The logarithm of the relative field before changing the background
(`lem:two-moves-comparison`). -/
theorem holderRelative [NeZero N] [NeZero R] {V : GField G S.size}
    {H₁ H₂ : Form1 N S.size} {d : ℝ}
    (hRM : 4 * S.L ≤ R * S.L ^ e) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : holderDecayCost S β m ≤ 1 / 256) (hs' : holderDecayCost S β d < 1 / 256)
    (h₁ : ∀ y, comparisonFieldSize V H₁ (D.spacingAt y) y ≤ m)
    (h₂ : ∀ y, dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x →
      comparisonFieldSize V (H₂ - H₁) (D.spacingAt y) y ≤ d)
    (hroom : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size)
    (hg : 2 ≤ D.toDomSeq.sc x →
      HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ D.toDomSeq.sc x)) :
    IsLinkBound V.toConfig (D.spacingAt x) (D.toDomSeq.sc x) β x
      (movedForm (S.spacing 0) H₂ (-H₁)) (1024 * holderDecayCost S β d) := by
  have a := decayInterior hRM hm hβ hβ₁ (fun y _ ↦ h₁ y) hroom hg le_rfl
  have b := decayInterior hRM hd hβ hβ₁ h₂ hroom hg le_rfl
  have hk := holderDecayCost_nonneg (S := S) hβ hβ₁ hd
  have zero : movedForm (S.spacing 0) H₁ (-H₁) = 0 := by
    funext μ y
    simp only [movedForm_apply, Pi.neg_apply, smul_neg, psi_eq_Log,
      BakerCampbellHausdorff.exp_mul_exp_neg ℂ, LogM_one, smul_zero, Pi.zero_apply]
  have small (y) (hy : d1 x y ≤ S.L ^ D.toDomSeq.sc x) := (a.1 y hy).trans hs
  have neg (y) (hy : d1 x y ≤ S.L ^ D.toDomSeq.sc x) :
      unitNorm V.toConfig (-H₁) (D.spacingAt x) y ≤ 1 / 128 := by
    rw [unitNorm_neg]
    exact (small y hy).trans (by norm_num)
  constructor
  · intro y hy
    have hu := holderShift_unit V.isGField_toConfig (small y hy) (neg y hy) (b.1 y hy) hs'
    rw [add_comm H₁, sub_add_cancel, zero, unitNorm_zero] at hu
    exact hu.trans (by linarith only [hk])
  · intro z hz γ hγ
    have h := a.2 z hz γ hγ
    rw [← sq] at h
    have H := holderShift_increment V.isGField_toConfig hβ₁.le b hs' (fun y hy ↦ small y (hy.trans hz)) (fun y hy ↦ neg y (hy.trans hz)) hz hγ
      (h := 2 * holderDecayCost S β m) (by
        rw [gradIncrement_neg, mul_assoc (2 : ℝ), two_mul]
        exact add_le_add h h)
    rw [add_comm H₁, sub_add_cancel, zero, gradIncrement_zero, mul_zero, zero_add,
      ← mul_assoc (512 * _)] at H
    rw [DomainSeq.spacingAt, ← sq]
    exact H.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hk, mul_le_mul_of_nonneg_left hs hk]) (by positivity))

end CoreLean.WilsonLoop

end
