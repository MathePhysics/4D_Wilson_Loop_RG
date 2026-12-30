module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ExplicitConditions
public import Mathlib.Analysis.Complex.ExponentialBounds
public import CoreLean.WilsonLoop.Core.LinkSource
public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The reaction at a determining point

Core, `lem:kept-anchors`(ii) and `lem:anchor-reaction`. The move of the
argument is estimated separately from the sources in the treated components.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SmallFieldBlocks Real

variable {N : ℕ} {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}

/-- The estimate at a quarter of the rate from the proof of `lem:anchor-reaction`.
A jump by one layer costs at most four, using `lem:factor-field` for the radii.
The constant four is at most `2L²`. -/
theorem LocalisedSetting.weightedUnitNorm_quarter [NeZero R]
    {U : Config N S.size} {A : Form1 N S.size} {x : Site S.size} {δ B : ℝ}
    {ρ : ℕ → ℝ} {n m : ℕ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hρ : ∀ i, 0 ≤ ρ i) (hmono : ∀ i ≤ m, ρ i ≤ ρ m) (hgr : RadiusGrowth ρ)
    (hr : log 4 ≤ δ / 4 * (R * (S.L : ℝ) ^ e))
    (hx : 𝔖.D.toDomSeq.sc x = m)
    (hA : ∀ z ∈ 𝔖.plusSites, let j := 𝔖.D.toDomSeq.sc z
      unitNorm U A (𝔖.D.spacingAt z) z ≤ B * 2⁻¹ ^ (n - j) * ρ j) :
    𝔖.weightedUnitNorm (δ / 4) U A x ≤ 4 * (B * 2⁻¹ ^ (n - m) * ρ m) := by
  have hρm := hρ m
  refine (weightedUnitNorm_le_iff (by positivity)).2 fun z hz ↦ ?_
  let j := 𝔖.D.toDomSeq.sc z
  have hd := 𝔖.D'.siteDist_nonneg x z
  have hpow : (2⁻¹ : ℝ) ^ (n - j) ≤ 2 ^ (j - m) * 2⁻¹ ^ (n - m) := by
    rw [inv_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀
      (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hj : ρ j ≤ 2 ^ (j - m) * ρ m := by
    rcases le_or_gt j m with h | h
    · simpa [Nat.sub_eq_zero_of_le h] using hmono j h
    · exact (hgr m j h).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (by norm_num)) hρm)
  have hdist : (4 : ℝ) ^ (j - m) ≤ 4 * exp (δ / 4 * 𝔖.D'.siteDist x z) := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 4), ← exp_nat_mul, ← exp_add, exp_le_exp]
    rcases le_or_gt j m with hm | hm
    · rw [Nat.sub_eq_zero_of_le hm, Nat.cast_zero, zero_mul]
      exact add_nonneg (log_nonneg (by norm_num)) (by positivity)
    have he := (le_abs_self _).trans (𝔖.D.abs_sc_sub_sc_le z x)
    rw [hx, 𝔖.D.siteDist_comm z x] at he
    rw [Nat.cast_sub hm.le]
    have h₀ := mul_le_mul_of_nonneg_right he (log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    have h₁ := mul_le_mul_of_nonneg_left
      (DomainSeq.siteDist_le_of_Ω_subset 𝔖.Ω_subset x z) (show 0 ≤ δ / 4 by positivity)
    have hs : 0 < (R : ℝ) * (S.L : ℝ) ^ e := DomainSeq.sep_pos
    have h₂ := (div_le_iff₀ hs).2 (show log 4 * 𝔖.D.siteDist x z ≤
        δ / 4 * 𝔖.D.siteDist x z * (R * (S.L : ℝ) ^ e) by
      linarith only [mul_le_mul_of_nonneg_right hr (𝔖.D.siteDist_nonneg x z)])
    rw [mul_div_assoc] at h₂
    rw [exp_log (by norm_num : (0 : ℝ) < 4)]
    unfold j
    linarith only [h₀, h₁, h₂]
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  refine (hA z hz).trans ?_
  calc
    _ ≤ B * (2 ^ (j - m) * 2⁻¹ ^ (n - m)) * (2 ^ (j - m) * ρ m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hB) hj (hρ j) (by positivity)
    _ = 4 ^ (j - m) * (B * 2⁻¹ ^ (n - m) * ρ m) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hdist (by positivity :
      0 ≤ B * (2⁻¹ : ℝ) ^ (n - m) * ρ m)).trans_eq (by ring)

/-- The contribution of the move of the argument to the anchor reaction.
The inner estimate uses `eq:anchor-move`. The outer one uses the source
at a quarter of the flow rate. -/
theorem LocalisedSetting.weightedUnitNorm_anchor [NeZero R] {U : Config N S.size} {A : Form1 N S.size}
    {x y : Site S.size} {δ D d K Θ B : ℝ} {a : ℕ}
    (hδ : 0 ≤ δ) (hK : 0 < K) (hΘ : 0 ≤ Θ) (hd : 𝔖.D.siteDist y x ≤ d)
    (hnear : ∀ z ∈ 𝔖.plusSites, 𝔖.D.siteDist y z < D →
      unitNorm U A (𝔖.D.spacingAt z) z ≤ (1 / (64 * K)) * Θ * 4⁻¹ ^ a)
    (hquarter : 𝔖.weightedUnitNorm (δ / 4) U A x ≤ B)
    (hD : K * (exp (-(δ / 4 * (D - d))) * B) ≤ 1 / 512 * Θ * 2⁻¹ ^ a) :
    K * 𝔖.weightedUnitNorm (δ / 2) U A x ≤ 1 / 32 * Θ * 2⁻¹ ^ a := by
  rw [← le_div_iff₀' hK]
  refine (weightedUnitNorm_le_iff (by positivity)).2 fun z hz ↦ ?_
  have hn := unitNorm_nonneg (U := U) (c := A) (x := z) (𝔖.D.spacingAt_pos z).le
  by_cases h : 𝔖.D.siteDist y z < D
  · have hw := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (show 0 ≤ δ / 2 by positivity)) (𝔖.D'.siteDist_nonneg x z))
    refine ((mul_le_of_le_one_left hn hw).trans (hnear z hz h)).trans ?_
    have hp : (4⁻¹ : ℝ) ^ a ≤ 2⁻¹ ^ a :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / (64 * K) * Θ)).trans ?_
    rw [le_div_iff₀ hK]
    have e : 1 / (64 * K) * Θ * (2⁻¹ : ℝ) ^ a * K =
        1 / 64 * Θ * 2⁻¹ ^ a := by field_simp
    rw [e]
    gcongr
    norm_num
  · have h₁ := (weightedUnitNorm_le_iff (weightedUnitNorm_nonneg.trans hquarter)).1 hquarter z hz
    have h₂ : D - d ≤ 𝔖.D'.siteDist x z := by
      linarith only [not_lt.mp h, hd, 𝔖.D.siteDist_triangle y x z,
        DomainSeq.siteDist_le_of_Ω_subset 𝔖.Ω_subset x z]
    have h₃ : exp (-(δ / 2) * 𝔖.D'.siteDist x z) ≤
        exp (-(δ / 4 * (D - d))) * exp (-(δ / 4) * 𝔖.D'.siteDist x z) := by
      rw [← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left h₂ hδ]
    refine (mul_le_mul_of_nonneg_right h₃ hn).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ?_
    rw [le_div_iff₀' hK]
    exact hD.trans (by gcongr; norm_num)

/-- At a determining point the normalising gauge of the base is trivial.
The third bound of `eq:flow` then costs at most `cg` times the source. -/
theorem LocalisedSetting.IsCollarFlow.anchorFlow [NeZero N] {G : GaugeGroup N}
    {hG : G.LieInput} {ν : FlowNumbers} {Cfl cg : ℝ} {Cβ : ℝ → ℝ}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t τ₀ m : ℝ} {I : FlowArgument N S}
    {Y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I Y g) (hδ : 0 ≤ ν.rate)
    (hc : 0 ≤ cg) {x : Site S.size} (hx : x ∈ 𝔖.Y) (hg : I.gauge x = 1)
    (hm : ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = bc 𝔖.D'.toDomSeq x →
      𝔖.linkSource ν.rate ν.βd (U.extend 1).toConfig I.move I.exponent z ≤ m) :
    ‖(g x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ cg * m := by
  have h₁ := h.norm_gauge_sub_one_le x hx m fun z hz he ↦
    (weightedUnitNorm_add_dataNorm_le_linkSource hδ).trans (hm z hz he)
  rw [hg, inv_one, mul_one] at h₁
  have hm₀ := linkSource_nonneg.trans (hm x hx rfl)
  exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc
    ((div_le_one (𝔖.D.spacingAt_pos _)).2 (𝔖.spacingAt_le _))) hm₀)

/-- The product of the three collar transformations at an anchor, with the
component term omitted by taking `E = 0` for the plain chain. -/
theorem anchorReaction {g₃ g₂ g₁ : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {ε Θ E : ℝ} {a : ℕ} (hε : ε ≤ 1 / 16)
    (h₃ : ‖(g₃ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε)
    (h₂ : ‖(g₂ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε)
    (h₁ : ‖(g₁ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε)
    (hs : 8 * ε ≤ 1 / 32 * Θ * 2⁻¹ ^ a + E) :
    AnchorBound (g₃⁻¹ * g₂⁻¹ * g₁⁻¹) (1 / 32 * Θ * 2⁻¹ ^ a + E) := by
  have he := (norm_nonneg _).trans h₁
  have hi : ε ≤ 1 / 2 := by linarith only [hε]
  have hb : (1 + 2 * ε) * (1 + 2 * ε) * (1 + 2 * ε) - 1 ≤ 8 * ε := by
    linarith only [mul_le_mul_of_nonneg_right hε he,
      mul_le_mul_of_nonneg_right hε (sq_nonneg ε), he]
  have hle : ε ≤ 2 * ε := by linarith only [he]
  constructor
  · exact (norm_mul_mul_sub_one_le (Units.norm_inv_sub_one_le_two_mul _ h₃ hi)
      (Units.norm_inv_sub_one_le_two_mul _ h₂ hi)
      (Units.norm_inv_sub_one_le_two_mul _ h₁ hi)).trans (hb.trans hs)
  · rw [show (g₃⁻¹ * g₂⁻¹ * g₁⁻¹)⁻¹ = g₁ * g₂ * g₃ by group]
    exact (norm_mul_mul_sub_one_le (h₁.trans hle) (h₂.trans hle)
      (h₃.trans hle)).trans (hb.trans hs)

/-- The numerical age estimate in `lem:anchor-reaction`, including the first
age. The factor `exp (-(a-1))` absorbs the square root in `lem:factor-field`. -/
theorem anchorReaction_age {a : ℕ} (ha : 1 ≤ a) {β ρₙ ρₘ : ℝ}
    (hβ : (1 + β) ^ 2 ≤ 2) (hm : 0 ≤ ρₘ) (hg : ρₙ ≤ (1 + β) * √a * ρₘ) :
    exp (-((a : ℝ) - 1)) * ρₙ ≤ 4 * 2⁻¹ ^ a * ρₘ := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  have he : 3 / 2 ≤ (exp 1 / 2) ^ 2 := by
    nlinarith only [exp_one_gt_d9]
  have hs : ∀ k : ℕ, 2 * (k : ℝ) + 4 ≤ 4 * ((exp 1 / 2) ^ 2) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.cast_succ]
      exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) k] :
        2 * ((k : ℝ) + 1) + 4 ≤ (2 * k + 4) * (3 / 2)) (mul_le_mul ih he (by norm_num) (by positivity))
  have h : (1 + β) * √((t : ℝ) + 1) ≤ 2 * (exp 1 / 2) ^ t := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm t, pow_mul]
    linarith only [hs t, mul_le_mul_of_nonneg_right hβ (show 0 ≤ (t : ℝ) + 1 by positivity)]
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [Nat.cast_succ, add_sub_cancel_right, exp_neg, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (exp_pos _)).2 (h.trans_eq ?_)) hm
  rw [div_pow, ← exp_nat_mul, mul_one, pow_succ, inv_pow]
  ring

/-- The last assertion of `lem:anchor-reaction`. Here `B` includes the
factor `exp (δ' d_L / 2)`, and `r` denotes `R_n M - 1`. -/
theorem anchorReaction_room {a : ℕ} (ha : 1 ≤ a) {β ρₙ ρₘ δ M r d B c : ℝ}
    (hβ : (1 + β) ^ 2 ≤ 2) (hm : 0 ≤ ρₘ) (hg : ρₙ ≤ (1 + β) * √a * ρₘ)
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hM : 4 ≤ 27 * δ * M)
    (hd : r / 2 + 27 / 2 * M * ((a : ℝ) - 1) ≤ d)
    (hroom : 128 * B * exp (-(δ / 4 * r)) ≤ c * ρₙ)
    {k : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hk : AnchorBound k (1 / 32 * (c * ρₘ) * 2⁻¹ ^ a + B * exp (-(δ / 2 * d)))) :
    AnchorBound k (1 / 16 * (c * ρₘ) * 2⁻¹ ^ a) := by
  have h₀ : 0 ≤ (a : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast ha)
  have h₁ : exp (-(δ / 2 * d)) ≤ exp (-(δ / 4 * r)) * exp (-((a : ℝ) - 1)) := by
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd hδ, mul_le_mul_of_nonneg_right hM h₀]
  have h₂ := mul_le_mul_of_nonneg_right hroom (exp_pos (-((a : ℝ) - 1))).le
  have h₃ := mul_le_mul_of_nonneg_left (anchorReaction_age ha hβ hm hg) hc
  exact AnchorBound.mono (by linarith only [mul_le_mul_of_nonneg_left h₁ hB, h₂, h₃]) hk

/-- The source bound near an anchor, for the actual weighted supremum.
The set of components may be empty, in which case `KZ = 0`.
The number `D` has the lower bound of `eq:anchor-constants`. -/
theorem LocalisedSetting.anchorReaction_sources [NeZero R]
    {U : Config N S.size} {A : Form1 N S.size} {x y : Site S.size} {δ ε K KZ D d t : ℝ}
    {ρ : ℕ → ℝ} {n m : ℕ} {c B : ℝ} (hδ : 0 < δ)
    (hK : 0 < K) (hc : 0 < c) (hB : 0 < B)
    (hρ : ∀ i, 0 ≤ ρ i) (hmono : ∀ i ≤ m, ρ i ≤ ρ m) (hgr : RadiusGrowth ρ)
    (hr : log 4 ≤ δ / 4 * (R * (S.L : ℝ) ^ e))
    (hx : 𝔖.D.toDomSeq.sc x = m) (hd : 𝔖.D.siteDist y x ≤ d)
    (hD : log (2048 * B * K / c) ≤ δ / 4 * (D - d))
    (hA : ∀ z ∈ 𝔖.plusSites, let j := 𝔖.D.toDomSeq.sc z
      unitNorm U A (𝔖.D.spacingAt z) z ≤ B * 2⁻¹ ^ (n - j) * ρ j)
    (hnear : ∀ z ∈ 𝔖.plusSites, 𝔖.D.siteDist y z < D →
      unitNorm U A (𝔖.D.spacingAt z) z ≤ (1 / (64 * K)) * (c * ρ m) * 4⁻¹ ^ (n - m))
    {T : Finset (Site S.size)} (ht : ∀ z ∈ T, t ≤ 𝔖.D.siteDist y z)
    {f : ℝ} (hf : ∀ l : ℝ, (∀ z ∈ T, l ≤ 𝔖.D.siteDist x z) →
      f ≤ 𝔖.weightedUnitNorm (δ / 2) U A x + KZ * exp (-(ε / 2 * l))) :
    K * f ≤ 1 / 32 * (c * ρ m) * 2⁻¹ ^ (n - m) +
      K * KZ * exp (ε / 2 * d) * exp (-(ε / 2 * t)) := by
  have hρm := hρ m
  have hq := weightedUnitNorm_quarter hδ.le hB.le hρ hmono hgr hr hx hA
  have hD' := exp_le_exp.mpr hD
  rw [exp_log (by positivity), div_le_iff₀ hc] at hD'
  have he : K * (exp (-(δ / 4 * (D - d))) * (4 * (B * 2⁻¹ ^ (n - m) * ρ m))) ≤
      1 / 512 * (c * ρ m) * 2⁻¹ ^ (n - m) := by
    rw [exp_neg, ← mul_assoc, mul_comm K, mul_assoc, inv_mul_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hD'
      (show 0 ≤ (2⁻¹ : ℝ) ^ (n - m) * ρ m by positivity)]
  have hw := weightedUnitNorm_anchor hδ.le hK (mul_nonneg hc.le hρm) hd hnear hq he
  have h₁ := hf (t - d) fun z hz ↦ by
    linarith only [ht z hz, 𝔖.D.siteDist_triangle y x z, hd]
  refine (mul_le_mul_of_nonneg_left h₁ hK.le).trans ?_
  rw [mul_add, show -(ε / 2 * (t - d)) = ε / 2 * d + -(ε / 2 * t) by ring, exp_add]
  exact add_le_add hw (le_of_eq (by ring))

end CoreLean.WilsonLoop

end
