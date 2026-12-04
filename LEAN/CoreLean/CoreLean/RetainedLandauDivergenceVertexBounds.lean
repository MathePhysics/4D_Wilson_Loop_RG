import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.LandauConstants

/-! The weighted local value part of the divergence-form vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

set_option maxRecDepth 4096 in
/-- On the two-site neighborhood used by the vertex, fine spacings change
by at most one layer and determining weights by at most six weight units. -/
theorem landau_near_weight_spacing {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (x z : Fine) (hNear : Blocks.d1 x z ≤ 2) :
    landauSiteWeight w x ≤ Real.exp (6 * ρ) * landauSiteWeight w z ∧
      vectorBlockSpacing S x ≤ (S.L : ℝ) * vectorBlockSpacing S z := by
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let RM := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL₁ : (1 : ℝ) ≤ S.L := by linarith
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by dsimp only [RM]; nlinarith only [hRM, hL]
  have hRpos : 0 < RM := S.RMS_pos
  have hNear' : (Blocks.dinf x z : ℝ) < 3 * (S.L : ℝ)^S.toDomSeq.sc x := by
    have h := (Blocks.dinf_le_d1 x z).trans hNear
    have h' : (Blocks.dinf x z : ℝ) ≤ 2 := by exact_mod_cast h
    have hPow : (1 : ℝ) ≤ (S.L : ℝ)^S.toDomSeq.sc x := one_le_pow₀ hL₁
    linarith
  have hDist : S.dF x z ≤ 2 := by
    have h := dF_le_near S hRM' x z hNear'
    refine h.trans ((div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hL₁)).trans ?_)
    exact_mod_cast hNear
  have hCenter : dB S (center x) (center z) ≤ 6 := by
    change S.dF (bc S.toDomSeq x) (bc S.toDomSeq z) ≤ _
    have hx := dF_bc_le S x
    have hz := dF_bc_le S z
    have h₁ := S.dF_triangle (bc S.toDomSeq x) x (bc S.toDomSeq z)
    have h₂ := S.dF_triangle x z (bc S.toDomSeq z)
    rw [S.dF_comm (bc S.toDomSeq x) x] at h₁
    linarith
  constructor
  · have hExp : ρ * dB S (center x) (center z) ≤ 6 * ρ := by
      rw [mul_comm (6 : ℝ) ρ]
      exact mul_le_mul_of_nonneg_left hCenter hρ
    exact (hw.2 _ _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExp) (hw.1 _).le)
  have hRatio : S.dF x z / RM < 1 := by
    apply (div_lt_iff₀ hRpos).2
    linarith
  have hSc : S.toDomSeq.sc x ≤ S.toDomSeq.sc z + 1 := by
    by_contra! h
    have hNat : S.toDomSeq.sc z + 2 ≤ S.toDomSeq.sc x := by omega
    have hReal : (S.toDomSeq.sc z : ℝ) + 2 ≤ S.toDomSeq.sc x := by exact_mod_cast hNat
    have hDiff := (le_abs_self ((S.toDomSeq.sc x : ℝ) - S.toDomSeq.sc z)).trans
      (sc_sub_le_dF S x z)
    change (S.toDomSeq.sc x : ℝ) - S.toDomSeq.sc z ≤ 1 + S.dF x z / RM at hDiff
    linarith
  unfold vectorBlockSpacing
  calc
    _ ≤ a0 S * (S.L : ℝ)^(S.toDomSeq.sc z + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ hSc) (a0_pos S).le
    _ = _ := by rw [pow_succ]; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
-- Apply the checked local commutator estimate before canceling the output weight and spacing.
/-- The value term in clause (iii) from the scaled envelopes of the
current and the scalar gauge response at each tested bond. -/
theorem landauMtilde_weighted_of_envelopes (V : Config N (SequenceAverages.N0 S))
    (K : TwoForms) (ψ : Scalars) (p : Forms) (lam : Scalars)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {EL Bg LR γ n : ℝ}
    (hEL : 1 ≤ EL) (hBg : 0 ≤ Bg) (hLR : 0 ≤ LR) (hγ : 0 ≤ γ) (hn : 0 ≤ n)
    (hTr : ∀ (i : Fin 4) (x : Fine) (b : Bool) (Z : Mat), ‖Ad (V.val ⟨x, i, b⟩) Z‖ ≤ 2 * ‖Z‖)
    (hLocal : ∀ x : Fine,
      let a := vectorBlockSpacing S x
      let M := EL * γ * a⁻¹^2
      let F := EL * Bg * LR * n / landauSiteWeight w x
      (∀ i, ‖p i x‖ ≤ EL * γ * a⁻¹^3) ∧
      (∀ ν μ, ‖K ν μ x‖ ≤ M ∧ ‖K ν μ (x - unit _ ν)‖ ≤ M) ∧
      (∀ μ, ‖ψ x‖ ≤ M ∧ ‖ψ (x + unit _ μ)‖ ≤ M) ∧
      ‖lam x‖ ≤ F ∧
      ∀ i, ‖Dfw (aC S) V i lam x‖ ≤ F * a⁻¹ ∧ ‖Dbw (aC S) V i lam x‖ ≤ F * a⁻¹) :
    landauValueNorm w (-3) (mTilde (aC S) V K ψ p (landauDivergenceCurrent V K ψ p) lam) ≤
      3 * 400 * (EL^3 * (1 + Bg) * (1 + LR)) * γ * n := by
  refine landauValueNorm_le w (-3) _ fun μ x => ?_
  let a := vectorBlockSpacing S x
  let M := EL * γ * a⁻¹^2
  let F := EL * Bg * LR * n / landauSiteWeight w x
  let z := landauSiteWeight w x
  have hz : 0 < z := hw _
  have ha : 0 < a := vectorBlockSpacing_pos S x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hFine : a0 S ≤ a :=
    le_mul_of_one_le_right (a0_pos S).le (one_le_pow₀ hL)
  have hAbs : ‖aC S‖ = a0 S := by
    change ‖(a0 S : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hLam : a0 S * (F * a⁻¹) ≤ F := by
    calc
      _ ≤ a * (F * a⁻¹) := mul_le_mul_of_nonneg_right hFine (by positivity)
      _ = F * (a * a⁻¹) := by ring
      _ = F := by rw [mul_inv_cancel₀ ha.ne', mul_one]
  obtain ⟨hp, hK, hψ, hlam, hdiff⟩ := hLocal x
  have hToken := norm_mTilde_le (aC S) (aC_ne S) V K ψ p lam μ x
    (hp μ) hlam (fun ν _ => (hdiff ν).2) (hdiff μ).1 (fun ν _ => hK ν μ) (hψ μ)
    (fun ν _ => hTr ν x false) (hTr μ x true)
  have hRaw :
      ‖mTilde (aC S) V K ψ p (landauDivergenceCurrent V K ψ p) lam μ x‖ ≤
        264 * EL^2 * Bg * LR * γ * n / z * a⁻¹^3 := by
    refine hToken.trans ?_
    change 66 * ((EL * γ * a⁻¹^3) * (F + ‖aC S‖ * (F * a⁻¹)) +
      (M + M) * (F * a⁻¹)) ≤ _
    rw [hAbs]
    calc
      _ ≤ 66 * ((EL * γ * a⁻¹^3) * (F + F) + (M + M) * (F * a⁻¹)) := by
        gcongr
      _ = _ := by dsimp only [F, M, z]; ring
  have hΘ : EL^2 * Bg * LR ≤ EL^3 * (1 + Bg) * (1 + LR) := by
    have hPow : EL^2 ≤ EL^3 := pow_le_pow_right₀ hEL (by norm_num)
    exact mul_le_mul (mul_le_mul hPow (by linarith) hBg (by positivity))
      (by linarith) (by positivity) (by positivity)
  change z * a ^ (-(-3 : ℝ)) * ‖mTilde (aC S) V K ψ p
    (landauDivergenceCurrent V K ψ p) lam μ x‖ ≤ _
  rw [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ z * a^3 * (264 * EL^2 * Bg * LR * γ * n / z * a⁻¹^3) :=
      mul_le_mul_of_nonneg_left hRaw (by positivity)
    _ = 264 * (EL^2 * Bg * LR) * γ * n * ((z * z⁻¹) * (a * a⁻¹)^3) := by ring
    _ ≤ _ := by
      rw [mul_inv_cancel₀ hz.ne', mul_inv_cancel₀ ha.ne', one_pow, one_mul, mul_one]
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΘ hγ) hn
      calc
        _ = 264 * ((EL^2 * Bg * LR) * γ * n) := by ring
        _ ≤ 264 * ((EL^3 * (1 + Bg) * (1 + LR)) * γ * n) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
        _ ≤ (3 * 400) * ((EL^3 * (1 + Bg) * (1 + LR)) * γ * n) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring

end

end CoreLean.WalkLocal
