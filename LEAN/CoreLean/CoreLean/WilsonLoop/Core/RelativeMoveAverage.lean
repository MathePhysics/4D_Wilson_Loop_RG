module

public import CoreLean.NearCancellationR
public import CoreLean.PairOperators
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.ComplexAverage

/-!
# The average of a move of a complex configuration

Core, `prop:relative-average-order`(vi), at a base `W = e^{iA}U` near a gauge field instead of a gauge field: the average of `e^{iH}W` is `e^{iY}M^n(W)` with `Y` of the size of `H`, uniformly in `A`.  This is used in the proof of `prop:third-configuration`, "Boundary
bonds", where the average of the third configuration is that of the gauged move `𝒢(𝐇₁; c₂)` of the second one.  The exponent of the average is holomorphic along `z ↦ e^{izH}W`, and the lemma of Schwarz gives the factor `‖H‖`.

* `exists_complexAverage_moveC_moveC_eq`: **the average of a move of a complex configuration**.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N : ℕ} {G : GaugeGroup N}

/-- **The average of a move of a complex configuration** (Core, `prop:relative-average-order`(vi) with the lemma of Schwarz): there are `c > 0` and `K ≥ 0`, depending on `G` and `L` only, with the following property.  Let `U` be a gauge field with plaquettes at most
`α (a₀/a_n)²`, `α ≤ c`, on the blocks of a bond `b` of `T^{(n)}`, and `A`, `H` forms with values in `𝔤^c` and `L^n‖A‖ ≤ c`, `L^n‖H‖ ≤ t ≤ c` on the bonds of these blocks.  Then `M^n(e^{iH}e^{iA}U)(b) = e^{iY}M^n(e^{iA}U)(b)` with `Y` in `𝔤^c` and `‖Y‖ ≤ Kt`. -/
theorem exists_complexAverage_moveC_moveC_eq [NeZero N] (hG : G.LieInput) (hGm : IsClosed G.mats) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {S : Scales}, S.blockRadius = h → 2 ≤ S.mT → ∀ {n : ℕ} {hn : n ≤ S.k} {U : GField G S.size} {A H : Form1 N S.size} {b : Fin 4 × Site (S.cellNum n)} {α t : ℝ}, 0 ≤ α → α ≤ c → t ≤ c →
      S.PlaqLeOnBlocks hn b U α → (∀ d ∈ bondsIn (S.bondCells hn b), A d.1 d.2 ∈ G.lieC ∧ H d.1 d.2 ∈ G.lieC) → S.NormLeOnBlocks hn b A c → S.NormLeOnBlocks hn b H t →
      ∃ Y ∈ G.lieC, ‖Y‖ ≤ K * t ∧ S.complexAverage n hn (moveC (moveC U.toConfig A) H) b.1 b.2 = expU (Complex.I • Y) * S.complexAverage n hn (moveC U.toConfig A) b.1 b.2 := by
  obtain ⟨c₁, hc₁, K, hK, hexp⟩ := exists_isAverageExponent (G := G) hGm hh
  obtain ⟨c, hc, hcc, hc32, hcK⟩ : ∃ c : ℝ, 0 < c ∧ 3 * c ≤ c₁ ∧ c ≤ 1 / 64 ∧ K * (3 * c) ≤ 1 / 64 := by
    refine ⟨min (c₁ / 3) (1 / (192 * (K + 1))), by positivity, by linarith [min_le_left (c₁ / 3) (1 / (192 * (K + 1)))], ?_, ?_⟩
    · refine (min_le_right _ _).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    · have h₁ := min_le_right (c₁ / 3) (1 / (192 * (K + 1)))
      have h₂ := (le_div_iff₀ (by positivity)).1 h₁
      have h₃ : 0 ≤ min (c₁ / 3) (1 / (192 * (K + 1))) := by positivity
      nlinarith only [h₂, h₃]
  refine ⟨c / 2, 18 * K, by positivity, by positivity, ?_⟩
  intro S hS hmT n hn U A H b α t hα hαc htc hU hm hA hH
  have ht₀ : 0 ≤ t := hH.nonneg
  have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (Nat.one_le_cast.2 S.L_pos)
  rcases ht₀.eq_or_lt with rfl | ht
  · -- the form vanishes on the blocks
    refine ⟨0, (G.lieCSubmodule hG).zero_mem, by simp, ?_⟩
    rw [smul_zero, expU_zero, one_mul]
    refine Scales.complexAverage_congr fun d hd ↦ ?_
    have h₁ := hH d.1 d.2 (mem_bondsIn.1 hd).1 (mem_bondsIn.1 hd).2
    have h₂ : H d.1 d.2 = 0 := norm_le_zero_iff.1 (by nlinarith only [h₁, hLn, norm_nonneg (H d.1 d.2)])
    rw [moveC, h₂, smul_zero, expU_zero, one_mul]
  have hpsi {u v : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) (huv : ‖u z‖ + ‖v z‖ < Real.log 2) : AnalyticAt ℂ (fun z ↦ psi (u z) (v z)) z :=
    AnalyticAt.comp₂ (h := fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦ psi w.1 w.2) (analyticOnNhd_psi (u z, v z) huv) hu hv
  -- the exponent of the composed move along the complex line of `H`
  classical
  obtain ⟨X, hX⟩ : ∃ X : ℂ → Form1 N S.size, ∀ z μ x, X z μ x = if (μ, x) ∈ bondsIn (S.bondCells hn b) then psi (z • H μ x) (A μ x) else 0 := ⟨_, fun _ _ _ ↦ rfl⟩
  have hR : 1 < c / t := (one_lt_div ht).2 (by linarith)
  have hz {z : ℂ} (hz : z ∈ ball (0 : ℂ) (c / t)) {d} (hd : d ∈ bondsIn (S.bondCells hn b)) : (S.L : ℝ) ^ n * ‖z • H d.1 d.2‖ ≤ c ∧ (S.L : ℝ) ^ n * ‖A d.1 d.2‖ ≤ c := by
    have h₁ := hH d.1 d.2 (mem_bondsIn.1 hd).1 (mem_bondsIn.1 hd).2
    have h₂ : ‖z‖ * t ≤ c := ((lt_div_iff₀ ht).1 (mem_ball_zero_iff.1 hz)).le
    refine ⟨?_, (hA d.1 d.2 (mem_bondsIn.1 hd).1 (mem_bondsIn.1 hd).2).trans (by linarith)⟩
    rw [norm_smul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg z)).trans h₂
  have hle {v : Matrix (Fin N) (Fin N) ℂ} (hv : (S.L : ℝ) ^ n * ‖v‖ ≤ c) : ‖v‖ ≤ c := (le_mul_of_one_le_left (norm_nonneg v) hLn).trans hv
  have hE {z : ℂ} (hzb : z ∈ ball (0 : ℂ) (c / t)) : IsAverageExponent G S n hn U.toConfig (X z) b (K * (3 * c)) := by
    refine hexp hS hmT hα (by linarith) hcc hU (fun d hd ↦ ?_) fun ν x hx hx' ↦ ?_
    · obtain ⟨h₁, h₂⟩ := hz hzb hd
      rw [hX, ite_eq_left hd]
      exact psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem z (hm d hd).2) (hm d hd).1 (by linarith [hle h₁]) (by linarith [hle h₂])
    · have hd : (ν, x) ∈ bondsIn (S.bondCells hn b) := mem_bondsIn.2 ⟨hx, hx'⟩
      obtain ⟨h₁, h₂⟩ := hz hzb hd
      rw [hX, ite_eq_left hd]
      have h₃ := norm_psi_le_mul (X := z • H ν x) (Y := A ν x) (by linarith [hle h₁, hle h₂])
      have h₄ := mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hLn)
      linarith
  have hXd {z : ℂ} (hzb : z ∈ ball (0 : ℂ) (c / t)) : AnalyticAt ℂ X z := by
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    simp only [hX]
    by_cases hd : (μ, x) ∈ bondsIn (S.bondCells hn b)
    · simp only [ite_eq_left hd]
      obtain ⟨h₁, h₂⟩ := hz hzb hd
      exact hpsi (u := fun z ↦ z • H μ x) (v := fun _ ↦ A μ x) (analyticAt_id.smul analyticAt_const) analyticAt_const (by linarith [hle h₁, hle h₂, Real.log_two_gt_d9])
    · simp only [ite_eq_right hd]
      exact analyticAt_const
  obtain ⟨f, hf⟩ : ∃ f : ℂ → Matrix (Fin N) (Fin N) ℂ, ∀ z, f z = S.averageExponent n hn U.toConfig (X z) b := ⟨_, fun _ ↦ rfl⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (c / t) := mem_ball_self (by positivity)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (c / t) := by simpa using hR
  have hfn {z : ℂ} (hzb : z ∈ ball (0 : ℂ) (c / t)) : ‖f z‖ ≤ K * (3 * c) := hf z ▸ (hE hzb).norm_le
  have hfm {z : ℂ} (hzb : z ∈ ball (0 : ℂ) (c / t)) : f z ∈ G.lieC := hf z ▸ (hE hzb).mem_lieC
  have hfd {z : ℂ} (hzb : z ∈ ball (0 : ℂ) (c / t)) : AnalyticAt ℂ f z := by
    rw [funext hf]
    exact (hE hzb).analyticAt.comp (hXd hzb)
  have hs := PairOperators.schwarz_difference (f := fun z ↦ psi (f z) (-f 0)) (B := 9 * K * c) hR
    (fun z hzb ↦ (hpsi (u := f) (v := fun _ ↦ -f 0) (hfd hzb) analyticAt_const (by rw [norm_neg]; linarith [hfn hzb, hfn h0, Real.log_two_gt_d9])).differentiableAt.differentiableWithinAt)
    fun z hzb ↦ (norm_psi_le_mul (by rw [norm_neg]; linarith [hfn hzb, hfn h0])).trans (by rw [norm_neg]; linarith [hfn hzb, hfn h0])
  simp only [psi_neg_self, sub_zero] at hs
  refine ⟨psi (f 1) (-f 0), psi_mem_lieC hG (hfm h1) ((G.lieCSubmodule hG).neg_mem (hfm h0)) (by linarith [hfn h1]) (by rw [norm_neg]; linarith [hfn h0]), hs.trans (le_of_eq (by field_simp; ring)), ?_⟩
  -- the two averages
  have hav {z : ℂ} (hzb : z ∈ ball (0 : ℂ) (c / t)) : S.complexAverage n hn (moveC (moveC U.toConfig A) (z • H)) b.1 b.2 = expU (Complex.I • f z) * S.complexAverage n hn U.toConfig b.1 b.2 := by
    rw [hf z, ← (hE hzb).complexAverage_eq]
    refine Scales.complexAverage_congr fun d hd ↦ ?_
    obtain ⟨h₁, h₂⟩ := hz hzb hd
    simp only [moveC, Pi.smul_apply]
    rw [hX, ite_eq_left hd, ← mul_assoc]
    congr 1
    ext1
    rw [Units.val_mul, expU_val, expU_val, expU_val, exp_I_psi (by linarith [hle h₁, hle h₂, Real.log_two_gt_d9])]
  have e₁ := hav h1
  have e₀ := hav h0
  have hz₀ : moveC (moveC U.toConfig A) ((0 : ℂ) • H) = moveC U.toConfig A := by
    funext μ x
    simp only [moveC, zero_smul, Pi.zero_apply, smul_zero, expU_zero, one_mul]
  rw [one_smul] at e₁
  rw [hz₀] at e₀
  have hp : expU (Complex.I • psi (f 1) (-f 0)) = expU (Complex.I • f 1) * (expU (Complex.I • f 0))⁻¹ := by
    rw [CoreLean.expU_inv, ← smul_neg]
    ext1
    rw [Units.val_mul, expU_val, expU_val, expU_val, exp_I_psi (by rw [norm_neg]; linarith [hfn h1, hfn h0, Real.log_two_gt_d9])]
  rw [e₁, e₀, hp]
  group

end CoreLean.WilsonLoop

end
