module

public import CoreLean.NearKernelCompare
public import CoreLean.CoverInfinite

@[expose] public section

/-! # The size of the coefficient `β(𝐄)`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`: "`|β(𝐄)| ⩽ C₉E₀Σ_ne^{−δ₄|n|_∞}|n|_∞² ⩽ CM^{10}K₀²E₀`".

For a coefficient `P` with `|P(b, b')| ⩽ Ce^{−ρ|b − b'|_∞/a_j}`, the number `β(P) = Σ_xP_{12}(x)n_1(x)n_2(x)`
(`polBeta`) is at most `C(4/ρ)²(2/(1 − e^{−ρ/8}))⁴`: `|n_1(x)n_2(x)| ⩽ |x|_∞²`, `t²e^{−ρt} ⩽ (4/ρ)²e^{−ρt/2}`
(`sq_exp_le`), and the lattice sum of `e^{−ρ|x|_∞/2}` (`Blocks.sum_exp_dinf_le`).
* `sq_exp_le`, `polBeta_le`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- `t²e^{−ρt} ⩽ (4/ρ)²e^{−ρt/2}`. -/
lemma sq_exp_le {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-(ρ * t)) ≤ (4 / ρ) ^ 2 * Real.exp (-(ρ / 2 * t)) := by
  have h1 : t ≤ 4 / ρ * Real.exp (ρ * t / 4) := by
    have h := Real.add_one_le_exp (ρ * t / 4)
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [Real.exp_pos (ρ * t / 4)]
  have h2 : t ^ 2 ≤ (4 / ρ) ^ 2 * Real.exp (ρ * t / 2) := by
    have e : Real.exp (ρ * t / 2) = Real.exp (ρ * t / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ ht h1 2
  calc t ^ 2 * Real.exp (-(ρ * t)) ≤ (4 / ρ) ^ 2 * Real.exp (ρ * t / 2) * Real.exp (-(ρ * t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (4 / ρ) ^ 2 * Real.exp (-(ρ / 2 * t)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **`|β(P)| ⩽ C(4/ρ)²(2/(1 − e^{−ρ/8}))⁴`** for a coefficient with the decay `Ce^{−ρ|b − b'|_∞/a_j}`. -/
theorem polBeta_le (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hdec : ∀ b b' : LBond (zoneT S Q univ j hj),
      ‖P b b'‖ ≤ C * Real.exp (-(ρ * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)))) :
    ‖Cover.polBeta S Q hj P‖ ≤ C * (4 / ρ) ^ 2 * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 := by
  have hsp := sp_pos' (S := S) j
  have hterm : ∀ x : Site (nn (hS S) S.mT S.k j),
      ‖polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))‖ ≤
        C * (4 / ρ) ^ 2 * Real.exp (-(ρ / 2 * (Blocks.dinf 0 x : ℝ))) := fun x => by
    have hd : dist (zoneBond S Q hj 0 1).val.2.1 (zoneBond S Q hj x 2).val.2.1 / sp S.L S.k j =
        (Blocks.dinf 0 x : ℝ) := by
      show dist (levelPoint S j 0) (levelPoint S j x) / sp S.L S.k j = _
      rw [RetainedUnit.dist_levelPoint S hj, mul_div_cancel_right₀ _ hsp.ne']
    have hP := hdec (zoneBond S Q hj 0 1) (zoneBond S Q hj x 2)
    rw [hd] at hP
    have hnc : ∀ i, |(nc x i : ℝ)| ≤ (Blocks.dinf 0 x : ℝ) := fun i => by
      have h := Blocks.cd_le_dinf x 0 i
      rw [Blocks.dinf_comm, Pi.zero_apply, sub_zero] at h
      have e : |(nc x i : ℝ)| = (Blocks.cd (x i) : ℝ) := by
        unfold nc Blocks.cd; rw [Nat.cast_natAbs, Int.cast_abs]
      rw [e]; exact_mod_cast h
    have hprod : ‖((nc x 1 : ℂ) * (nc x 2 : ℂ))‖ ≤ (Blocks.dinf 0 x : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast, sq]
      exact mul_le_mul (hnc 1) (hnc 2) (abs_nonneg _) (by positivity)
    rw [norm_mul]
    calc ‖polK S Q hj P 1 2 x‖ * ‖((nc x 1 : ℂ) * (nc x 2 : ℂ))‖
        ≤ C * Real.exp (-(ρ * (Blocks.dinf 0 x : ℝ))) * (Blocks.dinf 0 x : ℝ) ^ 2 :=
          mul_le_mul hP hprod (norm_nonneg _) (by positivity)
      _ = C * ((Blocks.dinf 0 x : ℝ) ^ 2 * Real.exp (-(ρ * (Blocks.dinf 0 x : ℝ)))) := by ring
      _ ≤ C * ((4 / ρ) ^ 2 * Real.exp (-(ρ / 2 * (Blocks.dinf 0 x : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sq_exp_le hρ (by positivity)) hC
      _ = C * (4 / ρ) ^ 2 * Real.exp (-(ρ / 2 * (Blocks.dinf 0 x : ℝ))) := by ring
  unfold Cover.polBeta
  calc ‖∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))‖
      ≤ ∑ x, ‖polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ x : Site (nn (hS S) S.mT S.k j), C * (4 / ρ) ^ 2 * Real.exp (-(ρ / 2 * (Blocks.dinf 0 x : ℝ))) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = C * (4 / ρ) ^ 2 * ∑ x : Site (nn (hS S) S.mT S.k j), Real.exp (-(ρ / 2 * (Blocks.dinf 0 x : ℝ))) := by
        rw [Finset.mul_sum]
    _ ≤ C * (4 / ρ) ^ 2 * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 :=
        mul_le_mul_of_nonneg_left (Blocks.sum_exp_dinf_le 0 (by positivity)) (by positivity)

end RetainedSmallField
end CoreLean

end
