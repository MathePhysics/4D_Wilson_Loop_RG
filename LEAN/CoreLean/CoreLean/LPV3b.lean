module

public import CoreLean.RetainedPairSpace
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(vi), LPV3b: the walk condition and the comparison of the numbers `M_⋆`

* The block size `M` of the setting satisfies `M ≥ (20 + 2R_W)LM_w` (`blockSize_condition`, the first condition of
  `eq:block-size`).
* `M_⋆` formed with `M₁ = L^{m₁}` is at most `(1 + L^{m₁})` times `M_⋆` formed with any `M₁'`, both being at least
  `(2R_W + 20)LM_w ≥ 2`.
* `vi_walk_condition`, `mstar_compare`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

theorem vi_walk_condition {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {mw RW : ℕ}
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) :
    (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM := by
  have h := (Q.block.blockSize_condition Q.isBlock).1
  rw [Q.block_Mw, hMw, Q.block_RW, hRW, Q.block_L] at h
  have h2 : ((20 + 2 * (RW : ℝ)) * S.L) * (S.L : ℝ) ^ mw ≤ ((S.L ^ S.mM : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans h
  exact_mod_cast h2

theorem mstar_compare (L RW mw m₁ m₁' : ℕ) (hL : 1 ≤ L) :
    (2 * RW + 20) * (L : ℝ) * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m₁ ≤
      (1 + (L : ℝ) ^ m₁) * ((2 * RW + 20) * (L : ℝ) * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m₁') := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hX : 2 ≤ (2 * RW + 20) * (L : ℝ) * (L : ℝ) ^ mw := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ mw := one_le_pow₀ hL1
    have h2 : (20 : ℝ) ≤ (2 * RW + 20) * (L : ℝ) := by
      have : (0 : ℝ) ≤ RW := by positivity
      nlinarith
    nlinarith
  have hA : (0 : ℝ) ≤ (L : ℝ) ^ m₁ := by positivity
  have hB : (0 : ℝ) ≤ 2 * (L : ℝ) ^ m₁' := by positivity
  nlinarith

end RetainedSmallField
end CoreLean

end
