module

public import CoreLean.RAF28
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The rows `ΛB` of a form at scale `n`

The constraint field `𝔟 = ΛB` (`constraintRowL`) is `a_c⁻¹B(b)` at the rows `c` of the layer `n` and `0` at the others:
* `constraintRow_mem_lie`: it is `𝔤`-valued for `𝔤`-valued `B` (`a_c⁻¹` is real);
* `layerNorm_constraintRow_le`: its layer norm (the weight `a_c`) is at most `‖B‖`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`ΛB` is `𝔤`-valued for `𝔤`-valued `B`.** -/
theorem constraintRow_mem_lie (S : SeqDom) (n : ℕ) {Ω : Set (Tor (ellT S.L S.mT))} {B : Form1 N (nn (hS S) S.mT S.k n)}
    (hB : ∀ μ x, B μ x ∈ G.lie) (c : retainedLayerBonds (oldSeq S n) Ω) :
    constraintRowL S n B c ∈ G.lie := by
  rw [show constraintRowL S n B c = _ from constraintRowL_apply S n B c]
  split_ifs
  · rw [← Complex.ofReal_inv]; exact G.smul_mem_lie (hB _ _) _
  · exact G.zero_mem_lie

/-- **The layer norm of `ΛB` is at most `‖B‖`.** -/
theorem layerNorm_constraintRow_le (S : SeqDom) (n : ℕ) {Ω : Set (Tor (ellT S.L S.mT))} (B : Form1 N (nn (hS S) S.mT S.k n)) :
    retainedLinearisingLayerNorm (S := oldSeq S n) Ω (fun _ => 1) (constraintRowL S n B) ≤ ‖B‖ := by
  refine (retainedLinearisingLayerNorm_le (S := oldSeq S n) Ω (fun _ => 1) _ (norm_nonneg B)).2 fun c => ?_
  have hac := LBond.ac_pos c.val
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
  rw [show constraintRowL S n B c = _ from constraintRowL_apply S n B c]
  split_ifs
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hac, ← mul_assoc,
      mul_inv_cancel₀ hac.ne', one_mul]
    exact (norm_le_pi_norm (B _) _).trans (norm_le_pi_norm B _)
  · rw [norm_zero, mul_zero]
    exact norm_nonneg B


/-- **`‖B'(B̃)‖ ≤ (1 + K)‖B̃‖ + K((1 + K)‖B̃‖)²`**, `K = 2L³C_ul`, where `(1 + K)‖B̃‖ ≤ a₇`. -/
theorem norm_Bprime_quad {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hj : j < k) (hrM : 0 < rM) (B : Form1 N (nn h m k j))
    (hB : (1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖ ≤ a7 h rM) :
    ‖Bprime σ B‖ ≤ (1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖ +
      2 * Lr h ^ 3 * Cul h rM * ((1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖) ^ 2 := by
  have hL := Lr_pos h
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have hC := norm_Cmap_le σ hh hm hj hrM B
  have hCa : ‖σ.Cmap B‖ ≤ a7 h rM := hC.trans hB
  have hD := (coord_linearising_ii_props σ hh hm hj hrM).2.2.2.1 (σ.Cmap B) hCa
  have hH := norm_hmap_le σ hh hm hj hrM (M := Cul h rM * ‖σ.Cmap B‖ ^ 2) (by positivity) (fun c _ => hD c)
  unfold Bprime
  calc ‖σ.Cmap B - σ.hmap (Dset σ (a7 h rM) (σ.Cmap B))‖
      ≤ ‖σ.Cmap B‖ + ‖σ.hmap (Dset σ (a7 h rM) (σ.Cmap B))‖ := norm_sub_le _ _
    _ ≤ (1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖ + 2 * Lr h ^ 3 * (Cul h rM * ‖σ.Cmap B‖ ^ 2) := add_le_add hC hH
    _ ≤ (1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖ +
        2 * Lr h ^ 3 * Cul h rM * ((1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖) ^ 2 := by
      have h2 : ‖σ.Cmap B‖ ^ 2 ≤ ((1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hC 2
      linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Lr h ^ 3 * Cul h rM by positivity)]

end RetainedUnit
end CoreLean
