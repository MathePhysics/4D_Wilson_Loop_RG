import CoreLean.RetainedKernelInverseCore
import CoreLean.RetainedKernelInverseLayer

/-! The two physical instances of the inverse-entry lemma. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SmallFieldBlocks SequenceIndex BlockFormDirichlet
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

/-- The determining-site exponential sum with the slack retained
from the geometric-series proof. -/
theorem retainedKernel_sum_centers_half {δ : ℝ} (hδ : 0 < δ)
    (hRM : S.toContSeq.r1 (1 / 2) (δ / 2) ≤ RM[S]) (y : Bp S) :
    ∑ z : Bp S, Real.exp (-(δ / 4 * dB S y z)) ≤ S.toContSeq.c1 (1 / 2) (δ / 2) / 2 := by
  let k (z : Tor (ellT S.L S.mT)) := Real.exp (-((1 / 2 : ℝ) * (δ / 2) *
    S.toContSeq.dd (S.ef y.val) z))
  have h : (∑ z ∈ S.toContSeq.BF, k z) ≤ S.toContSeq.c1 (1 / 2) (δ / 2) / 2 :=
    S.toContSeq.summation_half_c1 (by norm_num) (by positivity) hRM ((S.mem_detB_iff y.val).1 y.property)
  rw [← S.sum_detB_ef k, ← Finset.sum_coe_sort (detB S.toDomSeq)] at h
  have hRate : (1 / 2 : ℝ) * (δ / 2) = δ / 4 := by ring
  simpa only [k, hRate, dB, S.dF_eq] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- Both index sets have the required four-times-c₁ row bound.
/-- The inverse-entry bound with the manuscript rate and coefficient on
determining-site subsets and on the positive layer bonds. -/
theorem retained_kernel_inverse {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) :
    RetainedKernelInverseTheorem hG S := by
  constructor
  · intro X
    letI : Fintype X := Fintype.ofFinite X
    apply retained_kernel_inverse_of_rows hG (fun c : X => c.val)
    intro δ hδ _ hRM c
    have hSub : (∑ p : X, Real.exp (-(δ / 4 * dB S c.val p.val))) ≤
        ∑ p : Bp S, Real.exp (-(δ / 4 * dB S c.val p)) :=
      Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
        (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => (Real.exp_pos _).le)
    have h := hSub.trans (retainedKernel_sum_centers_half hδ hRM c.val)
    have hC : 0 ≤ S.toContSeq.c1 (1 / 2) (δ / 2) :=
      zero_le_one.trans (S.toContSeq.one_le_c1 (by norm_num) (by positivity))
    exact h.trans (by linarith only [hC])
  · intro hL ΩD
    have hL' : S.L ≤ S.R * S.L ^ S.mM := by
      exact_mod_cast (show (S.L : ℝ) ≤ RM[S] from by
        linarith only [hL, (Nat.cast_nonneg (α := ℝ) S.L)])
    apply retained_kernel_inverse_of_rows hG (fun c : retainedLayerBonds S ΩD => layerInitialCenter c.val)
    intro δ hδ _ hRM c
    let k (p : Bp S) := Real.exp (-(δ / 4 * dB S (layerInitialCenter c.val) p))
    calc
      _ ≤ 8 * ∑ p : Bp S, k p :=
        retainedKernel_sum_layer_first_end hL' k (fun _ => (Real.exp_pos _).le)
      _ ≤ 8 * (S.toContSeq.c1 (1 / 2) (δ / 2) / 2) :=
        mul_le_mul_of_nonneg_left (retainedKernel_sum_centers_half hδ hRM (layerInitialCenter c.val))
          (by norm_num)
      _ = _ := by ring

end

end CoreLean.WalkLocal
