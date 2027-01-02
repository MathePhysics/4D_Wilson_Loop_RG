module

import CoreLean.WilsonLoop.Core.ComponentFactor
import CoreLean.WilsonLoop.Core.ScalesShift
public import CoreLean.WilsonLoop.Proof.StoppedDensityRate
import CoreLean.WilsonLoop.Proof.StoppedLayers

/-!
# The action difference on young layers

## Main definitions

`Label.layerMeshSum` weights every determining point by a power of the fine spacing
in units of its layer, as in Supplement `eq:two-minima`.

## Main statements

* `Label.layerMeshSum_eq_sum` restricts the sum to the orders of the label.
* `StoppingTerms.ComponentHistory.layerMeshSum_le_of_young` bounds this sum by an
  exponentially small multiple of the combined volume `N_q⁴ + P`.
* `StoppingTerms.ComponentHistory.abs_action_sub_le_of_young` combines the two assumed
  bounds of `eq:two-minima` at the smaller exponent.

## Implementation notes

The label may stop before the last scale of the cube system. Above the stopping order
the domains are empty. Below the birth threshold the domains are full, so a nonempty
layer can precede that threshold by at most one order.

For the action estimate in `prop:two-run-stopping`, one can choose a single constant
covering both `F + B` and the individual action bound, and any positive decay rate
at most `min b d * log 2 / 2`. This choice is uniform when the two budgets are uniform.

## References

Core `eq:layers`, Supplement `prop:two-minima`, `eq:two-minima`, `prop:two-run-stopping`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- The full layer sum of Supplement `eq:two-minima`, with exponent `b` on the
ratio of spacings and layers as in Core `eq:layers`. -/
def layerMeshSum (d : Label C n) (b : ℝ) : ℝ :=
  ∑ m : Fin (C.k + 1), (#(d.toDomainSeq.layer m (Nat.le_of_lt_succ m.isLt)) : ℝ) *
    (C.spacing 0 / C.spacing m) ^ b

/-- Only orders through `n` contribute to Supplement `eq:two-minima` for a label of
order `n`, including when `n = 0` or `n < C.k` (Core `eq:layers`). -/
theorem layerMeshSum_eq_sum (d : Label C n) (b : ℝ) :
    d.layerMeshSum b = ∑ m : Fin (n + 1),
      (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) *
        (C.spacing 0 / C.spacing m) ^ b := by
  let e := Fin.castLEEmb (Nat.succ_le_succ d.ord_le)
  refine (Fintype.sum_of_injective e e.injective _ _ (fun m hm ↦ ?_) (fun _ ↦ rfl)).symm
  have hmn : n < m.val := by
    by_contra! h
    exact hm ⟨⟨m, Nat.lt_succ_of_le h⟩, rfl⟩
  have hempty : d.toDomainSeq.layer m (Nat.le_of_lt_succ m.isLt) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    have hz' := (mem_sdiff.1 (d.toDomainSeq.mem_layer.1 hz)).1
    rw [d.toDomainSeq_Ω, d.Ω_of_lt _ hmn] at hz'
    exact notMem_empty _ hz'
  simp [hempty]

/-- The smaller exponent in Supplement `eq:two-minima` bounds both layer sums,
since every ratio of spacings is at most one. -/
theorem layerMeshSum_antitone (d : Label C n) : Antitone d.layerMeshSum := by
  intro a b hab
  unfold layerMeshSum
  refine sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos (C.spacing_pos 0) (C.spacing_pos m))
    (C.spacing_zero_div_le_one m) hab

end Label

/-- At orders at least `K / 2`, the mesh power in Supplement `eq:two-minima` decays
exponentially in `K`, uniformly in the block size (Core `eq:spacings`). -/
theorem Scales.spacing_zero_div_spacing_rpow_le_exp (C : Scales) {K m : ℕ}
    (hm : K ≤ 2 * m) {b : ℝ} (hb : 0 ≤ b) :
    (C.spacing 0 / C.spacing m) ^ b ≤ Real.exp (-(b * Real.log 2 / 2) * K) := by
  have hL : (2 : ℝ) ≤ C.L := by exact_mod_cast C.one_lt_L
  have hlog : Real.log 2 ≤ Real.log C.L := Real.log_le_log (by norm_num) hL
  have hm' : (K : ℝ) ≤ 2 * m := by exact_mod_cast hm
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [Real.rpow_def_of_pos (div_pos (C.spacing_pos 0) (C.spacing_pos m)),
    C.spacing_zero_div_spacing, Real.log_inv, Real.log_pow, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hm' (mul_nonneg hb hlog₂),
    mul_le_mul_of_nonneg_left hlog (mul_nonneg hb (Nat.cast_nonneg m))]

namespace StoppingTerms.ComponentHistory

variable {W : ℂ} {L n j K : ℕ} {A : StoppingTerms W L n} {H : A.ComponentHistory}
  {i : A.expansion.Index} (S : ComparisonScales)

/-- In Supplement `prop:two-run-stopping`, every nonempty layer of a young term
lies in the second half of the orders through `K`. -/
theorem le_two_mul_of_layer_nonempty (hK : n + j = K) (hj : 4 * (j + 1) ≤ S.intervalLength K)
    (hy : H.IsYoung (n - S.youngDepth K) i) {m : ℕ} (hm : m ≤ n)
    (hne : ((A.label i).toDomainSeq.layer m (hm.trans (A.label i).ord_le)).Nonempty) :
    K ≤ 2 * m := by
  have hlength := S.eight_mul_intervalLength_le K
  have hl : K - S.intervalLength K + S.intervalLength K = K := by omega
  have hbirth := H.le_of_layer_nonempty S hK hl hy hm hne
  omega

/-- The sum of Supplement `eq:two-minima` on a young term is exponentially small
in `K` per unit of the volume `N_q⁴ + P` of `prop:two-run-stopping`. -/
theorem layerMeshSum_le_of_young (hK : n + j = K) (hj : 4 * (j + 1) ≤ S.intervalLength K)
    (hy : H.IsYoung (n - S.youngDepth K) i) {b : ℝ} (hb : 0 < b) :
    (A.label i).layerMeshSum b ≤ Real.exp (-(b * Real.log 2 / 2) * K) *
      ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) := by
  rw [Label.layerMeshSum_eq_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.sum_card_layer_le_totalVolume i)
    (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun m _ ↦ ?_
  have hm := Nat.le_of_lt_succ m.isLt
  rcases ((A.label i).toDomainSeq.layer m (hm.trans (A.label i).ord_le)).eq_empty_or_nonempty
    with h | h
  · simp [h]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (A.cubeSystem.spacing_zero_div_spacing_rpow_le_exp
      (le_two_mul_of_layer_nonempty S hK hj hy hm h) hb.le) (by positivity)

/-- The action difference in Supplement `prop:two-run-stopping`. Assumed here are
the same-lattice gap `hgap` and the blocking artefact `hart` (expected from
`eq:two-minima` with `V` the average of the second minimum). The fields enter
only through these two inequalities. -/
theorem abs_action_sub_le_of_young (hK : n + j = K) (hj : 4 * (j + 1) ≤ S.intervalLength K)
    (hy : H.IsYoung (n - S.youngDepth K) i) {N : ℕ} [NeZero N] {G : GaugeGroup N}
    {m : ℕ} [NeZero m] (U V : Config N A.cubeSystem.size) (W' : GField G m)
    {b d F B : ℝ} (hb : 0 < b) (hd : 0 < d) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hgap : |(action V).re - (action U).re| ≤ F * (A.label i).layerMeshSum b)
    (hart : ‖action V - action W'.toConfig‖ ≤ B * (A.label i).layerMeshSum d) :
    |(action W'.toConfig).re - (action U).re| ≤
      (F + B) * Real.exp (-(min b d * Real.log 2 / 2) * K) *
        ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) := by
  have hart' : |(action V).re - (action W'.toConfig).re| ≤ B * (A.label i).layerMeshSum d := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hart
  have hmesh := layerMeshSum_le_of_young S hK hj hy (lt_min hb hd)
  have hmono := (A.label i).layerMeshSum_antitone
  rw [abs_sub_comm, mul_assoc, add_mul]
  refine (abs_sub_le _ (action V).re _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact hgap.trans (mul_le_mul_of_nonneg_left ((hmono (min_le_left b d)).trans hmesh) hF)
  · exact hart'.trans (mul_le_mul_of_nonneg_left ((hmono (min_le_right b d)).trans hmesh) hB)

end StoppingTerms.ComponentHistory

end CoreLean.WilsonLoop
