module

public import CoreLean.MW2e3

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the locality of `Δ^{(2)}_w`

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10433): the entry `(Δ^{(2)}_wA)(b)` is
formed from `𝖢^{(2)}(e_b Z, A)(c)` at the bonds `c` with `w(c) ≠ 0` and `b` in the support of `c`, and `𝖢^{(2)}(·,·)(c)`
reads its arguments on that support (`C2_congr_support`). So `Δ^{(2)}_wA` depends on `A` on the supports of these bonds
only (`delta2w_congr`), and its entries vanish off them (`delta2w_entry_zero`). The support of `c` lies within `2L^{j(c)}`
of `c₋` (`support_dinf`).
* `delta2w_congr`, `delta2w_entry_zero`, `support_dinf`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **`Δ^{(2)}_wA` depends on `A` on the supports of the bonds with `w(c) ≠ 0` only.** -/
lemma delta2w_congr (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (U : Config N (SequenceAverages.N0 S))
    (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (h2 : ∀ c, w c ≠ 0 → ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (A A' : Form1 N (SequenceAverages.N0 S))
    (hA : ∀ c, w c ≠ 0 → ∀ b ∈ WalkLocal.layerAverageSupport S c, A b.2 b.1 = A' b.2 b.1) :
    delta2w U w A = delta2w U w A' := by
  have hnd := pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S) (SequenceAverages.a0_pos S)
  have key : ∀ X, pairForm1 (aC S) X (delta2w U w A) = pairForm1 (aC S) X (delta2w U w A') := by
    intro X
    have hL : pairLB S N w (C2 S (fun _ => True) logM U X A) = pairLB S N w (C2 S (fun _ => True) logM U X A') := by
      simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : w c = 0
      · simp [hc, ntr]
      · rw [WalkLocal.C2_congr_support S U c hn (h2 c hc) X A X A' (fun _ _ => rfl) (hA c hc)]
    rw [delta2w_pair U w h2, delta2w_pair U w h2, hL]
  have hsub : delta2w U w A - delta2w U w A' = 0 := by
    refine hnd.1 _ fun X => ?_
    show pairForm1 (aC S) (delta2w U w A - delta2w U w A') X = 0
    rw [pairForm1_symm, map_sub, key X, sub_self]
  exact sub_eq_zero.mp hsub

/-- **The entries of `Δ^{(2)}_wA` vanish off the supports of the bonds with `w(c) ≠ 0`.** -/
lemma delta2w_entry_zero (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (U : Config N (SequenceAverages.N0 S))
    (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (h2 : ∀ c, w c ≠ 0 → ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (A : Form1 N (SequenceAverages.N0 S)) (i : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : ∀ c, w c ≠ 0 → (x, i) ∉ WalkLocal.layerAverageSupport S c) :
    delta2w U w A i x = 0 := by
  have h := WalkLocal.pairForm1_single_weighted_norm_le S (delta2w U w A) i x (w := 1) (K := 0) le_rfl ?_
  · rw [one_mul, mul_zero] at h
    exact norm_le_zero_iff.mp h
  intro Z
  have hp : pairForm1 (aC S) (SFBounds.sgl S i x Z) (delta2w U w A) = 0 := by
    rw [delta2w_pair U w h2]
    simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
    rw [Finset.sum_eq_zero, mul_zero]
    intro c _
    by_cases hc : w c = 0
    · simp [hc, ntr]
    · rw [WalkLocal.C2_single_eq_zero_off_support S U c hn (h2 c hc) i x Z A (hx c hc)]
      simp [ntr]
  change 1 * ‖pairForm1 (aC S) (SFBounds.sgl S i x Z) (delta2w U w A)‖ ≤ _
  rw [hp]
  simp

omit [NeZero N] in
/-- **The support of a layer bond lies within `2L^{j(c)}` of `c₋`.** -/
lemma support_dinf (c : LBond S) {b : Site (SequenceAverages.N0 S) × Fin 4}
    (hb : b ∈ WalkLocal.layerAverageSupport S c) : Blocks.dinf b.1 (cm c) ≤ 2 * S.L ^ c.scale := by
  have hb' : b.1 ∈ SFBounds.Xc S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2 := by
    have := hb
    simp only [WalkLocal.layerAverageSupport, SFBounds.Bq, Finset.mem_filter] at this
    exact this.2.1
  exact (SFBounds.dinf_Xc S hb').1

end WalkFamilies
end CoreLean

end
