module

public import CoreLean.SBW22

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `Z_□w` vanishes away from `□̃⁶`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "The values of `Z_□w` lie at
the sites of the Dirichlet domain of the local sequence, which lies in `□̃⁵`, or next to it, so that `𝒵_□` has the block
bound … in `□̃⁶`". For `w` vanishing outside `Ω_D^□`, `(Z_□w)(x) = 0` when the centre of the block of `x` is outside `□̃⁶`:
then `x` is not within `1` of `Ω_D^□` (such sites lie in `□̃⁵`, and the centres of their blocks in `□̃⁶`), so the
Laplacian part, the local part and the constraint part at `x` vanish (the block of `x` does not meet `Ω_D^□`, the centres
of the blocks meeting it lying in `□̃⁵`, `cubeD_ball`).
* `bc_enl6`, `Zq_vanish_far`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The centre of the block of a site of `□̃⁵` lies in `□̃⁶`.** -/
lemma bc_enl6 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {x : Fine} (hx : x ∈ enl q 5) :
    bc S.toDomSeq x ∈ enl q 6 := by
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hxc : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 6 * sM S q.1 := by
    have : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := hx
    push_cast at this; linarith
  have hsc : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hLn : (S.L : ℝ) ^ S.toDomSeq.sc x * SequenceAverages.a0 S ≤ sM S q.1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hsc) ha0.le).trans (pow_succ_a0_le q.1 hM)
  have hd : dist (S.ef (bc S.toDomSeq x)) (S.ef x) ≤ sM S q.1 := by
    rw [dist_ef_le_dinf, Blocks.dinf_comm]
    have h1 : (Blocks.dinf x (bc S.toDomSeq x) : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc x := by
      exact_mod_cast (dinf_bc_lt x).le
    exact (mul_le_mul_of_nonneg_right h1 (eta_pos (k := S.k) S.Lpos).le).trans hLn
  show dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef (bc S.toDomSeq x)) (S.ef x) (cubeC hM hR (q := q))
  push_cast; linarith

include hme heM in
/-- **`Z_□w` vanishes at the sites whose block centre lies outside `□̃⁶`**, for `w` vanishing outside `Ω_D^□`. -/
theorem Zq_vanish_far [NeZero N] (he : 1 ≤ e) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (w : Fine → Mat)
    (hw : ∀ x, x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM → w x = 0)
    {x : Fine} (hx : bc S.toDomSeq x ∉ enl q 6) :
    Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U w x = 0 := by
  classical
  -- the ball `cubeD` is the local Dirichlet domain of `□` on the torus
  have hq₀ := inDdir_univ hD hq
  have hCs := scalarCubeDir_univ hM hR hme heM (Or.inl rfl) hq₀
  -- a site within `2` of a point near `Ω_D^□` lies in `□̃⁵`
  have hmem5 : ∀ y x', y ∈ nearD S (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) →
      Blocks.dinf x' y ≤ 2 → x' ∈ enl q 5 := fun y x' hy hxy => by
    rw [← hCs] at hy
    exact nearD_cubeDir_mem hme heM _ hq₀ S hy hxy
  -- `x` is not within `1` of `Ω_D^□`
  have hfar1 : ∀ z, Blocks.dinf x z ≤ 1 → w z = 0 := fun z hz => by
    refine hw z fun hzC => hx ?_
    exact bc_enl6 hD hq (hmem5 z x (mem_nearD_of_mem hzC) (by omega))
  have hxC : x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := fun hxC =>
    hx (bc_enl6 hD hq (hmem5 x x (mem_nearD_of_mem hxC) (by rw [dinf_self'']; omega)))
  have e1 : piD (N := N) (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) w) x = 0 :=
    (piD_apply (N := N) (n := SequenceAverages.N0 S) _ _ x).trans (if_neg hxC)
  unfold Zq
  rw [e1, sub_zero, congrFun (DeltaS_eq S.toDomSeq U (Wf S U) w) x, Pi.add_apply]
  have h0 : w x = 0 := hfar1 x (by rw [dinf_self'']; omega)
  have hp : ∀ μ, w (x + unit _ μ) = 0 := fun μ => hfar1 _ (by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ)
  have hm : ∀ μ, w (x - unit _ μ) = 0 := fun μ => hfar1 _ (by rw [Blocks.dinf_comm]; exact dinf_sub_unit x μ)
  rw [lap_vanish a1 U w x h0 hp hm, zero_add]
  -- the block of `x` does not meet `Ω_D^□`
  have hy := SFBounds.bc_mem_detB S x
  have hz : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x), w z = 0 := by
    intro z hzB
    refine hw z fun hzC => hx ?_
    have hbz : bc S.toDomSeq z = bc S.toDomSeq x := (sc_mem_blk S.toDomSeq hy hzB).2
    have h5 := cubeD_ball hme heM hD he hq hzC (bc S.toDomSeq z) (by rw [dinf_self'']; exact Nat.zero_le _)
    rw [hbz] at h5
    exact tcube_mono S q.1 _ (by norm_num : 5 ≤ 6) h5
  have hav : avgW S.toDomSeq (Wf S U) (bc S.toDomSeq x) w = 0 := by
    rw [avgW_blk S.toDomSeq _ hy]
    refine (congrArg _ (Finset.sum_eq_zero fun z hzB => ?_)).trans (smul_zero _)
    rw [hz z hzB]
    simp [Ad]
  unfold Ncon
  rw [hav]
  simp [Ad]

end WalkFamilies
end CoreLean

end
