module

public import CoreLean.SA1a

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA1: the units near a walk cube

The step "The units" of the proof (core l. 20625), for the first sequence: a site within `(R_W + 12)M_wa_j` of the
centre of a cube `□` of `𝒟_j` of the walk sequence `T` (the old sequence with the block size `M_w`) lies in
`Ω_{j−1}` (`near_mem_prev_gen` on `T`, whose separation `RL^{m_M−m_w} ≥ (20 + 2R_W)L` exceeds `(R_W + 13)L`), so its
layer index in `S` is at least `j − 1` and its unit is at least `a_{j−1}`.
* `walkSeq_R_ge`, `sc_ge_near_walk`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ}

theorem walkSeq_R_ge (S : SeqDom) (n mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM) :
    (20 + 2 * RW) * S.L ≤ (walkSeq S n mw hmw hC).R := by
  change (20 + 2 * RW) * S.L ≤ S.R * S.L ^ (S.mM - mw)
  have hmw' : mw ≤ S.mM := hmw
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmw']
  rw [hsplit] at hsz
  have h1 : (20 + 2 * RW) * S.L ≤ S.L ^ (S.mM - mw) := Nat.le_of_mul_le_mul_right hsz (pow_pos S.Lpos _)
  exact h1.trans (Nat.le_mul_of_pos_left _ S.one_le_R)

/-- **The units near a walk cube** (see the module documentation). -/
theorem sc_ge_near_walk {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    (hx : dist ((walkSeq S n mw hmw hC).ef x) (cubeC hM hR (q := q)) ≤
      ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1) :
    (q.1 : ℕ) ≤ S.toDomSeq.sc x + 1 := by
  rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | hpos
  · omega
  have hW := isWalkCube_of_InD hM hR (inD_of_inDdir _ hM hR hD hq)
  have hRT := walkSeq_R_ge S n mw RW hmw hC hsz
  have hR' : (((RW : ℝ) + 12) + 1) * (walkSeq S n mw hmw hC).L ≤ ((walkSeq S n mw hmw hC).R : ℝ) := by
    have : (((RW : ℝ) + 12) + 1) * (walkSeq S n mw hmw hC).L ≤ (((20 + 2 * RW) * S.L : ℕ) : ℝ) := by
      push_cast
      have hL : (0 : ℝ) ≤ S.L := by positivity
      change (((RW : ℝ) + 12) + 1) * (S.L : ℝ) ≤ _
      nlinarith
    exact this.trans (by exact_mod_cast hRT)
  have hmem := near_mem_prev_gen (S := walkSeq S n mw hmw hC) hR' hW hpos hx
  have hjn : (q.1 : ℕ) - 1 ≤ n := by have := scale_le_of_InD hD hq; omega
  rw [walkSeq_Ω, oldSeq_Ω_le S hjn] at hmem
  have := (S.toDomSeq.mem_iff x _).1 hmem
  omega

end WalkFamilies
end CoreLean

end
