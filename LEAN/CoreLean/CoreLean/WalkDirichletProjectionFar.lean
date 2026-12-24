module

public import CoreLean.WalkDirichletProjectionBounds
public import CoreLean.WalkProjIIIT4
public import CoreLean.CubeDistance2

@[expose] public section

/-! Separation of the inner stencil blocks from the complement of a walk cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
local notation "Fine" => Site (SequenceAverages.N0 S)

private theorem summation_cell_iff {p : ℝ} [Fact (0 < p)] {a : ℝ} (ha : 0 ≤ a) (x y : Tor p) :
    x ∈ Summation.cell a y ↔ x ∈ Lattices.cell a y := by
  rw [mem_cell, ← dist_eq_norm, dist_pi_le_iff (by positivity)]
  simp only [Summation.cell, Set.mem_setOf_eq, dist_eq_norm]

open scoped Classical in
/-- Determining blocks which meet the one-step neighborhood of a walk cutoff. -/
noncomputable def projectionNearF (q : (WalkBridge.toScales S hM hR).Idx) : Finset (Bp S) :=
  Finset.univ.filter fun y => ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
    dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 2 / 3 * sM S q.1 + eta S.L S.k

open scoped Classical in
-- The block radius is half its side, so the stencil leaves one quarter of a cube for separation.
/-- The inner stencil blocks are inside the cube and at weighted
distance at least `M / (4 * L^3)` from its complement. -/
theorem projectionNearF_distance {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM) (y : Bp S) (hy : y ∈ projectionNearF hM hR q) :
    y ∈ inF hM hR (q := q) ∧ ∀ z : Fine, inC hM hR (q := q) z = 0 →
      (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3) ≤ S.dF y.1 z := by
  classical
  obtain ⟨x, hxB, hx⟩ := (Finset.mem_filter.mp hy).2
  let M : ℝ := (S.L : ℝ) ^ S.mM
  let j : ℕ := q.1
  let C := S.toContSeq
  let c := cubeC (S := S) hM hR (q := q)
  have hM₁ : 1 ≤ M := by dsimp only [M]; exact_mod_cast (show 1 ≤ S.L ^ S.mM from by omega)
  have hML' : 6 * (C.L : ℝ) + 12 ≤ M := by
    change 6 * (S.L : ℝ) + 12 ≤ (S.L : ℝ) ^ S.mM
    exact_mod_cast hML
  have hMR : M ≤ C.RM := by
    change (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_left _ (zero_lt_one.trans_le S.one_le_R)
  have hsp (i : ℕ) : C.a i = sp S.L S.k i := (S.sp_eq_aa i).symm
  have h0 : C.a 0 = eta S.L S.k := by rw [hsp, sp, pow_zero, one_mul]
  have hs : sM S q.1 = M * C.a j := by simp only [M, j, hsp, sM, Nat.cast_pow]
  have hη : eta S.L S.k ≤ sM S q.1 := by
    rw [← h0, hs]
    exact (C.a_mono (Nat.zero_le j)).trans (le_mul_of_one_le_left (C.a_pos j).le hM₁)
  have hscx : S.toDomSeq.sc x ≤ j + 1 := by
    have hs₀ := sM_pos (S := S) q.1
    exact sc_le_of_near hM hR hq (by linarith)
  have hsc : S.toDomSeq.sc y.1 ≤ j + 1 := by
    rwa [sc_of_mem_blk S y.2 hxB] at hscx
  have hscale : C.D.scale (S.ef y.1) ≤ j + 1 := by
    dsimp only [C]
    rw [scale_ef]
    exact hsc
  have hxcell : S.ef x ∈ cell (C.a (S.toDomSeq.sc y.1)) (S.ef y.1) := by
    apply mem_cell.mpr
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), hsp, sp]
    have hhalf : (2 * Blocks.dinf x y.1 : ℕ) ≤ S.L ^ S.toDomSeq.sc y.1 := by
      have hdist := dinf_le_half S hxB
      have htwo := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc y.1)
      omega
    have hm := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hhalf : (2 : ℝ) * Blocks.dinf x y.1 ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1)
      (eta_pos (k := S.k) S.Lpos).le
    linarith
  have hxnear : S.ef x ∈ cell (4 / 3 * M * C.a j + 2 * C.a 0) c := by
    apply mem_cell.mpr
    rw [← dist_eq_norm, h0]
    change dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ _
    rw [hs] at hx
    linarith
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  have ha₀ : 0 ≤ C.a 0 := (C.a_pos 0).le
  have haj : 0 ≤ C.a j := (C.a_pos j).le
  have hi : 0 ≤ C.a (S.toDomSeq.sc y.1) := (C.a_pos _).le
  obtain ⟨_, hycell, hfar⟩ := C.cube_distance_ii hML' hMR hsc hscale
    ((summation_cell_iff hi _ _).mpr hxcell) ((summation_cell_iff (by positivity) _ _).mpr hxnear)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · have hyn := mem_cell.mp ((summation_cell_iff (by positivity) _ _).mp hycell)
    rw [← dist_eq_norm] at hyn
    have hy' : dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ sM S q.1 := by
      rw [hs]
      exact hyn.trans_eq (by ring)
    simp [inC, hy']
  · intro z hz
    have hfar' := hfar (S.ef z) (fun h => by
      have hzn := mem_cell.mp ((summation_cell_iff (by positivity) _ _).mp h)
      rw [← dist_eq_norm] at hzn
      have hz' : dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ sM S q.1 := by
        rw [hs]
        exact hzn.trans_eq (by ring)
      simp [inC, hz'] at hz)
    exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).mp hfar'

open scoped Classical in
/-- Every block that meets a cutoff stencil is among the inner stencil blocks. -/
theorem ptsB_subset_projectionNearF (q : (WalkBridge.toScales S hM hR).Idx) :
    ptsB hM hR q ⊆ projectionNearF hM hR q := by
  intro y hy
  obtain ⟨_, x, hx, t, htx, ht⟩ := Finset.mem_filter.mp ((mem_ptsB hM hR).mp hy)
  have hxB : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := by
    rw [← hx]
    exact mem_blk_bc S x
  have hxt : ‖S.ef x - S.ef t‖ ≤ eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    exact mul_le_of_le_one_left (eta_pos (k := S.k) S.Lpos).le (by exact_mod_cast htx)
  have hnear := LocalSpec.dist_le_of_close hxt (dist_lt_of_hW_ne hM hR ht).le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxB, by linarith⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat

open scoped Classical in
/-- The mixed derivative of the global projection between an inner
stencil block and a block outside the cube, in either direction. -/
theorem block_dirichlet_projection_outside_bound
    {ΩD : Set (Tor (ellT S.L S.mT))} {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S))
    (κ ν : Fin 4) {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ) :
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let A : Form → Form := fun f => Dfw 1 U κ (P (Dbw 1 U ν f))
    let I := projectionNearF hM hR q
    let O := outF hM hR (q := q)
    let b' := b * Real.exp (-(ρ / 2 * ((S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3))))
    BB (aB S) (dB S) A (nrmB S) (nrmB S) Finset.univ Finset.univ b (-2) ρ →
    BB (aB S) (dB S) (fun f => hmul (blkI S O) (A (hmul (blkI S I) f)))
      (nrmB S) (nrmB S) O I b' (-2) (ρ / 2) ∧
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (A (hmul (blkI S O) f)))
      (nrmB S) (nrmB S) I O b' (-2) (ρ / 2) := by
  dsimp only
  intro hP
  have hb₀ (y : Bp S) : 0 ≤ b * aB S y ^ (-2 : ℤ) :=
    mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  have hsep (y : Bp S) (hy : y ∈ projectionNearF hM hR q)
      (z : Bp S) (hz : z ∈ outF hM hR (q := q)) :
      (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3) ≤ dB S y z :=
    (projectionNearF_distance hM hR hq hML y hy).2 z.1 (Finset.mem_filter.mp hz).2
  refine ⟨?_, ?_⟩
  · refine BB_gain (fun f y => nrmB_nonneg f y) hρ (fun y _ => hb₀ y) ?_
      (BB_blk_out (BB_blk_in hb hP))
    intro z hz y hy
    exact (hsep y hy z hz).trans_eq (S.dF_comm _ _)
  · exact BB_gain (fun f y => nrmB_nonneg f y) hρ (fun y _ => hb₀ y) hsep
      (BB_blk_out (BB_blk_in hb hP))

end WalkLocal
end CoreLean
