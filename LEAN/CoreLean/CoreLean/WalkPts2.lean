/-
The points of `𝐁` which carry the second differences of a factor of the cube `□` (BALABAN_CORE.tex, `lem:walk-units`(iv)):
the blocks which meet the sites within the distance `2` of the support of `h_□`. The output of `𝒟𝒟'F` and the argument
of `F𝒟𝒟'` live on these blocks; they lie near `□` as the blocks of `ptsQ` do (`near_of_ptsQ2`, the same estimate
with `2a₀` in the place of `a₀`), so that the scales of the local sequence are those of the given one there and the
sites lie in the Dirichlet domain of `G'_□` together with their neighbours.

* `ptsQ2`, `ptsQ_sub_ptsQ2`, `near_of_ptsQ2`, `ptsQ2_scale`, `ptsQ2_T`, `ptsQ2_mem_cubeD`, `ptsQ2_nbr_mem_cubeD`;
* `ptsB2`, `mem_ptsB2`, `hW_zero_of_not_ptsB2`.
-/
module

public import CoreLean.WalkUnitsL2W

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The points of `𝐁` which carry the second differences of a factor of the cube `q`**: their blocks meet the sites
within the distance `2` of the support of `h_□`. -/
def ptsQ2 : Finset (Site (SequenceAverages.N0 S)) :=
  (detB S.toDomSeq).filter fun y => ∃ x, bc S.toDomSeq x = y ∧ ∃ x', Blocks.dinf x' x ≤ 2 ∧ hW S hM hR q x' ≠ 0

lemma ptsQ_sub_ptsQ2 : ptsQ hM hR (q := q) ⊆ ptsQ2 hM hR (q := q) := by
  classical
  intro y hy
  obtain ⟨hyD, x, hx, x', hx', hne⟩ := Finset.mem_filter.1 hy
  exact Finset.mem_filter.2 ⟨hyD, x, hx, x', hx'.trans (by norm_num), hne⟩

include hq in
/-- **The sites of a block of `ptsQ2` lie within `Ma_j` of the centre** (`M ≥ L³`). -/
lemma near_of_ptsQ2 (hM3 : 3 ≤ S.mM) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ2 hM hR (q := q))
    {x : Site (SequenceAverages.N0 S)} (hx : bc S.toDomSeq x = y) :
    dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
  classical
  obtain ⟨-, x2, hx2, x', hx'x2, hh⟩ := Finset.mem_filter.1 hy
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hLM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hLM9 : 9 * (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have h3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) hM3
    have h9 : (3 : ℝ) * 3 ≤ S.L * S.L := mul_le_mul hL hL (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ S.L)]
  have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
  have h1 := dist_lt_of_hW_ne hM hR (q := q) hh
  have hd2 : ‖S.ef x2 - S.ef x'‖ ≤ 2 * eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    have : (Blocks.dinf x' x2 : ℝ) ≤ 2 := by exact_mod_cast hx'x2
    nlinarith
  have h2 : dist (S.ef x2) (cubeC hM hR (q := q)) ≤ 2 * eta S.L S.k + 2 / 3 * sM S q.1 :=
    LocalSpec.dist_le_of_close hd2 h1.le
  have hsMpos := sM_pos (S := S) q.1
  have heta12 : eta S.L S.k * 12 ≤ sM S q.1 := by
    rw [hsM]
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  have hsc := sc_le_of_near hM hR hq (x := x2) (by linarith)
  have hb : bc S.toDomSeq x = bc S.toDomSeq x2 := by rw [hx, hx2]
  have hdb := dinf_blk_mates hb
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc x2 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
    calc (S.L : ℝ) ^ (S.toDomSeq).sc x2 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hsc
      _ = _ := by ring
  have hd3 : ‖S.ef x - S.ef x2‖ ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    exact mul_le_mul_of_nonneg_right (hdb.le.trans hpow) heta.le
  have h3 := LocalSpec.dist_le_of_close hd3 h2
  have hLj9 : (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k * 9 ≤ sM S q.1 := by
    rw [hsM]
    have := mul_le_mul_of_nonneg_right hLM9 (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k)
    nlinarith
  linarith

include hq in
/-- **The scales of the points of `ptsQ2`.** -/
lemma ptsQ2_scale (hM3 : 3 ≤ S.mM) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ ptsQ2 hM hR (q := q)) :
    (q.1 : ℕ) ≤ (S.toDomSeq).sc z + 1 ∧ (S.toDomSeq).sc z ≤ (q.1 : ℕ) + 1 := by
  obtain ⟨-, x, hx, -⟩ := Finset.mem_filter.1 hz
  have hn := near_of_ptsQ2 hM hR hq hM3 hz hx
  have hs := sM_pos (S := S) q.1
  have h1 := sc_ge_of_near hM hR hq (x := x) (by linarith)
  have h2 := sc_le_of_near hM hR hq (x := x) (by linarith)
  rw [← hx, sc_bc]; exact ⟨h1, h2⟩

include hq in
/-- **A point of `ptsQ2` is a point of the local sequence**, with the same scale. -/
lemma ptsQ2_T (hM3 : 3 ≤ S.mM) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ ptsQ2 hM hR (q := q)) :
    z ∈ detB (cubeT hM hR hq hme heM).toDomSeq ∧
      (cubeT hM hR hq hme heM).toDomSeq.sc z = S.toDomSeq.sc z := by
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have hWc := isWalkCube_of_InD hM hR hq
  have hsM := sM_pos (S := S) q.1
  obtain ⟨-, x0, hx0, -⟩ := Finset.mem_filter.1 hz
  have hP : bc S.toDomSeq x0 ∈ ptsQ2 hM hR (q := q) := hx0 ▸ hz
  have hsc : (D.toSeqDom).toDomSeq.sc x0 = S.toDomSeq.sc x0 :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x0
      ((near_of_ptsQ2 hM hR hq hM3 hP rfl).trans (by push_cast; linarith)) n
  have hbc : bc (D.toSeqDom).toDomSeq x0 = z := by
    have : bc (D.toSeqDom).toDomSeq x0 = bc S.toDomSeq x0 := by unfold bc; rw [hsc]; rfl
    exact this.trans hx0
  refine ⟨hbc ▸ Finset.mem_image.2 ⟨x0, Finset.mem_univ _, rfl⟩, ?_⟩
  have h1 : (D.toSeqDom).toDomSeq.sc z = (D.toSeqDom).toDomSeq.sc x0 := by
    have := sc_bc (D.toSeqDom).toDomSeq x0
    rwa [hbc] at this
  have h2 : S.toDomSeq.sc z = S.toDomSeq.sc x0 := by rw [← hx0, sc_bc]
  exact h1.trans (hsc.trans h2.symm)

include hq in
/-- **The sites of the blocks of `ptsQ2` and their neighbours lie in the Dirichlet domain of `G'_□`.** -/
lemma ptsQ2_nbr_mem_cubeD (hM3 : 3 ≤ S.mM) {y x x' : Site (SequenceAverages.N0 S)}
    (hy : y ∈ ptsQ2 hM hR (q := q)) (hx : bc S.toDomSeq x = y) (hx' : Blocks.dinf x' x ≤ 1) :
    x' ∈ cubeD (S := S) hM hR hq hme heM := by
  have h1 := near_of_ptsQ2 hM hR hq hM3 hy hx
  have heta := eta_pos (k := S.k) S.Lpos
  have hd : ‖S.ef x' - S.ef x‖ ≤ eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    have : (Blocks.dinf x' x : ℝ) ≤ 1 := by exact_mod_cast hx'
    nlinarith
  have h2 := LocalSpec.dist_le_of_close hd h1
  show dist (S.ef x') (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0
  have : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  rw [this]
  have h0 : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
  have hs := sM_pos (S := S) q.1
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hLM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
  have heta12 : eta S.L S.k * 12 ≤ sM S q.1 := by
    rw [hsM]
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  push_cast at h0 ⊢
  linarith

include hq in
lemma ptsQ2_mem_cubeD (hM3 : 3 ≤ S.mM) {y x : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ2 hM hR (q := q))
    (hx : bc S.toDomSeq x = y) : x ∈ cubeD (S := S) hM hR hq hme heM :=
  ptsQ2_nbr_mem_cubeD hM hR hq hme heM hM3 hy hx (by rw [dinf_self'' S x]; omega)

/-- The points of `ptsQ2` as points of `𝐁`. -/
def ptsB2 (q : (WalkBridge.toScales S hM hR).Idx) : Finset (Bp S) :=
  (ptsQ2 hM hR (q := q)).subtype (· ∈ detB S.toDomSeq)

lemma mem_ptsB2 {q : (WalkBridge.toScales S hM hR).Idx} {y : Bp S} :
    y ∈ ptsB2 hM hR q ↔ y.1 ∈ ptsQ2 hM hR (q := q) :=
  Finset.mem_subtype

lemma ptsB_sub_ptsB2 (q : (WalkBridge.toScales S hM hR).Idx) : ptsB hM hR q ⊆ ptsB2 hM hR q := fun y hy =>
  (mem_ptsB2 hM hR).2 (ptsQ_sub_ptsQ2 hM hR ((mem_ptsB hM hR).1 hy))

/-- Off `ptsB2`, `h_□` vanishes within the distance `2` of the block. -/
lemma hW_zero_of_not_ptsB2 (q : (WalkBridge.toScales S hM hR).Idx) {y : Bp S} (hy : y ∉ ptsB2 hM hR q)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1)
    {w : Site (SequenceAverages.N0 S)} (hw : Blocks.dinf w x ≤ 2) : hW S hM hR q w = 0 := by
  classical
  by_contra hne
  apply hy
  rw [mem_ptsB2]
  unfold ptsQ2
  simp only [Finset.mem_filter]
  exact ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 hx, w, hw, hne⟩

end WalkLocal
end CoreLean

end
