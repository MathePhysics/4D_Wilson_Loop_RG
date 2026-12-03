/-
`K'(h_□)` on the given sequence and on the local sequence of a cube (BALABAN_CORE.tex, `lem:walk-cube`(ii)), for the
Hölder bound of `ζE'u` on the given sequence.

* `ptsQ_of_near_h`, `commE_S_far`: `K'(h)` of the given sequence vanishes at the sites farther than `sM` from the centre
  of the cube (a site where it does not vanish lies in a block of `ptsQ`, within `sM` of the centre by `near_of_ptsQ`);
* `commE_T_far`: `K'(h)` of the local sequence vanishes at the sites farther than `3sM` from the centre (a site of
  the support of `h` lies within `2sM/3` of the centre, where the scales of the two sequences agree, so that its block
  is a block of the given sequence of a side of at most `L^{j+1}`);
* `commE_transfer`: at a site of the Dirichlet domain, `Ad_{u(z)}⁻¹K'(h)_𝐔μ(z) = K'(h)_Vμ'(z)`, `μ' = Ad_u⁻¹μ`, with the
  operator of the given sequence at `𝐔` and that of the local sequence at `V` (`commE_local`, `commE_piD`,
  `commE_gauge` within `3sM`, the vanishing outside);
* `S_level_HP`: `S_level_H` with the locality on a set `P` of sites of the blocks of `ptsQ`.
-/
import CoreLean.WalkUnitsHE

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- A block which contains a site within the distance `1` of the support of `h` is a block of `ptsQ`. -/
lemma ptsQ_of_near_h {z z'' x' : Site (SequenceAverages.N0 S)} (hb : bc S.toDomSeq z'' = bc S.toDomSeq z)
    (hd : Blocks.dinf x' z'' ≤ 1) (hne : hW S hM hR q x' ≠ 0) : bc S.toDomSeq z ∈ ptsQ hM hR (q := q) :=
  Finset.mem_filter.2 ⟨bc_mem_detB S z, z'', hb, x', hd, hne⟩

include hq in
/-- **`K'(h)` of the given sequence vanishes farther than `sM` from the centre of the cube.** -/
lemma commE_S_far (hM3 : 3 ≤ S.mM) (U' : Config N (SequenceAverages.N0 S))
    (W' : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → GLN) {z : Site (SequenceAverages.N0 S)}
    (hz : sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q))) (w : Site (SequenceAverages.N0 S) → Mat) :
    commE S.toDomSeq U' W' (hW S hM hR q) z w = 0 := by
  have hfar : ∀ z'' x', bc S.toDomSeq z'' = bc S.toDomSeq z → Blocks.dinf x' z'' ≤ 1 → hW S hM hR q x' = 0 := by
    intro z'' x' hb hd
    by_contra hne
    have hP := ptsQ_of_near_h hM hR hb hd hne
    have := near_of_ptsQ hM hR hq hM3 hP rfl
    linarith
  have hself : ∀ z' : Site (SequenceAverages.N0 S), Blocks.dinf z' z' ≤ 1 := fun z' => by
    rw [dinf_self'' S z']; omega
  refine commE_vanish S.toDomSeq U' W' _ z w (hfar z z rfl (hself z)) (fun ν => ⟨hfar z _ rfl (dinf_add_unit z ν),
    hfar z _ rfl (by have := dinf_add_unit (z - unit _ ν) ν; rwa [sub_add_cancel, Blocks.dinf_comm] at this)⟩)
    (fun o ho => ?_)
  have hφ : phi S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq z)) (bc S.toDomSeq z) o ∈
      Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq z)) (bc S.toDomSeq z) := by
    obtain ⟨hlat, hjk, -⟩ := detB_facts S (bc_mem_detB S z)
    exact phi_mem (S := S.toDomSeq) _ hjk hlat ho
  exact hfar _ _ (bc_of_mem_blk S.toDomSeq (bc_mem_detB S z) hφ) (hself _)

set_option maxHeartbeats 3200000 in
include hq in
/-- **`K'(h)` of the local sequence of the cube vanishes farther than `3sM` from its centre.** -/
lemma commE_T_far_of_cutoff (hM3 : 3 ≤ S.mM) (V' : Config N (SequenceAverages.N0 S))
    (W' : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → GLN)
    (h : Site (SequenceAverages.N0 S) → ℝ)
    (hSupp : ∀ x, h x ≠ 0 → dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1)
    {z : Site (SequenceAverages.N0 S)}
    (hz : 3 * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q))) (w : Site (SequenceAverages.N0 S) → Mat) :
    commE (cubeT hM hR hq hme heM).toDomSeq V' W' h z w = 0 := by
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsMpos := sM_pos (S := S) q.1
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hLM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hLM9 : 9 * (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have h3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) hM3
    have h9 : (3 : ℝ) * 3 ≤ S.L * S.L := mul_le_mul hL hL (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ S.L)]
  have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
  have heta12 : eta S.L S.k * 12 ≤ sM S q.1 := by
    rw [hsM]
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  have hLj9 : (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k * 9 ≤ sM S q.1 := by
    rw [hsM]
    have := mul_le_mul_of_nonneg_right hLM9 (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k)
    nlinarith
  -- a site of the support of `h` within the distance `r` of `z`, `r·η ≤ sM`, contradicts the distance of `z`
  have hfar : ∀ w' : Site (SequenceAverages.N0 S), h w' ≠ 0 →
      ‖S.ef z - S.ef w'‖ ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k → False := fun w' hne hd => by
    have h1 := hSupp w' hne
    have h2 := LocalSpec.dist_le_of_close hd h1.le
    linarith
  have hnb : ∀ w' : Site (SequenceAverages.N0 S), Blocks.dinf z w' ≤ 1 → h w' = 0 := fun w' hd => by
    by_contra hne
    refine hfar w' hne ?_
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    have : (Blocks.dinf z w' : ℝ) ≤ 1 := by exact_mod_cast hd
    have : (1 : ℝ) ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  have hpm : ∀ ν, h (z + unit (SequenceAverages.N0 S) ν) = 0 ∧
      h (z - unit (SequenceAverages.N0 S) ν) = 0 := fun ν =>
    ⟨hnb _ (by rw [Blocks.dinf_comm]; exact dinf_add_unit z ν), hnb _ (by
      have := dinf_add_unit (z - unit _ ν) ν; rwa [sub_add_cancel] at this)⟩
  refine commE_vanish T.toDomSeq V' W' _ z w (hnb z (by rw [dinf_self'' S z]; omega)) hpm (fun o ho => ?_)
  -- a site of the block of `z` in the local sequence
  set w' : Site (SequenceAverages.N0 S) := phi T.toDomSeq (T.toDomSeq.sc (bc T.toDomSeq z)) (bc T.toDomSeq z) o
  have hφ : w' ∈ Blk T.toDomSeq (T.toDomSeq.sc (bc T.toDomSeq z)) (bc T.toDomSeq z) := by
    obtain ⟨hlat, hjk, -⟩ := detB_facts T (bc_mem_detB T z)
    exact phi_mem (S := T.toDomSeq) _ hjk hlat ho
  by_contra hne
  have h1 := hSupp w' hne
  have hbw : bc T.toDomSeq w' = bc T.toDomSeq z := bc_of_mem_blk T.toDomSeq (bc_mem_detB T z) hφ
  have hdb := dinf_blk_mates (S := T) hbw.symm
  have hWc := isWalkCube_of_InD hM hR hq
  have hsc : T.toDomSeq.sc w' = S.toDomSeq.sc w' :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc w' (h1.le.trans (by push_cast; linarith)) n
  have hsS := sc_le_of_near hM hR hq (x := w') (h1.le.trans (by linarith))
  have hpow : (S.L : ℝ) ^ T.toDomSeq.sc w' ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
    rw [hsc]
    calc (S.L : ℝ) ^ S.toDomSeq.sc w' ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hsS
      _ = _ := by ring
  refine hfar w' hne ?_
  rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
  have : (Blocks.dinf z w' : ℝ) ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := hdb.le.trans hpow
  exact mul_le_mul_of_nonneg_right this heta.le

include hq in
/-- The local commutator vanishes far from a torus cutoff. -/
lemma commE_T_far (hM3 : 3 ≤ S.mM) (V' : Config N (SequenceAverages.N0 S))
    (W' : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → GLN) {z : Site (SequenceAverages.N0 S)}
    (hz : 3 * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q))) (w : Site (SequenceAverages.N0 S) → Mat) :
    commE (cubeT hM hR hq hme heM).toDomSeq V' W' (hW S hM hR q) z w = 0 :=
  commE_T_far_of_cutoff hM hR hq hme heM hM3 V' W' (hW S hM hR q)
    (fun _ hx => dist_lt_of_hW_ne hM hR hx) hz w

set_option maxHeartbeats 6400000 in
include hq in
/-- **The transfer of `K'(h)` from the given sequence at `𝐔` to the local sequence at `V`** on the Dirichlet domain. -/
lemma commE_transfer [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    {z : Site (SequenceAverages.N0 S)} (hzD : z ∈ cubeD (S := S) hM hR hq hme heM)
    (μ : Site (SequenceAverages.N0 S) → Mat) :
    Ad (u z)⁻¹ (commE S.toDomSeq U (Wf S U) (hW S hM hR q) z μ) =
      commE (cubeT hM hR hq hme heM).toDomSeq
        (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
        (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
        (hW S hM hR q) z (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹) μ) := by
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  have hsMpos := sM_pos (S := S) q.1
  by_cases hd : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1
  · have hWc := isWalkCube_of_InD hM hR hq
    have hsc : (D.toSeqDom).toDomSeq.sc z = S.toDomSeq.sc z :=
      sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc z (hd.trans (by push_cast; linarith)) n
    have e1 := commE_local D U h hsc μ
    have e2 := commE_piD (D.toSeqDom).toDomSeq (D.toSeqDom).toDomSeq U (V.gauge u) (Wf D.toSeqDom U)
      (Wf D.toSeqDom (V.gauge u)) ΩD hDl h hzD μ
    have hμ : μ = SFCov.AdL0 D.toSeqDom u (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) μ) := by
      funext x
      show μ x = Ad (u x) (Ad (u x)⁻¹ (μ x))
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    have e4 := commE_gauge (S := D.toSeqDom) V (V.gauge u) (Wf D.toSeqDom V) (Wf D.toSeqDom (V.gauge u)) u hDg h z
      (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) μ)
    rw [e1, e2]
    conv_lhs => rw [hμ]
    rw [e4, Ad_inv_Ad]
  · push_neg at hd
    rw [commE_S_far hM hR hq hM3 U (Wf S U) (by linarith) μ, show Ad (u z)⁻¹ (0 : Mat) = 0 by simp [Ad]]
    exact (commE_T_far hM hR hq hme heM hM3 V (Wf T V) hd _).symm

end WalkLocal
end CoreLean

end
