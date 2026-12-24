module

public import CoreLean.LocalUnitsCubeGeom
public import CoreLean.WalkUnitsL2W
public import CoreLean.WalkOneCube

@[expose] public section

/-! # `lem:local-units`(iii): the weighted diameter of `□̃⁴`

BALABAN_CORE.tex, l. 10055: "`C_u` is `L⁴e^{2LM_wδ₀}` times the largest of the constants found", the factor
`e^{δ₀·diam}` of `lem:one-cube` for a bound by the supremum over the cube. Here the cube is `□̃⁴` (the sites read by the
units) and the walk distance of the walk `(□)` is at most the weighted distance `d_F` (`dist_single_le`).

* `near_mem_prev16`: the points within `15M_wa_j` of the centre of `□ ∈ 𝒟_j`, `j ≥ 1`, lie in `Ω_{j-1}` if
  `R ≥ 16L` (the separation of `Ω_{j-1}^c` from `Ω_j`, `> RM_wa_{j-1} ≥ 16M_wa_j`, and a cell of `□` in `Ω_j`);
* `dF_enl4_le`: two sites of `□̃⁴` are at the weighted distance at most `40L^{m_M+1}`: the segment between them stays
  within `15M_wa_j` of the centre, so in `Ω_{j-1}`, where the weight is at most `a_{j-1}^{-1}` (`wdist_seg_le`), and its
  length is at most `4·10M_wa_j`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity Blocks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The points within `15M_wa_j` of the centre of a walk cube lie in `Ω_{j-1}`** if `R ≥ 16L`. -/
lemma near_mem_prev16 (hRL : 16 * S.L ≤ S.R) {j : ℕ} {c : Tor (ellT S.L S.mT)} (hW : IsWalkCube S j c) (hj1 : 1 ≤ j)
    {y : Tor (ellT S.L S.mT)} (hy : dist y c ≤ 15 * sM S j) : y ∈ S.Ω (j - 1) := by
  by_contra hyn
  obtain ⟨G, -, hGc, hGΩ, -⟩ := hW.cellb
  rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
  · rw [h0, S.Ω_zero] at hyn; exact hyn trivial
  have hGG : G ∈ cell (sM S j) G := mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos (sM_pos j) two_pos).le)
  have hGj : G ∈ S.Ω (j - 1 + 1) := by rw [Nat.sub_add_cancel hj1]; exact hGΩ hGG
  have hs := S.sep (j - 1) h0 (by have := hW.hj; omega) ⟨y, hyn⟩ ⟨G, hGj⟩
  have hd := setDist_le (A := (S.Ω (j - 1))ᶜ) (B := S.Ω (j - 1 + 1)) hyn hGj
  have hdG : dist G c ≤ sM S j := Metric.mem_closedBall.1 (hGc hGG)
  have hyG : dist y G ≤ 16 * sM S j := by
    calc dist y G ≤ dist y c + dist G c := dist_triangle_right _ _ _
      _ ≤ 16 * sM S j := by linarith
  have hsc : sM S j = S.L * sM S (j - 1) := by
    conv_lhs => rw [show j = j - 1 + 1 by omega]
    exact sM_succ (j - 1)
  have hR' : (16 * S.L : ℝ) ≤ S.R := by exact_mod_cast hRL
  have hpos := sM_pos (S := S) (j - 1)
  have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) = S.R * sM S (j - 1) := by
    simp only [sM]; push_cast; ring
  rw [e] at hs
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  nlinarith

include hD in
/-- **The weighted diameter of `□̃⁴`**: `d_F(y, y') ≤ 40L^{m_M+1}` for sites `y, y'` of `□̃⁴`, if `R ≥ 16L`. -/
lemma dF_enl4_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hRL : 16 * S.L ≤ S.R)
    {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q 4) (hy' : y' ∈ enl q 4) :
    S.dF y y' ≤ 40 * (S.L : ℝ) ^ (S.mM + 1) := by
  have he := eta_pos (k := S.k) S.Lpos
  have hs := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 := by
    have : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    push_cast at this; linarith
  have hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 := by
    have : dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy'
    push_cast at this; linarith
  have hyy : (dinf y y' : ℝ) * eta S.L S.k ≤ 10 * sM S q.1 := by
    rw [← dist_ef_le_dinf]
    linarith [dist_triangle_right (S.ef y) (S.ef y') (cubeC hM hR (q := q))]
  -- the segment lies in `Ω_{j-1}`
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y') ∈ (S.toContSeq).D.Ω ((q.1 : ℕ) - 1) := by
    intro t ht
    rw [D_Ω]
    rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
    · rw [h0, Nat.zero_sub, S.Ω_zero]; trivial
    · refine near_mem_prev16 hRL (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) h1 ?_
      have h1 := S.dist_seg_le y y' ht
      have h2 := dist_triangle (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (S.ef y)
        (cubeC hM hR (q := q))
      show dist (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (cubeC hM hR (q := q)) ≤ 15 * sM S q.1
      linarith
  have h := wdist_seg_le (S.toContSeq).D (S.lift y) (S.dlift y y') ((q.1 : ℕ) - 1) hmem
  rw [projT_lift, projT_lift_dlift, sum_abs_dlift, D_a] at h
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos ((q.1 : ℕ) - 1)
  have hdF : S.dF y y' ≤ (sp S.L S.k ((q.1 : ℕ) - 1))⁻¹ * (d1 y y' * eta S.L S.k) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hd1 : (d1 y y' : ℝ) ≤ 4 * dinf y y' := by exact_mod_cast d1_le_four_dinf S y y'
  -- `M_wa_j ≤ L^{m_M+1}a_{j-1}`
  have hsMj : sM S q.1 ≤ (S.L : ℝ) ^ (S.mM + 1) * sp S.L S.k ((q.1 : ℕ) - 1) := by
    have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
    have hpow : sp S.L S.k q.1 ≤ S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
      rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
      · rw [h0]; simp only [Nat.zero_sub]; nlinarith [Lattices.sp_pos (k := S.k) S.Lpos 0]
      · have e : sp S.L S.k q.1 = S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
          calc sp S.L S.k q.1 = sp S.L S.k ((q.1 : ℕ) - 1 + 1) := by rw [Nat.sub_add_cancel h1]
            _ = S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by simp only [sp, pow_succ]; ring
        exact e.le
    rw [hsp, pow_succ]
    push_cast
    have hLm : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
    calc (S.L : ℝ) ^ S.mM * sp S.L S.k q.1 ≤ (S.L : ℝ) ^ S.mM * (S.L * sp S.L S.k ((q.1 : ℕ) - 1)) :=
          mul_le_mul_of_nonneg_left hpow hLm
      _ = _ := by ring
  have hdeta : (d1 y y' : ℝ) * eta S.L S.k ≤ 40 * ((S.L : ℝ) ^ (S.mM + 1) * sp S.L S.k ((q.1 : ℕ) - 1)) := by
    nlinarith
  calc S.dF y y' ≤ (sp S.L S.k ((q.1 : ℕ) - 1))⁻¹ * (d1 y y' * eta S.L S.k) := hdF
    _ ≤ (sp S.L S.k ((q.1 : ℕ) - 1))⁻¹ * (40 * ((S.L : ℝ) ^ (S.mM + 1) * sp S.L S.k ((q.1 : ℕ) - 1))) :=
        mul_le_mul_of_nonneg_left hdeta (inv_nonneg.2 hspj.le)
    _ = 40 * (S.L : ℝ) ^ (S.mM + 1) := by field_simp

include hD in
/-- **The walk distance of the walk `(□)` on `□̃⁴`** is at most `40L^{m_M+1}` (`dist_single_le`, `dF_enl4_le`). -/
lemma walk_dist_enl4_le {RW : ℕ} {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRL : 16 * S.L ≤ S.R) {ω : RWalk hD RW} (hω : ω.cubes = [(q, 0)])
    {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q 4) (hy' : y' ∈ enl q 4) :
    ω.dist y y' ≤ 40 * (S.L : ℝ) ^ (S.mM + 1) := by
  have hs := sM_pos (S := S) q.1
  have hy9 : y ∈ enl q 9 := by
    have h4 : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    show dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast at h4 ⊢; linarith
  exact (dist_single_le hω hy9 y').trans (dF_enl4_le hD hq hRL hy hy')

end WalkFamilies
end CoreLean

end
