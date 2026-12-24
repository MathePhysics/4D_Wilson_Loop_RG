module

public import CoreLean.BlockWalksI
public import CoreLean.LocalUnitsFinal
public import CoreLean.WalkCubeDistF

@[expose] public section

/-! # `lem:block-walks`(iii): the Lipschitz bound of `h̄_□` in the weighted distance

BALABAN_CORE.tex, l. 10242, 10255. For `□ ∈ 𝒟_j`, a site `x` and a site `x'` of `□̃⁰`,
`|h_□(x) - h_□(x')| ≤ C_{pu}L³d(x, x')/M_w`, `C_{pu} = 776max{C_prof, 3}L + 3` (`Cpu`, the constant of
`lem:partition-of-unity`(ii) in the formalisation, which depends on `L` only). The partition of unity gives
`|h_□(x) - h_□(x')| ≤ min{1, C_{pu}|x - x'|_∞/(M_wa_j)}` (`hWDir_lip`, `pu_mem`), and the scale of `x'` is at most
`j + 1` (`sc_le_of_near10`), so that `lem:cube-distance`(i) (`cube_distance_i`, with `s = min{1, |x - x'|₁/(M_wa_j)}`)
gives `sM_w/L³ ≤ d(x, x')`. The core's proof has the factor `L` in place of `L³`: it bounds the weight on `□̃^{32L}`
by `a_{j+1}⁻¹`, while `cube_distance_i` allows the scales up to `j + 3` along the path; the constant `C_{pu}L²` depends
on `L` only, which is what the uses of (iii) need (the constant `θ_Θ` of `lem:parametrix-walks` with `M_w` large). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

lemma three_le_Cpu (L : ℕ) : 3 ≤ Cpu L := by
  unfold Cpu
  have h0 : 0 ≤ max prof_lip.choose 3 := le_max_of_le_right (by norm_num)
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 776) h0) (Nat.cast_nonneg (α := ℝ) L)
  linarith

/-- The torus distance of two fine sites is `dinf(x, x')η`. -/
lemma dinf_eta_eq_dist (hM' : 12 ≤ S.L ^ S.mM) (hR' : 12 * S.L ≤ S.R) (x x' : Site (SequenceAverages.N0 S)) :
    (Blocks.dinf x x' : ℝ) * eta S.L S.k = dist (S.ef x) (S.ef x') := by
  rw [← dT_lift S hM' hR' x x', dT_eq, dist_eq_norm]
  rfl

/-- **`lem:block-walks`(iii)** for sites: `|h_□(x) - h_□(x')| ≤ C_{pu}L²·Ld(x, x')/M_w` for `x' ∈ □̃⁰`. -/
theorem pu_lip_dF (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) {x x' : Site (SequenceAverages.N0 S)}
    (hx' : x' ∈ enl q 0) :
    |hWDir S hM hR hD q x - hWDir S hM hR hD q x'| ≤
      Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF x x' / (S.L : ℝ) ^ S.mM := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hL3 : (0 : ℝ) < (S.L : ℝ) ^ 3 := by positivity
  have hC3 := three_le_Cpu S.L
  have hdF := S.dF_nonneg x x'
  have hRHS0 : 0 ≤ Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF x x' / (S.L : ℝ) ^ S.mM := by
    have : 0 ≤ Cpu S.L := by linarith
    positivity
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · rw [hWDir_eq_zero hD hq, hWDir_eq_zero hD hq, sub_self, abs_zero]
    exact hRHS0
  have hsM := sM_pos (S := S) q.1
  -- `|h(x) - h(x')| ≤ C_{pu}|x - x'|₁/(M_wa_j)` and `≤ 1`
  set d1 := dist1 (S.ef x') (S.ef x) with hd1def
  have hlip : |hWDir S hM hR hD q x - hWDir S hM hR hD q x'| ≤ Cpu S.L * (d1 / sM S q.1) := by
    have hC := prof_lip.choose_spec
    have h := hWDir_lip S hM hR hD hC.1 hC.2 q x x'
    rw [dinf_eta_eq_dist hM hR] at h
    have hd : dist (S.ef x) (S.ef x') ≤ d1 := by
      rw [dist_comm]
      exact dist_le_dist1 _ _
    calc _ ≤ Cpu S.L / sM S q.1 * dist (S.ef x) (S.ef x') := h
      _ ≤ Cpu S.L / sM S q.1 * d1 := mul_le_mul_of_nonneg_left hd (div_nonneg (by linarith) hsM.le)
      _ = Cpu S.L * (d1 / sM S q.1) := by ring
  have hone : |hWDir S hM hR hD q x - hWDir S hM hR hD q x'| ≤ 1 := by
    have h1 : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 := (toDomainsDirichlet S hM hR hD).pu_mem q _
    have h2 : 0 ≤ hWDir S hM hR hD q x' ∧ hWDir S hM hR hD q x' ≤ 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q _
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hdiff : |hWDir S hM hR hD q x - hWDir S hM hR hD q x'| ≤ Cpu S.L * min 1 (d1 / sM S q.1) := by
    rcases le_total 1 (d1 / sM S q.1) with h | h
    · rw [min_eq_left h, mul_one]
      linarith
    · rw [min_eq_right h]
      exact hlip
  rcases eq_or_lt_of_le (show 0 ≤ d1 from dist1_nonneg _ _) with h0 | hpos
  · rw [← h0, zero_div, min_eq_right zero_le_one, mul_zero] at hdiff
    exact hdiff.trans hRHS0
  -- `lem:cube-distance`(i) with `s = min{1, |x - x'|₁/(M_wa_j)}`
  set s := min 1 (d1 / sM S q.1) with hsdef
  have hs0 : 0 < s := lt_min one_pos (div_pos hpos hsM)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hea : (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 = sM S q.1 := by
    rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa q.1).symm]
    unfold sM
    push_cast
    ring
  have hsd : s * (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 ≤ d1 := by
    rw [mul_assoc, hea, ← le_div_iff₀ hsM]
    exact min_le_right _ _
  have hMR : (S.L : ℝ) ^ S.mM ≤ (S.toContSeq).RM := by
    show (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    push_cast
    have : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
    nlinarith
  have hx'c : dist (S.ef x') (cubeC hM hR (q := q)) < 10 * sM S q.1 := by
    have h := hx'
    simp only [enl, tcube, Set.mem_setOf_eq, Nat.cast_zero, zero_add, one_mul] at h
    linarith
  have hscale : (S.toContSeq).D.scale (S.ef x') ≤ (q.1 : ℕ) + 1 := by
    rw [scale_ef]
    exact sc_le_of_near10 hD hq hx'c
  have hcd := (S.toContSeq).cube_distance_i hM0 hMR hs0 hs1 hscale hsd
  have hcd' : s * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ S.dF x x' := by
    rw [S.dF_comm]
    exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 hcd
  have hsle : s ≤ S.dF x x' * (S.L : ℝ) ^ 3 / (S.L : ℝ) ^ S.mM := by
    rw [le_div_iff₀ hM0]
    have := (div_le_iff₀ hL3).1 hcd'
    linarith
  calc |hWDir S hM hR hD q x - hWDir S hM hR hD q x'| ≤ Cpu S.L * s := hdiff
    _ ≤ Cpu S.L * (S.dF x x' * (S.L : ℝ) ^ 3 / (S.L : ℝ) ^ S.mM) :=
        mul_le_mul_of_nonneg_left hsle (by linarith)
    _ = Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF x x' / (S.L : ℝ) ^ S.mM := by ring

/-- **`lem:block-walks`(iii)**: `|h̄_□(c) - h̄_□(c')| ≤ C_{pu}L²·Ld(c₋, c'₋)/M_w` for every bond `c` and `c'` with
`c'₋ ∈ □̃⁰`. -/
theorem block_walks_iii (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (c c' : LBond S)
    (hc' : cm c' ∈ enl q 0) :
    |hWDir S hM hR hD q (cm c) - hWDir S hM hR hD q (cm c')| ≤
      Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM :=
  pu_lip_dF hD q hc'

end WalkFamilies
end CoreLean

end
