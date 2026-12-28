module

public import CoreLean.BlockWalksLong
public import CoreLean.BlockExtensionFinal
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The terms left out are long, for walks with the radii at most `2`

BALABAN_CORE.tex, l. 10251 ("The terms left out are long"), for the walks of `Y = QGQ^*`, whose cubes have the radii `0`
and `2` (FINDINGS, 9 Dec 2026: the terms of one cube of `lem:g-walks` have their block bounds in `□̃⁶`). For `□ ∈ 𝒟_j`
and a walk `ω` with the radii at most `2` and `X(ω) ⊄ □̃^{32L}`, a cube `□_l` of `ω` has a point of `□̃_l¹¹` outside
`□̃^{32L}`: if `j_l ≤ j + 1` the points of `□̃_l¹¹` are within `24LM_wa_j` of it, hence outside `□̃^{8L}`; if `j_l ≥ j + 2`
the separation gives more (`far_of_long2`). Then `d(y, z) ≥ 8M_w` for `y ∈ □̃⁰` (`dF_exit_ge8`, the argument of
`dF_exit_ge` with `8L` in place of `11L`) and `d_ω(y, y') ≥ 16M_w` (`long_dist_ge2`).
* `far_of_long2`, `dF_exit_ge8`, `long_dist_ge2`. -/

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks SFBounds

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

include hD in
/-- **A far cube of a long walk**: if `□_p` has a point of `□̃_p¹¹` outside `□̃^{32L}`, then `□̃_p¹¹` lies outside
`□̃^{8L}`. -/
lemma far_of_long2 (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q p : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hp : (toDomainsDirichlet S hM hR hD).InD p) {w₀ z : Fine}
    (hw₀ : w₀ ∈ enl p 11) (hw₀' : w₀ ∉ enl q (32 * S.L)) (hz : z ∈ enl p 11) :
    (((8 * S.L : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q)) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsq := sM_pos (S := S) q.1
  have hsp := sM_pos (S := S) p.1
  have hRW0 : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  have dz : dist (S.ef z) (cubeC hM hR (q := p)) ≤ (((11 : ℕ) : ℝ) + 1) * sM S p.1 := hz
  have dw : dist (S.ef w₀) (cubeC hM hR (q := p)) ≤ (((11 : ℕ) : ℝ) + 1) * sM S p.1 := hw₀
  have dw' : (((32 * S.L : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef w₀) (cubeC hM hR (q := q)) := not_le.mp hw₀'
  push_cast at dz dw dw' ⊢
  have hzw : dist (S.ef w₀) (cubeC hM hR (q := q)) ≤
      dist (S.ef z) (cubeC hM hR (q := q)) + (dist (S.ef z) (cubeC hM hR (q := p)) +
        dist (S.ef w₀) (cubeC hM hR (q := p))) := by
    have h1 := dist_triangle (S.ef w₀) (S.ef z) (cubeC hM hR (q := q))
    have h2 := dist_triangle_right (S.ef w₀) (S.ef z) (cubeC hM hR (q := p))
    linarith
  rcases le_or_gt (p.1 : ℕ) ((q.1 : ℕ) + 1) with hpj | hpj
  · -- `j_p ≤ j + 1`: the points of `□̃_p¹¹` are within `20LM_wa_j` of `w₀`
    have hs : sM S p.1 ≤ S.L * sM S q.1 := (sM_mono hpj).trans (le_of_eq (sM_succ _))
    have hLs : 0 ≤ (S.L : ℝ) * sM S q.1 := by positivity
    nlinarith
  · -- `j_p ≥ j + 2`: the separation from a point of `□` outside `Ω_{j+1}`
    obtain ⟨Gp, -, hGpc, hGpΩ, -⟩ := (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hp)).cellb
    have hWq := isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)
    obtain ⟨Gq, -, hGqc, -, hGqn⟩ := hWq.cellb
    obtain ⟨z₀, hz₀G, hz₀n⟩ := Set.not_subset.1 hGqn
    have hGG : Gp ∈ cell (sM S p.1) Gp :=
      mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos hsp two_pos).le)
    have dGp : dist Gp (cubeC hM hR (q := p)) ≤ sM S p.1 := Metric.mem_closedBall.1 (hGpc hGG)
    have dz₀ : dist z₀ (cubeC hM hR (q := q)) ≤ sM S q.1 := Metric.mem_closedBall.1 (hGqc hz₀G)
    set i := (p.1 : ℕ) - 1 with hi
    have hpi : (p.1 : ℕ) = i + 1 := by omega
    have hz₀i : z₀ ∉ S.Ω i := fun h => hz₀n (S.Ω_anti (by omega) h)
    have hGpi : Gp ∈ S.Ω (i + 1) := by rw [← hpi]; exact hGpΩ hGG
    have hpk := (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hp)).hj
    have hsep := S.sep i (by omega) (by omega) ⟨z₀, hz₀i⟩ ⟨Gp, hGpi⟩
    have hd := setDist_le (A := (S.Ω i)ᶜ) (B := S.Ω (i + 1)) hz₀i hGpi
    have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i = S.R * sM S i := by
      simp only [sM]; push_cast; ring
    rw [e] at hsep
    have hspi : sM S p.1 = S.L * sM S i := by rw [hpi]; exact sM_succ i
    have hsi : S.L * sM S q.1 ≤ sM S i := (le_of_eq (sM_succ _).symm).trans (sM_mono (by omega))
    have hsi0 := sM_pos (S := S) i
    -- `d(z, z₀) ≥ (R - 11L)M_wa_i`
    have hzG : dist (S.ef z) Gp ≤ 13 * (S.L * sM S i) := by
      have := dist_triangle (S.ef z) (cubeC hM hR (q := p)) Gp
      rw [dist_comm (cubeC hM hR (q := p)) Gp] at this
      rw [hspi] at dz dGp
      linarith
    have hzz₀ : (S.R - 13 * S.L) * sM S i < dist (S.ef z) z₀ := by
      have := dist_triangle z₀ (S.ef z) Gp
      rw [dist_comm z₀ (S.ef z)] at this
      have e2 : (S.R - 13 * S.L) * sM S i = S.R * sM S i - 13 * (S.L * sM S i) := by ring
      rw [e2]
      linarith
    have hRL : 13 * (S.L : ℝ) ≤ S.R := by nlinarith
    have hA : (8 * (S.L : ℝ) + 2) * sM S q.1 ≤ (S.R - 13 * S.L) * (S.L * sM S q.1) := by
      have : 8 * (S.L : ℝ) + 2 ≤ (S.R - 13 * S.L) * S.L := by nlinarith
      nlinarith
    have hB : (S.R - 13 * S.L) * (S.L * sM S q.1) ≤ (S.R - 13 * S.L) * sM S i :=
      mul_le_mul_of_nonneg_left hsi (by linarith)
    have := dist_triangle (S.ef z) (cubeC hM hR (q := q)) z₀
    rw [dist_comm (cubeC hM hR (q := q)) z₀] at this
    linarith


include hD in
/-- **The exit from `□̃^{8L}`**: `d(y, z) ≥ 8M_w` for `y ∈ □̃⁰` and `z` outside `□̃^{8L}`. -/
theorem dF_exit_ge8 (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y z : Fine} (hy : y ∈ enl q 0)
    (hz : (((8 * S.L : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q))) :
    8 * (S.L : ℝ) ^ S.mM ≤ S.dF y z := by
  set c := cubeC hM hR (q := q) with hcdef
  set ρ₁ := (((8 * S.L : ℕ) : ℝ) + 1) * sM S q.1 with hρ₁
  have hW := isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)
  have hsM := sM_pos (S := S) q.1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRW0 : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  have hy' : dist (S.ef y) c ≤ sM S q.1 := by
    have h : dist (S.ef y) c ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    simpa using h
  have hρs : sM S q.1 + 8 * S.L * sM S q.1 = ρ₁ := by rw [hρ₁]; push_cast; ring
  have hLs : 0 < (S.L : ℝ) * sM S q.1 := by positivity
  -- the weight on the ball of the radius `ρ₁`
  set D := (S.toContSeq).D with hD'
  have hwt : ∀ w : Tor (ellT S.L S.mT), dist w c ≤ ρ₁ → ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ ≤ D.weight w := by
    intro w hw
    have hn : w ∉ S.Ω ((q.1 : ℕ) + 2) :=
      near_not_mem_succ2_gen (ρ := ((8 * S.L : ℕ) : ℝ) + 1) (by push_cast; nlinarith) hW hw
    have hsc : D.scale w ≤ (q.1 : ℕ) + 1 := by
      by_contra h
      have hm := (D.mem_scale w).1
      rw [D_Ω] at hm
      exact hn (S.Ω_anti (by omega) hm)
    unfold DomainData.weight
    exact inv_anti₀ (D.a_pos' _) (D.a_mono _ _ hsc)
  have hw0 : 0 ≤ ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ := inv_nonneg.mpr (D.a_pos' _).le
  -- `w₀ · 8LM_wa_j = 8M_w`
  have ha : (S.toContSeq).a ((q.1 : ℕ) + 1) = S.L * (S.toContSeq).a q.1 := by
    rw [show (S.toContSeq).a ((q.1 : ℕ) + 1) = sp S.L S.k ((q.1 : ℕ) + 1) from (S.sp_eq_aa _).symm,
      show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa _).symm, sp_succ]
  have hsMa : sM S q.1 = (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 := by
    rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa _).symm]
    unfold sM
    push_cast
    ring
  have ha0 : 0 < (S.toContSeq).a q.1 := D.a_pos' _
  have hval : ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ * (8 * S.L * sM S q.1) = 8 * (S.L : ℝ) ^ S.mM := by
    rw [ha, hsMa]
    field_simp
  have key : ∀ P : TPath (ellT S.L S.mT) (S.ef y) (S.ef z),
      ENNReal.ofReal (8 * (S.L : ℝ) ^ S.mM) ≤ wlen D P.γ 0 P.T := by
    intro P
    set g := fun t => projT (ellT S.L S.mT) (P.γ t) with hg
    have hgc : Continuous g := continuous_projT.comp P.lip.continuous
    set S1 := Icc 0 P.T ∩ g ⁻¹' {w | ρ₁ ≤ dist w c} with hS1
    have hS1c : IsClosed S1 :=
      isClosed_Icc.inter ((isClosed_le continuous_const (continuous_id.dist continuous_const)).preimage hgc)
    have hS1n : S1.Nonempty := ⟨P.T, ⟨P.T_nonneg, le_rfl⟩, by
      show ρ₁ ≤ dist (g P.T) c
      rw [hg]
      dsimp only
      rw [P.stop]
      exact hz.le⟩
    have hS1b : BddBelow S1 := ⟨0, fun t ht => ht.1.1⟩
    set t1 := sInf S1 with ht1def
    have ht1 : t1 ∈ S1 := hS1c.csInf_mem hS1n hS1b
    have hbefore : ∀ t, 0 ≤ t → t < t1 → dist (g t) c < ρ₁ := fun t h0 h1 => by
      by_contra hc
      push_neg at hc
      exact absurd (csInf_le hS1b ⟨⟨h0, h1.le.trans ht1.1.2⟩, hc⟩) (not_le.2 h1)
    have hg0 : g 0 = S.ef y := P.start
    have ht1pos : 0 < t1 := by
      rcases ht1.1.1.eq_or_lt with h | h
      · exfalso
        have h2 : ρ₁ ≤ dist (g t1) c := ht1.2
        rw [← h, hg0] at h2
        linarith
      · exact h
    have hin : ∀ t ∈ Icc 0 t1, dist (g t) c ≤ ρ₁ := by
      have hcl : IsClosed {t | dist (g t) c ≤ ρ₁} := isClosed_le (hgc.dist continuous_const) continuous_const
      have hsub : Ico 0 t1 ⊆ {t | dist (g t) c ≤ ρ₁} := fun t ht => (hbefore t ht.1 ht.2).le
      have hcm := closure_minimal hsub hcl
      rw [closure_Ico ht1pos.ne] at hcm
      exact fun t ht => hcm ht
    have hR := Summation.mul_dist1_le_wlen D (P.restr t1 ht1.1.1) hw0 (fun t ht => hwt _ (hin t ht))
    have hmono : wlen D P.γ 0 t1 ≤ wlen D P.γ 0 P.T := lintegral_mono_set (Icc_subset_Icc le_rfl ht1.1.2)
    have hd1 : 8 * S.L * sM S q.1 ≤ dist1 (S.ef y) (g t1) := by
      have h2 : ρ₁ ≤ dist (g t1) c := ht1.2
      have h3 := dist_triangle (g t1) (S.ef y) c
      rw [dist_comm (g t1) (S.ef y)] at h3
      exact (by linarith : 8 * S.L * sM S q.1 ≤ dist (S.ef y) (g t1)).trans (dist_le_dist1 _ _)
    have hval' : 8 * (S.L : ℝ) ^ S.mM ≤ ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ * dist1 (S.ef y) (g t1) := by
      rw [← hval]
      exact mul_le_mul_of_nonneg_left hd1 hw0
    exact (ENNReal.ofReal_le_ofReal hval').trans (hR.trans hmono)
  show _ ≤ (wdist D (S.ef y) (S.ef z)).toReal
  exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 (le_iInf key)


include hD in
/-- **The terms left out are long**: a walk with the radii at most `2` and `X(ω) ⊄ □̃^{32L}` has `d_ω(y, y') ≥ 16M_w` for
`y, y' ∈ □̃⁰`. -/
theorem long_dist_ge2 (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (ω : RWalk hD RW) (hrad : ∀ c ∈ ω.cubes, c.2 ≤ 2)
    (hlong : ¬ ω.X ⊆ enl q (32 * S.L)) {y y' : Fine} (hy : y ∈ enl q 0) (hy' : y' ∈ enl q 0) :
    16 * (S.L : ℝ) ^ S.mM ≤ ω.dist y y' := by
  obtain ⟨w₀, hw₀X, hw₀n⟩ := Set.not_subset.1 hlong
  simp only [RWalk.X, Set.mem_iUnion] at hw₀X
  obtain ⟨c, hc, hw₀c⟩ := hw₀X
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hc
  have hc0 := hrad _ hc
  have hp := (ω.mem _ hc).1
  have h := dist_ge_of_far_cube ω y y' hl (D := 8 * (S.L : ℝ) ^ S.mM) fun z hz => by
    have h11 : enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9) ⊆ enl (ω.cubes[l]).1 11 := CoreLean.WalkFamilies.enl_mono _ (by omega)
    have hfar := far_of_long2 (hD := hD) hsepR hq hp (h11 hw₀c) hw₀n (h11 hz)
    exact ⟨dF_exit_ge8 (hD := hD) hsepR hq hy hfar, by rw [S.dF_comm]; exact dF_exit_ge8 (hD := hD) hsepR hq hy' hfar⟩
  linarith


end WalkFamilies
end CoreLean

end
