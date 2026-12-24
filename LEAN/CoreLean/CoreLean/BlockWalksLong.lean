module

public import CoreLean.WalkLinkCount
public import CoreLean.WalkCubeDistF
public import CoreLean.SFIMSBounds
public import CoreLean.LocalUnitsFinal

@[expose] public section

/-! # `lem:block-walks`(ii): the terms left out are long; the count `N_𝒟`

BALABAN_CORE.tex, l. 10251 ("The terms left out are long") and the count before `lem:walk-expansion-product` (l. 9776),
with the separation `27M/M_w ≥ 27(20 + 2R_W)L` (`R` in the formalisation). For `□ ∈ 𝒟_j` and a walk `ω` with the radii
`0` and `X(ω) ⊄ □̃^{32L}`:

* `far_of_long`: a cube `□_l` of `ω` with `□̃_l⁹ ⊄ □̃^{32L}` has `□̃_l⁹` outside `□̃^{11L}`. If `j_l ≤ j + 1`, the points of
  `□̃_l⁹` are within `20M_wa_{j+1} = 20LM_wa_j` of a point outside `□̃^{32L}`; if `j_l ≥ j + 2`, the cell of `□_l` lies in
  `Ω_{j_l}` and the cell of `□` has a point outside `Ω_{j+1} ⊃ Ω_{j_l-1}`, at the distance more than `RM_wa_{j_l-1}`
  (`sep`), whence the points of `□̃_l⁹` are far from `□` (the core's argument, with the cells of the walk cubes);
* `dF_exit_ge`: `d(y, z) ≥ 11M_w` for `y ∈ □̃⁰` and `z` outside `□̃^{11L}`: up to its first exit from `□̃^{11L}` a path
  stays outside `Ω_{j+2}` (`near_not_mem_succ2_gen`), where the weight is at least `a_{j+1}⁻¹`, and it runs over the
  distance at least `11LM_wa_j` (`mul_dist1_le_wlen`);
* `long_dist_ge`: `d_ω(y, y') ≥ 22M_w` for `y, y' ∈ □̃⁰` (`d_ω` splits at the point in `□̃_l⁹`, `pathCost_ge_mid`);
* `card_pointKeys_le`: a site lies in `□̃^{r+4}` for at most `N_𝒟 = 3(R_W + 1)(2R_W + 11)⁴` keys `(□, r)`: the scale of
  `□` is within one of that of the site, and there are at most `(2R_W + 11)⁴` centres per scale and radius. -/

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks SFBounds

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

omit hM hR in
/-- **The path through `z_l`**: `d(y, z_l) + d(z_l, y') ≤` the length of the path `y, z₀, …, z_{n-1}, y'`. -/
lemma pathCost_ge_mid (y y' : Fine) (n : ℕ) (z : ℕ → Fine) {l : ℕ} (hl : l < n) :
    S.dF y (z l) + S.dF (z l) y' ≤ pathCost (S := S) y y' n z := by
  unfold pathCost
  have h1 : S.dF y (z l) ≤ S.dF y (z 0) + ∑ i ∈ Finset.range l, S.dF (z i) (z (i + 1)) :=
    (S.dF_triangle y (z 0) (z l)).trans (by have := dF_chain (S := S) z l; linarith)
  have h2 : S.dF (z l) (z (n - 1)) ≤ ∑ i ∈ Finset.Ico l (n - 1), S.dF (z i) (z (i + 1)) := by
    have hc := dF_chain (S := S) (fun i => z (l + i)) (n - 1 - l)
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_zero, show l + (n - 1 - l) = n - 1 by omega] at hc
    refine hc.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [add_assoc]
  have h3 := S.dF_triangle (z l) (z (n - 1)) y'
  have hsplit := Finset.sum_range_add_sum_Ico (fun i => S.dF (z i) (z (i + 1))) (show l ≤ n - 1 by omega)
  linarith

/-- **`d_ω(y, y') ≥ 2D`** if every point `z` of one enlarged cube `□̃_l^{r_l+9}` of `ω` has `d(y, z), d(z, y') ≥ D`. -/
lemma dist_ge_of_far_cube (ω : RWalk hD RW) (y y' : Fine) {l : ℕ} (hl : l < ω.cubes.length) {D : ℝ}
    (h : ∀ z ∈ enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9), D ≤ S.dF y z ∧ D ≤ S.dF z y') :
    2 * D ≤ ω.dist y y' := by
  rw [ω.dist_eq]
  refine le_csInf (ω.costs_nonempty y y') ?_
  rintro d ⟨z, hz, rfl⟩
  have h1 := h (z l) (hz l hl)
  have h2 := pathCost_ge_mid (S := S) y y' ω.cubes.length z hl
  linarith

omit hM hR in
lemma sM_mono {m n : ℕ} (h : m ≤ n) : sM S m ≤ sM S n := by
  unfold sM sp
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have he := eta_pos (k := S.k) S.Lpos
  have : (S.L : ℝ) ^ m ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL h
  have h0 : (0 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this he.le) h0

include hD in
/-- **A far cube of a long walk**: if `□_p` has a point of `□̃_p⁹` outside `□̃^{32L}`, then `□̃_p⁹` lies outside
`□̃^{11L}`. -/
lemma far_of_long (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q p : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hp : (toDomainsDirichlet S hM hR hD).InD p) {w₀ z : Fine}
    (hw₀ : w₀ ∈ enl p 9) (hw₀' : w₀ ∉ enl q (32 * S.L)) (hz : z ∈ enl p 9) :
    (((11 * S.L : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q)) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsq := sM_pos (S := S) q.1
  have hsp := sM_pos (S := S) p.1
  have hRW0 : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  have dz : dist (S.ef z) (cubeC hM hR (q := p)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S p.1 := hz
  have dw : dist (S.ef w₀) (cubeC hM hR (q := p)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S p.1 := hw₀
  have dw' : (((32 * S.L : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef w₀) (cubeC hM hR (q := q)) := not_le.mp hw₀'
  push_cast at dz dw dw' ⊢
  have hzw : dist (S.ef w₀) (cubeC hM hR (q := q)) ≤
      dist (S.ef z) (cubeC hM hR (q := q)) + (dist (S.ef z) (cubeC hM hR (q := p)) +
        dist (S.ef w₀) (cubeC hM hR (q := p))) := by
    have h1 := dist_triangle (S.ef w₀) (S.ef z) (cubeC hM hR (q := q))
    have h2 := dist_triangle_right (S.ef w₀) (S.ef z) (cubeC hM hR (q := p))
    linarith
  rcases le_or_gt (p.1 : ℕ) ((q.1 : ℕ) + 1) with hpj | hpj
  · -- `j_p ≤ j + 1`: the points of `□̃_p⁹` are within `20LM_wa_j` of `w₀`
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
    have hzG : dist (S.ef z) Gp ≤ 11 * (S.L * sM S i) := by
      have := dist_triangle (S.ef z) (cubeC hM hR (q := p)) Gp
      rw [dist_comm (cubeC hM hR (q := p)) Gp] at this
      rw [hspi] at dz dGp
      linarith
    have hzz₀ : (S.R - 11 * S.L) * sM S i < dist (S.ef z) z₀ := by
      have := dist_triangle z₀ (S.ef z) Gp
      rw [dist_comm z₀ (S.ef z)] at this
      have e2 : (S.R - 11 * S.L) * sM S i = S.R * sM S i - 11 * (S.L * sM S i) := by ring
      rw [e2]
      linarith
    have hRL : 11 * (S.L : ℝ) ≤ S.R := by nlinarith
    have hA : (11 * (S.L : ℝ) + 2) * sM S q.1 ≤ (S.R - 11 * S.L) * (S.L * sM S q.1) := by
      have : 11 * (S.L : ℝ) + 2 ≤ (S.R - 11 * S.L) * S.L := by nlinarith
      nlinarith
    have hB : (S.R - 11 * S.L) * (S.L * sM S q.1) ≤ (S.R - 11 * S.L) * sM S i :=
      mul_le_mul_of_nonneg_left hsi (by linarith)
    have := dist_triangle (S.ef z) (cubeC hM hR (q := q)) z₀
    rw [dist_comm (cubeC hM hR (q := q)) z₀] at this
    linarith

include hD in
/-- **The exit from `□̃^{11L}`**: `d(y, z) ≥ 11M_w` for `y ∈ □̃⁰` and `z` outside `□̃^{11L}`. -/
theorem dF_exit_ge (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y z : Fine} (hy : y ∈ enl q 0)
    (hz : (((11 * S.L : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q))) :
    11 * (S.L : ℝ) ^ S.mM ≤ S.dF y z := by
  set c := cubeC hM hR (q := q) with hcdef
  set ρ₁ := (((11 * S.L : ℕ) : ℝ) + 1) * sM S q.1 with hρ₁
  have hW := isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)
  have hsM := sM_pos (S := S) q.1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRW0 : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  have hy' : dist (S.ef y) c ≤ sM S q.1 := by
    have h : dist (S.ef y) c ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    simpa using h
  have hρs : sM S q.1 + 11 * S.L * sM S q.1 = ρ₁ := by rw [hρ₁]; push_cast; ring
  have hLs : 0 < (S.L : ℝ) * sM S q.1 := by positivity
  -- the weight on the ball of the radius `ρ₁`
  set D := (S.toContSeq).D with hD'
  have hwt : ∀ w : Tor (ellT S.L S.mT), dist w c ≤ ρ₁ → ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ ≤ D.weight w := by
    intro w hw
    have hn : w ∉ S.Ω ((q.1 : ℕ) + 2) :=
      near_not_mem_succ2_gen (ρ := ((11 * S.L : ℕ) : ℝ) + 1) (by push_cast; nlinarith) hW hw
    have hsc : D.scale w ≤ (q.1 : ℕ) + 1 := by
      by_contra h
      have hm := (D.mem_scale w).1
      rw [D_Ω] at hm
      exact hn (S.Ω_anti (by omega) hm)
    unfold DomainData.weight
    exact inv_anti₀ (D.a_pos' _) (D.a_mono _ _ hsc)
  have hw0 : 0 ≤ ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ := inv_nonneg.mpr (D.a_pos' _).le
  -- `w₀ · 11LM_wa_j = 11M_w`
  have ha : (S.toContSeq).a ((q.1 : ℕ) + 1) = S.L * (S.toContSeq).a q.1 := by
    rw [show (S.toContSeq).a ((q.1 : ℕ) + 1) = sp S.L S.k ((q.1 : ℕ) + 1) from (S.sp_eq_aa _).symm,
      show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa _).symm, sp_succ]
  have hsMa : sM S q.1 = (S.L : ℝ) ^ S.mM * (S.toContSeq).a q.1 := by
    rw [show (S.toContSeq).a q.1 = sp S.L S.k q.1 from (S.sp_eq_aa _).symm]
    unfold sM
    push_cast
    ring
  have ha0 : 0 < (S.toContSeq).a q.1 := D.a_pos' _
  have hval : ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ * (11 * S.L * sM S q.1) = 11 * (S.L : ℝ) ^ S.mM := by
    rw [ha, hsMa]
    field_simp
  have key : ∀ P : TPath (ellT S.L S.mT) (S.ef y) (S.ef z),
      ENNReal.ofReal (11 * (S.L : ℝ) ^ S.mM) ≤ wlen D P.γ 0 P.T := by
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
    have hd1 : 11 * S.L * sM S q.1 ≤ dist1 (S.ef y) (g t1) := by
      have h2 : ρ₁ ≤ dist (g t1) c := ht1.2
      have h3 := dist_triangle (g t1) (S.ef y) c
      rw [dist_comm (g t1) (S.ef y)] at h3
      exact (by linarith : 11 * S.L * sM S q.1 ≤ dist (S.ef y) (g t1)).trans (dist_le_dist1 _ _)
    have hval' : 11 * (S.L : ℝ) ^ S.mM ≤ ((S.toContSeq).a ((q.1 : ℕ) + 1))⁻¹ * dist1 (S.ef y) (g t1) := by
      rw [← hval]
      exact mul_le_mul_of_nonneg_left hd1 hw0
    exact (ENNReal.ofReal_le_ofReal hval').trans (hR.trans hmono)
  show _ ≤ (wdist D (S.ef y) (S.ef z)).toReal
  exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 (le_iInf key)

include hD in
/-- **The terms left out are long**: a walk with the radii `0` and `X(ω) ⊄ □̃^{32L}` has `d_ω(y, y') ≥ 22M_w` for
`y, y' ∈ □̃⁰`. -/
theorem long_dist_ge (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (ω : RWalk hD RW) (hrad : ∀ c ∈ ω.cubes, c.2 = 0)
    (hlong : ¬ ω.X ⊆ enl q (32 * S.L)) {y y' : Fine} (hy : y ∈ enl q 0) (hy' : y' ∈ enl q 0) :
    22 * (S.L : ℝ) ^ S.mM ≤ ω.dist y y' := by
  obtain ⟨w₀, hw₀X, hw₀n⟩ := Set.not_subset.1 hlong
  simp only [RWalk.X, Set.mem_iUnion] at hw₀X
  obtain ⟨c, hc, hw₀c⟩ := hw₀X
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hc
  have hc0 := hrad _ hc
  have hp := (ω.mem _ hc).1
  have h := dist_ge_of_far_cube ω y y' hl (D := 11 * (S.L : ℝ) ^ S.mM) fun z hz => by
    rw [hc0] at hz hw₀c
    have hfar := far_of_long (hD := hD) hsepR hq hp hw₀c hw₀n hz
    exact ⟨dF_exit_ge (hD := hD) hsepR hq hy hfar, by rw [S.dF_comm]; exact dF_exit_ge (hD := hD) hsepR hq hy' hfar⟩
  linarith

/-! ### The count `N_𝒟` -/

open Classical in
variable (hD) in
/-- The keys `(□, r)` of the enlarged cubes `□̃^{r+4}` containing a site. -/
def pointKeys (x : Fine) : Finset (Cube S hM hR × Fin (RW + 1)) :=
  Finset.univ.filter fun pr => (toDomainsDirichlet S hM hR hD).InD pr.1 ∧ x ∈ enl pr.1 (pr.2 + 4)

open Classical in
/-- **The count `N_𝒟`**: a site lies in `□̃^{r+4}` for at most `3(R_W + 1)(2R_W + 11)⁴` keys `(□, r)`. -/
theorem card_pointKeys_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (x : Fine) :
    ((pointKeys hD (RW := RW) x).card : ℝ) ≤ countND RW := by
  let T := WalkBridge.toScales S hM hR
  let K := 2 * RW + 11
  let A := Finset.univ.filter fun i : Fin (T.k + 1) =>
    (i : ℕ) ≤ (S.toDomSeq).sc x + 1 ∧ (S.toDomSeq).sc x ≤ (i : ℕ) + 1
  let u := WalkBridge.lift S x
  let F (i : Fin (T.k + 1)) := Fintype.piFinset fun μ : Fin 4 =>
    Finset.univ.filter fun m : ZMod (T.P i) => |rep T.hℓ (u μ - corner (T.s i) m)| ≤ ((RW : ℝ) + 5) * T.s i
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R := by exact_mod_cast hsep
  have hRW0 : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  have hsub : pointKeys hD (RW := RW) x ⊆ (A.sigma F) ×ˢ (Finset.univ : Finset (Fin (RW + 1))) := by
    rintro ⟨p, t⟩ hpt
    obtain ⟨-, hp, hxp⟩ := Finset.mem_filter.mp hpt
    dsimp only at hp hxp
    have ht : (t : ℕ) ≤ RW := Nat.lt_succ_iff.mp t.2
    have ht' : ((t : ℕ) : ℝ) ≤ RW := by exact_mod_cast ht
    have hWp := isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hp)
    have dp : dist (S.ef x) (cubeC hM hR (q := p)) ≤ (((t : ℕ) : ℝ) + 5) * sM S p.1 := by
      have h : dist (S.ef x) (cubeC hM hR (q := p)) ≤ ((((t : ℕ) + 4 : ℕ) : ℝ) + 1) * sM S p.1 := hxp
      push_cast at h
      linarith
    -- the scale of `□` is within one of that of `x`
    have hout : S.ef x ∉ S.Ω ((p.1 : ℕ) + 2) :=
      near_not_mem_succ2_gen (ρ := ((t : ℕ) : ℝ) + 5) (by nlinarith) hWp dp
    have h1 : (S.toDomSeq).sc x ≤ (p.1 : ℕ) + 1 := by
      by_contra h
      exact hout ((S.toDomSeq.mem_iff x _).2 (by omega))
    have h2 : (p.1 : ℕ) ≤ (S.toDomSeq).sc x + 1 := by
      rcases Nat.eq_zero_or_pos (p.1 : ℕ) with h0 | h0
      · omega
      · have hin := near_mem_prev_gen (ρ := ((t : ℕ) : ℝ) + 5) (by nlinarith) hWp h0 dp
        by_contra h
        have h' : S.ef x ∈ S.Ω ((S.toDomSeq).sc x + 1) := S.Ω_anti (by omega) hin
        have := (S.toDomSeq.mem_iff x ((S.toDomSeq).sc x + 1)).1 h'
        omega
    refine Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩, ?_⟩,
      Finset.mem_univ _⟩
    dsimp only [F]
    rw [Fintype.mem_piFinset]
    intro μ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hd' : dT T.hℓ u (cen (T.s p.1) p.2) ≤ ((RW : ℝ) + 5) * T.s p.1 := by
      have e : dT T.hℓ u (cen (T.s p.1) p.2) = dist (S.ef x) (cubeC hM hR (q := p)) := by
        rw [dT_eq, dist_eq_norm]
        rfl
      rw [e]
      have hs0 := sM_pos (S := S) p.1
      have : (((t : ℕ) : ℝ) + 5) * sM S p.1 ≤ ((RW : ℝ) + 5) * sM S p.1 :=
        mul_le_mul_of_nonneg_right (by linarith) hs0.le
      exact dp.trans this
    exact (le_dT T.hℓ u (cen (T.s p.1) p.2) μ).trans hd'
  -- the scales: at most three
  have hA : A.card ≤ 3 := by
    have hinj : Set.InjOn (fun i : Fin (T.k + 1) => (i : ℕ)) (A : Set (Fin (T.k + 1))) :=
      fun a _ b _ h => Fin.ext h
    have hmap : A.image (fun i : Fin (T.k + 1) => (i : ℕ)) ⊆
        Finset.Icc ((S.toDomSeq).sc x - 1) ((S.toDomSeq).sc x + 1) := by
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr ⟨by omega, this.1⟩
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card hmap).trans ?_
    rw [Nat.card_Icc]
    omega
  -- the corners at one scale
  have hF : ∀ i ∈ A, (F i).card ≤ K ^ 4 := by
    intro i _
    dsimp only [F]
    rw [Fintype.card_piFinset]
    have : NeZero (T.P i) := ⟨by have := T.hP2 i; omega⟩
    have hsi := T.s_pos i
    have hWidth : 2 * (((RW : ℝ) + 5) * T.s i) / T.s i < (K : ℝ) := by
      rw [div_lt_iff₀ hsi]
      have hK : (K : ℝ) = 2 * (RW : ℝ) + 11 := by simp only [K]; push_cast; ring
      rw [hK]
      nlinarith
    calc ∏ μ : Fin 4, _ ≤ ∏ _μ : Fin 4, K :=
          Finset.prod_le_prod' fun _ _ => card_grid_corners_le T.hℓ hsi (T.hP' i) hWidth
      _ = K ^ 4 := by simp
  have hcard : (pointKeys hD (RW := RW) x).card ≤ 3 * (RW + 1) * (2 * RW + 11) ^ 4 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_sigma, Finset.card_univ, Fintype.card_fin]
    calc (∑ i ∈ A, (F i).card) * (RW + 1) ≤ (A.card * K ^ 4) * (RW + 1) := by
          gcongr
          exact Finset.sum_le_card_nsmul _ _ _ hF |>.trans (by simp)
      _ ≤ (3 * K ^ 4) * (RW + 1) := by gcongr
      _ = 3 * (RW + 1) * (2 * RW + 11) ^ 4 := by ring
  unfold countND
  exact_mod_cast hcard

end WalkFamilies
end CoreLean

end
