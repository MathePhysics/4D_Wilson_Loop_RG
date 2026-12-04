import CoreLean.PairDirichletQuadratic
import CoreLean.SFVectorN

/-! The block neighbourhood of the quadratic Landau correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SequenceAverages SequenceIndex
  BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)

private theorem landau_d1_triangle (x y z : Fine) : d1 x z ≤ d1 x y + d1 y z := by
  unfold d1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show x i - z i = (x i - y i) + (y i - z i) by abel]
  exact cd_add_le _ _

private theorem landau_d1_comm (x y : Fine) : d1 x y = d1 y x := by
  exact Finset.sum_congr rfl fun _ _ => cd_sub_comm _ _

private theorem landau_Xc_d1 {j : ℕ} {y z z' : Fine} {i : Fin 4}
    (hz : z ∈ Xc S j y i) (hz' : z' ∈ Xc S j y i) : d1 z z' ≤ 5 * S.L ^ j := by
  let y' := ynext S j y i
  have hEnds : d1 y' y ≤ S.L ^ j := by
    unfold d1
    rw [Finset.sum_eq_single i]
    · simpa [y', ynext, unit] using (cd_intCast_le (N := SequenceAverages.N0 S) (S.L ^ j : ℕ))
    · intro k _ hk
      simp [y', ynext, unit, Pi.single_eq_of_ne hk, cd_zero]
    · simp
  have hCenter (x : Fine) (hx : x ∈ Xc S j y i) :
      ∃ p ∈ ({y, y'} : Finset Fine), d1 x p ≤ 4 * half S.L j := by
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨y, by simp, (S.d1_le_four_dinf _ _).trans
        (Nat.mul_le_mul_left _ (dinf_le_half_j S h))⟩
    · exact ⟨y', by simp, (S.d1_le_four_dinf _ _).trans
        (Nat.mul_le_mul_left _ (dinf_le_half_j S h))⟩
  have hCenterPair (p p' : Fine) (hp : p ∈ ({y, y'} : Finset Fine))
      (hp' : p' ∈ ({y, y'} : Finset Fine)) : d1 p p' ≤ S.L ^ j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
    · simp [d1, cd_zero]
    · rwa [landau_d1_comm]
    · exact hEnds
    · simp [d1, cd_zero]
  obtain ⟨p, hp, hzp⟩ := hCenter z hz
  obtain ⟨p', hp', hz'p⟩ := hCenter z' hz'
  have h0 := landau_d1_triangle z p z'
  have h1 := landau_d1_triangle p p' z'
  rw [landau_d1_comm p' z'] at h1
  have h2 := hCenterPair p p' hp hp'
  have h3 := two_half_add_one S.L_odd j
  omega

set_option maxHeartbeats 1600000 in
-- The nearest torus lift retains the ℓ¹ diameter of the two adjacent cubes.
private theorem landau_Xc_weighted_diameter (hRM : 5 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {j : ℕ} {y z z' : Fine} {i : Fin 4} (hq : (j, y, i) ∈ QB S)
    (hz : z ∈ Xc S j y i) (hz' : z' ∈ Xc S j y i) : S.dF z z' ≤ 5 * S.L := by
  have hq' := (PartitionUnity.mem_QB_iff (T := S) (j, y, i)).1 hq
  have hj : j ≤ S.k := by omega
  have he : ∃ e : Fine, S.ef e ∈ S.Ω j ∧ dinf z e ≤ 2 * S.L ^ j := by
    rcases hq'.2.2.2.1 with h | h
    · exact ⟨y, h, (dinf_Xc S hz).1⟩
    · refine ⟨ynext S j y i, ?_, (dinf_Xc S hz).2⟩
      rwa [ef_ynext]
  obtain ⟨e, he, hze⟩ := he
  have hη := eta_pos (k := S.k) S.Lpos
  have ha : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hzz := dinf_Xc_pair S hz hz'
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      projT (ellT S.L S.mT) (S.lift z + t • S.dlift z z') ∈ (S.toContSeq).D.Ω (j - 1) := by
    rw [D_Ω]
    apply S.layer_bonds_i hRM hj he
    have hA := S.dist_seg_le z z' ht
    have hB : dist (S.ef z) (S.ef e) ≤ (2 * (S.L : ℝ) ^ j) * eta S.L S.k := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hze) hη.le
    have hC : (dinf z z' : ℝ) * eta S.L S.k ≤ (2 * (S.L : ℝ) ^ j) * eta S.L S.k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hzz) hη.le
    have hTri := dist_triangle (projT (ellT S.L S.mT) (S.lift z + t • S.dlift z z')) (S.ef z) (S.ef e)
    have hp : 0 < (S.L : ℝ) ^ j * eta S.L S.k := mul_pos (pow_pos ha _) hη
    unfold sp
    linarith only [hA, hB, hC, hTri, hp]
  have hw := wdist_seg_le (S.toContSeq).D (S.lift z) (S.dlift z z') (j - 1) hmem
  rw [projT_lift, projT_lift_dlift, sum_abs_dlift, D_a] at hw
  have hs : 0 < sp S.L S.k (j - 1) := Lattices.sp_pos S.Lpos _
  have hd := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (inv_nonneg.mpr hs.le) (mul_nonneg (Nat.cast_nonneg _) hη.le)) hw
  change S.dF z z' ≤ _ at hd
  have hPow : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
    cases j with
    | zero => simpa using (show (1 : ℝ) ≤ S.L by exact_mod_cast S.Lpos)
    | succ j => simp [pow_succ']
  have h1 : (d1 z z' : ℝ) ≤ 5 * (S.L : ℝ) ^ j := by
    exact_mod_cast landau_Xc_d1 hz hz'
  refine hd.trans ((inv_mul_le_iff₀ hs).2 ?_)
  have hI := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))) hη.le
  simpa only [sp, mul_assoc, mul_left_comm, mul_comm] using hI

set_option maxHeartbeats 1600000 in
-- A determining centre remains in the same scale-j cube as its fine site.
private theorem landau_bc_mem_Xc (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {j : ℕ} {y x : Fine} {i : Fin 4} (hq : (j, y, i) ∈ QB S) (hx : x ∈ Xc S j y i) :
    bc S.toDomSeq x ∈ Xc S j y i := by
  have hq' := (PartitionUnity.mem_QB_iff (T := S) (j, y, i)).1 hq
  have hj : j ≤ S.k := by omega
  have hjD : j ≤ S.toDomSeq.k := hj
  have hLow := Xc_scale S hRM hq hx
  have hEnds (e : Fine) (he : S.ef e ∉ S.Ω (j + 1)) (hxe : x ∈ Blk S.toDomSeq j e) :
      bc S.toDomSeq x ∈ Blk S.toDomSeq j e := by
    have hxe' : cen S.L j x = e := (Finset.mem_filter.1 hxe).2
    have hNot : x ∉ S.toDomSeq.Ω (j + 1) := by
      intro h
      by_cases hj' : j + 1 ≤ S.toDomSeq.k
      · have hh := (S.toDomSeq.cells_succ hj' x).1 h
        change cen S.L j x ∈ S.toDomSeq.Ω (j + 1) at hh
        rw [hxe'] at hh
        exact he (S.mem_toDomSeq_Ω.1 hh)
      · rw [S.toDomSeq.Ω_empty (by omega)] at h
        exact h.elim
    have hUp : S.toDomSeq.sc x ≤ j := by
      by_contra hh
      exact hNot ((S.toDomSeq.mem_iff x (j + 1)).2 (by omega))
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, ?_⟩
    have hEq : S.toDomSeq.sc x = j ∨ S.toDomSeq.sc x + 1 = j := by omega
    rcases hEq with hEq | hEq
    · change cen S.L j (cen S.L (S.toDomSeq.sc x) x) = e
      rw [hEq, hxe']
      funext ν
      have hm : IsMul (S.L ^ j) (e ν) := by
        rw [← hxe']
        exact cen1_isMul j (x ν)
      exact (eq_cen1 S.L_odd (S.toDomSeq.dvd_N hjD) hm (by simp [cd_zero])).symm
    · rw [← hxe']
      funext ν
      change cen1 S.L j (cen1 S.L (S.toDomSeq.sc x) (x ν)) = cen1 S.L j (x ν)
      rw [← hEq]
      exact cen1_cen1 S.L_odd (S.toDomSeq.dvd_N (by simpa only [hEq] using hjD)) (x ν)
  rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_union.2 (Or.inl (hEnds y hq'.2.2.2.2.1 h))
  · have he : S.ef (ynext S j y i) ∉ S.Ω (j + 1) := by
      rw [ef_ynext]
      exact hq'.2.2.2.2.2
    exact Finset.mem_union.2 (Or.inr (hEnds _ he h))

/-- A fine bond contributing to the quadratic correction is in a
determining block at distance at most `5L` from the evaluation block. -/
theorem retained_landau_layerSupport_block_distance
    (hRM : 5 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {c : LBond S} {x : Fine} {i : Fin 4} {e : Fine × Fin 4}
    (hx : (x, i) ∈ layerAverageSupport S c) (he : e ∈ layerAverageSupport S c) :
    S.dF (bc S.toDomSeq x) (bc S.toDomSeq e.1) ≤ 5 * S.L := by
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    linarith [(show (0 : ℝ) ≤ S.L by positivity)]
  have hq := rowIndex_mem S c
  exact landau_Xc_weighted_diameter hRM hq
    (landau_bc_mem_Xc hRM' hq (Finset.mem_filter.1 hx).2.1)
    (landau_bc_mem_Xc hRM' hq (Finset.mem_filter.1 he).2.1)

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
/-- The quadratic vertex bound on the manuscript's determining block neighbourhood. -/
theorem retained_landau_quadratic_vertex_local {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (h2 : ∀ c, ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True) logM V c) 0)
    {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hRM : 5 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hZero : ∀ c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD,
      dirichletHpiTransposeCurrent hG ΩD V J c = 0)
    (hCurrent : ∀ c, c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J c‖ ≤ γ)
    (hProbe : ∀ (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) (c : LBond S) (m : ℝ), 0 ≤ m →
      (∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ m) →
      ‖PairConcrete.C2 S (fun _ => True) logM V (sgl S i x Z) A c‖ ≤
        if (x, i) ∈ layerAverageSupport S c
        then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0)
    (y : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (A : Forms) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L →
      z ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → ‖A j z‖ ≤ M) :
    ‖dirichletDelta2 hG ΩD V J A i x‖ ≤
      (48 * (N : ℝ) * K * (S.L : ℝ)^2) * γ * (a0 S * aB S y)⁻¹ ^ 2 * M := by
  have hRM' : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) by
      linarith [(show (0 : ℝ) ≤ S.L by positivity)])
  have hLocal (c : LBond S) (_ : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD)
      (hcx : (x, i) ∈ layerAverageSupport S c) (e : Fine × Fin 4)
      (he : e ∈ layerAverageSupport S c) : ‖A e.2 e.1‖ ≤ M := by
    let p : Bp S := ⟨bc S.toDomSeq e.1, bc_mem_detB S e.1⟩
    have hp : dB S y p ≤ 5 * S.L := by
      change S.dF y.1 (bc S.toDomSeq e.1) ≤ _
      rw [← bc_of_mem_blk S.toDomSeq y.2 hx]
      exact retained_landau_layerSupport_block_distance hRM hcx he
    exact hA p e.2 e.1 hp (mem_blk_bc S e.1)
  have hb := dirichletDelta2_local_of_probe hG ΩD V J h2 hK hγ hRM' hZero hCurrent
    hProbe A i x M hM hLocal
  have hs : vectorBlockSpacing S x = a0 S * aB S y := by
    unfold vectorBlockSpacing aB
    rw [← sc_bc S.toDomSeq x, bc_of_mem_blk S.toDomSeq y.2 hx]
  have h : ‖dirichletDelta2 hG ΩD V J A i x‖ ≤
      48 * (N : ℝ) * (K * (S.L : ℝ)^2 * γ * M) / (a0 S * aB S y)^2 := by
    apply (le_div_iff₀ (pow_pos (mul_pos (a0_pos S) (aB_pos S y)) _)).2
    rw [mul_comm, ← hs]
    exact hb
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, inv_pow]
  ring

end

end CoreLean.WalkLocal
