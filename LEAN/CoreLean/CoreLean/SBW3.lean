module

public import CoreLean.SBW2
public import CoreLean.WalkDomDiff
public import CoreLean.WalkWideDomain
public import CoreLean.LocalUnitsAverages

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the identity of `R_C` at a configuration

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the identity" (l. 9939–9942), at a
configuration whose links and block transports (of the sequence and of the local sequences) lie in `G^c`, where
`Δ'_𝖺(𝐔)` on `Ω_D` and the local operators of the cubes are invertible. `F = 𝒬_□ν = Q'^*Eh_□C_□h_□Eν` vanishes outside the
ball `cubeD` of the local Dirichlet domain `Ω_D^□ = Ω_D ∩ cubeD` (`Qsd_corner_h_supp`: the values of `Eh_□…` are at the points of `𝐁` within
`(2/3)M_wa_j` of the centre, and `Q'^*` spreads them over their blocks, of side at most `M_wa_j`), as does `G'_□F`
(`Gp'_supp`); `lem:domain-difference`(ii) for both gives `hd1`, `hd2` of `rc_split` with
`Z = a₀^{-2}Z_□` (`dd_scaled`; the inverses `G_a = a₀²G'_{fine}`, `G_{a,□} = a₀²G'_{□,fine}` carry the factor `a₀²` of
`pi_facts`).
* `scalarCubeDir_univ`, `ZqL`, `Gp'_supp`, `Qsd_corner_h_supp`, `dd_scaled`;
* `corner_Qd_wide`: `EQ' = πQ'` on the functions which vanish off a wide domain. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- At `Ω_D = 𝕋` the part of the local domain kept by the compression is the whole local Dirichlet domain. -/
lemma scalarCubeDir_univ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    scalarCubeDir (S := S) hM hR hme heM hD q = cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := by
  classical
  unfold scalarCubeDir
  rw [dif_pos hq, Set.preimage_univ, Set.univ_inter]

variable {q : Cube S hM hR} (hq' : (WalkBridge.toDomains S hM hR).InD q)

/-- **`Z_□` as a linear map**: `Δ'_𝖺 - Π_{Ω_D^□}Δ'_{𝖺,□}` (`Zq`, `ZqL_apply`). -/
def ZqL (U : Config N (SequenceAverages.N0 S)) : Op :=
  DeltaS S.toDomSeq U (Wf S U) -
    piD (cubeD (S := S) hM hR hq' hme heM) *
      (DeltaS (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U) : Op)

lemma ZqL_apply (U : Config N (SequenceAverages.N0 S)) (w : Fine → Mat) :
    ZqL hM hR hme heM hq' U w = Zq hM hR hq' hme heM U w := rfl

omit [NeZero N] in
/-- The local inverse vanishes outside its domain. -/
lemma Gp'_supp (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (C : Set (Site (SequenceAverages.N0 T)))
    (F : Site (SequenceAverages.N0 T) → Mat) {x : Site (SequenceAverages.N0 T)} (hx : x ∉ C) :
    Gp' T.toDomSeq U (Wf T U) C F x = 0 := by
  have h := P_cinv (piD_idem (N := N) C) (T := DeltaS T.toDomSeq U (Wf T U)) F
  have h2 := congrFun h x
  rw [piD_apply] at h2
  rw [if_neg hx] at h2
  exact h2.symm

/-- **`Q'^*Eh_□g` vanishes outside the local Dirichlet domain.** -/
theorem Qsd_corner_h_supp (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (g : Fine → Mat) {x : Fine}
    (hx : x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) :
    Qsd S U (blockSiteCorner hG S (S.ef ⁻¹' ΩD) (hCDir S hM hR hD q g)) x = 0 := by
  classical
  set hqt := inD_of_inDdir S hM hR hD hq
  set y' := bc S.toDomSeq x with hy'
  change QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U
    (RpL S (blockSiteCorner hG S (S.ef ⁻¹' ΩD) (hCDir S hM hR hD q g))) x = 0
  rw [QpseqStar_eq]
  change Ad (Wf S U y' x)⁻¹ (extB S (RpL S (blockSiteCorner hG S (S.ef ⁻¹' ΩD)
    (hCDir S hM hR hD q g))) y') = 0
  rw [extB_RpL, if_pos (bc_mem_detB S x), blockSiteCorner_apply]
  by_cases h0 : hWDir S hM hR hD q y' = 0
  · have hz : hCDir S hM hR hD q g y' = 0 := by
      change ((hWDir S hM hR hD q y' : ℝ) : ℂ) • g y' = 0
      rw [h0]; simp
    rw [hz]
    split_ifs
    · rw [show piProj hG (0 : Mat) = 0 by simpa using proj_smul hG 0 (0 : Mat)]; simp [Ad]
    · simp [Ad]
  · exfalso
    apply hx
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have ha0 := SequenceAverages.a0_pos S
    have hs := sM_pos (S := S) q.1
    have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    have hscy : S.toDomSeq.sc y' ≤ (q.1 : ℕ) + 1 :=
      WalkLocal.sc_le_of_near hM hR hqt (by linarith)
    have hxb := SFBounds.mem_blk_bc S x
    have hd1 := SFBounds.dinf_lt_of_blk S hxb
    have hyx : dist (S.ef y') (S.ef x) < (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S := by
      rw [dist_eq_norm]
      show ‖emb S.L S.k S.mT y' - emb S.L S.k S.mT x‖ < _
      rw [norm_emb_sub S.Lpos (N0_eq S), Blocks.dinf_comm]
      exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)
    have hp : (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S ≤ sM S q.1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscy) ha0.le).trans (pow_succ_a0_le q.1 hM)
    have hxc : dist (S.ef x) (cubeC hM hR (q := q)) < 2 * sM S q.1 := by
      have := dist_triangle (S.ef x) (S.ef y') (cubeC hM hR (q := q))
      rw [dist_comm] at hyx
      linarith
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0
    have : (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
        ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
    rw [this]
    have h0' : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (Lattices.sp_pos (k := S.k) S.Lpos i).le)
    push_cast at h0' ⊢
    linarith

/-- **`lem:domain-difference`(ii), scaled**: for `F` vanishing outside the ball `cubeD` of `□`,
`(G_a - G_{a,□})F = -G_a(a₀^{-2}Z_□)(G_{a,□}F)`, `G_a = a₀²G'` on `Ω_D`, `G_{a,□} = a₀²G'_□` on
`Ω_D^□ = Ω_D ∩ cubeD`. Both inverses see `F` on `Ω_D` only, and there the projections of `Ω_D^□` and of the ball agree,
so that `Z_□` is formed with the ball. -/
theorem dd_scaled {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (hK : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U)))) (F : Fine → Mat)
    (hF : ∀ x, x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM → F x = 0) :
    let a2 : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2
    let Ga : Op := a2 • Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' ΩD)
    let Gqa : Op := a2 • Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) (scalarCubeDir (S := S) hM hR hme heM hD q)
    let Z : Op := a2⁻¹ • ZqL hM hR hme heM (inD_of_inDdir S hM hR hD hq) U
    (Ga - Gqa) F = -(Ga (Z (Gqa F))) := by
  classical
  intro a2 Ga Gqa Z
  have ha : a2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hC : scalarCubeDir (S := S) hM hR hme heM hD q =
      S.ef ⁻¹' ΩD ∩ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := dite_eq_left hq
  set D : Set Fine := S.ef ⁻¹' ΩD with hDd
  set B : Set Fine := cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hB
  set C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q with hCd
  let ΔS : Op := DeltaS S.toDomSeq U (Wf S U)
  let ΔT : Op := DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
  have hPD := piD_idem (N := N) D
  have hPC := piD_idem (N := N) C
  let w : Fine → Mat := cinv (piD C) ΔT F
  -- the projections of `C` and of the ball agree on `D`
  have hDB : ∀ v : Fine → Mat, piD D (piD B v) = piD C v := fun v => funext fun x => by
    rw [piD_apply, piD_apply, piD_apply, hC]
    by_cases h1 : x ∈ D <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
  have hCF : piD C F = piD D F := by
    rw [← hDB]
    refine congrArg (piD D) (funext fun x => ?_)
    rw [piD_apply]
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx, hF x hx]
  have hDw : piD D w = w := by
    have h : piD C w = w := P_cinv hPC F
    rw [← h, ← hDB, hPD]
  have e1 : cinv (piD D) ΔS (ΔS w) = w := by
    have h := cinv_T_P (T := ΔS) hPD hΔ w
    rwa [hDw] at h
  have e2 : cinv (piD D) ΔS (piD B (ΔT w)) = cinv (piD D) ΔS F := by
    rw [← cinv_P (T := ΔS) hPD (piD B (ΔT w)), hDB, P_T_cinv (T := ΔT) hPC hK F, hCF, cinv_P hPD]
  have e3 : cinv (piD D) ΔS (ZqL hM hR hme heM (inD_of_inDdir S hM hR hD hq) U w) = w - cinv (piD D) ΔS F := by
    change cinv (piD D) ΔS (ΔS w - piD B (ΔT w)) = _
    rw [map_sub, e1, e2]
  change a2 • cinv (piD D) ΔS F - a2 • w =
    -(a2 • cinv (piD D) ΔS (a2⁻¹ • ZqL hM hR hme heM (inD_of_inDdir S hM hR hD hq) U (a2 • w)))
  rw [map_smul (ZqL hM hR hme heM (inD_of_inDdir S hM hR hD hq) U) a2 w, smul_smul, inv_mul_cancel₀ ha, one_smul, e3,
    smul_sub, neg_sub]

omit [NeZero N] in
/-- A block of `𝐁` which is not contained in a wide domain is a point off the domain: its scale is zero, since the
blocks of the scales `≥ 1` consist of points of `Ω_1`. -/
lemma point_of_not_blk_subset {D : Set Fine} (hW : WideDom S D) {z : Fine} (hz : z ∈ detB S.toDomSeq)
    (hnot : ¬ ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z, x ∈ D) :
    z ∉ D ∧ ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z, x = z := by
  push Not at hnot
  obtain ⟨x, hx, hxD⟩ := hnot
  have hpt : ∀ x' ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z, S.toDomSeq.sc z = 0 → x' = z := by
    intro x' hx' h0
    obtain ⟨h1, h2⟩ := sc_mem_blk S.toDomSeq hz hx'
    rw [← h2]
    change x' = Blocks.cen S.L (S.toDomSeq.sc x') x'
    rw [h1, h0]
    exact (cen_zero S x').symm
  have hsc : S.toDomSeq.sc z = 0 := by
    by_contra h
    refine hxD ((hW.hwide x ?_).1)
    rw [← S.mem_toDomSeq_Ω]
    refine (S.toDomSeq.mem_iff x 1).2 ?_
    rw [(sc_mem_blk S.toDomSeq hz hx).1]
    omega
  exact ⟨hpt x hx hsc ▸ hxD, fun x' hx' => hpt x' hx' hsc⟩

/-- **`EQ' = πQ'` on the functions which vanish off a wide domain** `D`: a value of `Q'f` at a point of `𝐁` whose block
is not contained in `D` is the value of `f` at a point off `D`. -/
theorem corner_Qd_wide {D : Set Fine} (hW : WideDom S D) (U : Config N (SequenceAverages.N0 S)) :
    blockSiteCorner hG S D * (Qd S U * piD D) = piF0 hG Set.univ * (Qd S U * piD D) := by
  classical
  refine LinearMap.ext fun v => funext fun z => ?_
  change blockSiteCorner hG S D (Qd S U (piD D v)) z = piF0 hG Set.univ (Qd S U (piD D v)) z
  have hp : piF0 hG Set.univ (Qd S U (piD D v)) z = piProj hG (Qd S U (piD D v) z) := by simp [piF0]
  rw [blockSiteCorner_apply, hp]
  by_cases hBD : z ∈ BD S D
  · rw [ite_eq_left hBD]
  · rw [ite_eq_right hBD]
    have h0 : Qd S U (piD D v) z = 0 := by
      by_cases hz : z ∈ detB S.toDomSeq
      · obtain ⟨hzD, hpt⟩ := point_of_not_blk_subset hW hz fun h => hBD (Finset.mem_filter.2 ⟨hz, h⟩)
        rw [show Qd S U (piD D v) z =
            Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (piD D v) (toBP S z hz) from dite_eq_left hz,
          Qpseq_eq, ptOfBP_toBP S z hz]
        simp only [avgW]
        rw [Finset.sum_eq_zero fun o ho => ?_, smul_zero]
        have hx := phi_mem (S := S.toDomSeq) ((S.toDomSeq).sc z) ((S.toDomSeq).sc_le z)
          ((S.mem_detB_iff_inLat z).mp hz) ho
        rw [hpt _ hx, piD_apply, ite_eq_right hzD]
        simp [Ad]
      · exact dite_eq_right hz
    rw [h0]
    simpa using (proj_smul hG 0 (0 : Mat)).symm

end WalkFamilies
end CoreLean

end
