module

public import CoreLean.SBW2
public import CoreLean.WalkDomDiff
public import CoreLean.LocalUnitsAverages

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the identity of `R_C` at a configuration

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the identity" (l. 9939–9942), at `Ω_D = 𝕋` and at a
configuration whose links and block transports (of the sequence and of the local sequences) lie in `G^c`, where
`Δ'_𝖺(𝐔)` and the local operators of the cubes are invertible. `F = 𝒬_□ν = Q'^*Eh_□C_□h_□Eν` vanishes outside the
local Dirichlet domain `Ω_D^□ = cubeD` (`Qsd_corner_h_supp`: the values of `Eh_□…` are at the points of `𝐁` within
`(2/3)M_wa_j` of the centre, and `Q'^*` spreads them over their blocks, of side at most `M_wa_j`), as does `G'_□F`
(`Gp'_supp`); `lem:domain-difference`(ii) (`domain_diff_ii`) for both gives `hd1`, `hd2` of `rc_split` with
`Z = a₀^{-2}Z_□` (`dd_scaled`; the inverses `G_a = a₀²G'_{fine}`, `G_{a,□} = a₀²G'_{□,fine}` carry the factor `a₀²` of
`pi_facts`).
* `scalarCubeDir_univ`, `ZqL`, `Gp'_supp`, `Qsd_corner_h_supp`, `dd_scaled`, `rc_term_eq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- At `Ω_D = 𝕋` the part of the local domain kept by the compression is the whole local Dirichlet domain. -/
lemma scalarCubeDir_univ {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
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
    Qsd S U (blockSiteCorner hG S (S.ef ⁻¹' Set.univ) (hCDir S hM hR hD q g)) x = 0 := by
  classical
  set hqt := inD_of_inDdir S hM hR hD hq
  set y' := bc S.toDomSeq x with hy'
  change QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U
    (RpL S (blockSiteCorner hG S (S.ef ⁻¹' Set.univ) (hCDir S hM hR hD q g))) x = 0
  rw [QpseqStar_eq]
  change Ad (Wf S U y' x)⁻¹ (extB S (RpL S (blockSiteCorner hG S (S.ef ⁻¹' Set.univ)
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

/-- **`lem:domain-difference`(ii), scaled**: for `F` vanishing outside `Ω_D^□`,
`(G_a - G_{a,□})F = -G_a(a₀^{-2}Z_□)(G_{a,□}F)`, `G_a = a₀²G'`, `G_{a,□} = a₀²G'_□`. -/
theorem dd_scaled (U : Config N (SequenceAverages.N0 S))
    (hK : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR hq' hme heM))
      (DeltaS (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U))))
    (hΔ : IsUnit (DeltaC S U)) (F : Fine → Mat)
    (hF : ∀ x, x ∉ cubeD (S := S) hM hR hq' hme heM → F x = 0) :
    let a2 : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2
    let Ga : Op := a2 • Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' Set.univ)
    let Gqa : Op := a2 • Gp' (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U)
      (cubeD (S := S) hM hR hq' hme heM)
    let Z : Op := a2⁻¹ • ZqL hM hR hme heM hq' U
    (Ga - Gqa) F = -(Ga (Z (Gqa F))) := by
  intro a2 Ga Gqa Z
  have ha : a2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hG : ∀ v, Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' Set.univ) v = Ring.inverse (DeltaC S U) v := fun v => by
    rw [Set.preimage_univ, Gp'_univ, ← inverse_toCLM_apply S U hΔ v]
  have hdd := domain_diff_ii hM hR hq' hme heM U hK hΔ F hF
  set w : Fine → Mat := Gp' (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U)
    (cubeD (S := S) hM hR hq' hme heM) F with hw
  have e1 : (Ga - Gqa) F = a2 • (Ring.inverse (DeltaC S U) F - w) := by
    change a2 • Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' Set.univ) F - a2 • w = _
    rw [hG, smul_sub]
  have e2 : Ga (Z (Gqa F)) = a2 • Ring.inverse (DeltaC S U) (Zq hM hR hq' hme heM U w) := by
    change a2 • Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' Set.univ) (a2⁻¹ • ZqL hM hR hme heM hq' U (a2 • w)) = _
    rw [map_smul (ZqL hM hR hme heM hq' U) a2 w, smul_smul, inv_mul_cancel₀ ha, one_smul, hG, ZqL_apply]
  have hdd' : Ring.inverse (DeltaC S U) F - w = -(Ring.inverse (DeltaC S U) (Zq hM hR hq' hme heM U w)) := hdd
  rw [e1, e2, hdd', smul_neg]

end WalkFamilies
end CoreLean

end
