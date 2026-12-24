module

public import CoreLean.SBW36
public import CoreLean.SBW11

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: covariance of `E`, `h_□`, `χ_□`, `𝓘_□E`, `𝒬_□` and `G'_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "at the admissible pairs they
are … covariant". Under a gauge transformation `u` with values in `G^c`, with the cone conditions near `□` at `𝐔` and at
`𝐔^u` (`ConeHyp`): `E` commutes with `Ad_u` because `π` does (`proj_Ad`); `h_□`, `χ_□` are multiplications by real
functions; `C_□` is covariant (`localInv_gauge`); `Q'^*` at a site is covariant under the cone conditions at the centre of
its block (`Qsd_cov_at`), which hold where `h_□` does not vanish there (`qgood_pts_of_cone`), the value vanishing
otherwise; and `G'_□` is covariant by `Gp'_gauge` with the covariance of the concrete `Δ'` of the local sequence under the
chart conditions at its points of `𝐁` (`DeltaP_gauge_chart`, `cubeT_pts_good`).
* `corner_gauge`, `hC_gauge`, `chi_gauge`, `IE_gauge`, `Q1op_gauge`, `cubeGp'_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`E` is covariant** under gauge transformations with values in `G^c`. -/
lemma corner_gauge {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (u : Site (SequenceAverages.N0 T) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (f : Site (SequenceAverages.N0 T) → Mat) :
    blockSiteCorner hG T D (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (blockSiteCorner hG T D f x) := by
  classical
  funext x
  rw [blockSiteCorner_apply, blockSiteCorner_apply]
  split_ifs
  · exact proj_Ad hG (huG x) (f x)
  · simp [Ad]

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
/-- **`h_□` is covariant.** -/
lemma hC_gauge (q : Cube S hM hR) (u : Fine → GLN) (f : Fine → Mat) :
    hCDir S hM hR hD q (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (hCDir S hM hR hD q f x) := by
  funext x
  change ((hWDir S hM hR hD q x : ℝ) : ℂ) • Ad (u x) (f x) = Ad (u x) (((hWDir S hM hR hD q x : ℝ) : ℂ) • f x)
  rw [Ad_smul]

omit [NeZero N] in
/-- **`χ_□` is covariant.** -/
lemma chi_gauge (q : Cube S hM hR) (u : Fine → GLN) (f : Fine → Mat) :
    chiq (N := N) hM hR q (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (chiq hM hR q f x) := by
  funext x
  change ((chiC hM hR (q := q) x : ℝ) : ℂ) • Ad (u x) (f x) = Ad (u x) (((chiC hM hR (q := q) x : ℝ) : ℂ) • f x)
  rw [Ad_smul]

include hme heM in
/-- **`𝓘_□E` is covariant.** -/
lemma IE_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG (U.gauge u) q * hCDir S hM hR hD q *
        blockSiteCorner hG S DD : Op) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) ((hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
        hCDir S hM hR hD q * blockSiteCorner hG S DD : Op) f x) := by
  simp only [Module.End.mul_apply]
  rw [corner_gauge hG S DD u huG, hC_gauge hD q u, localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV,
    hC_gauge hD q u]

include hme heM in
/-- **`𝒬_□` is covariant.** -/
lemma Q1op_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    Q1op hG hM hR hme heM hD q (U.gauge u) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (Q1op hG hM hR hme heM hD q U f x) := by
  classical
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  -- the argument of `Q'^*`
  have hg : blockSiteCorner hG S DD (hCDir S hM hR hD q (blockDirichletLocalInv hM hR hme heM hD hG (U.gauge u) q
      (hCDir S hM hR hD q (blockSiteCorner hG S DD (fun x => Ad (u x) (f x)))))) =
      fun x => Ad (u x) (blockSiteCorner hG S DD (hCDir S hM hR hD q (blockDirichletLocalInv hM hR hme heM hD hG U q
        (hCDir S hM hR hD q (blockSiteCorner hG S DD f)))) x) := by
    rw [corner_gauge hG S DD u huG, hC_gauge hD q u, localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV,
      hC_gauge hD q u, corner_gauge hG S DD u huG]
  set g := blockSiteCorner hG S DD (hCDir S hM hR hD q (blockDirichletLocalInv hM hR hme heM hD hG U q
    (hCDir S hM hR hD q (blockSiteCorner hG S DD f)))) with hgd
  rw [Q1op_apply, Q1op_apply, hg]
  funext x
  by_cases h0 : hWDir S hM hR hD q (bc S.toDomSeq x) = 0
  · -- `h_□` vanishes at the block centre: both sides vanish
    have hz : g (bc S.toDomSeq x) = 0 := by
      simp only [hgd]
      rw [blockSiteCorner_apply]
      split_ifs
      · change piProj hG (((hWDir S hM hR hD q (bc S.toDomSeq x) : ℝ) : ℂ) • _) = 0
        rw [h0]; simp [piProj]
      · rfl
    have h1 : Qsd S (U.gauge u) (fun z => Ad (u z) (g z)) x = 0 := by
      rw [Qsd_val]
      show Ad (Wf S (U.gauge u) (bc S.toDomSeq x) x)⁻¹ (Ad (u (bc S.toDomSeq x)) (g (bc S.toDomSeq x))) = 0
      rw [hz]; simp [Ad]
    have h2 : Qsd S U g x = 0 := by
      rw [Qsd_val, hz]; simp [Ad]
    rw [h1, h2]; simp [Ad]
  · have h4 := mem_enl4_of_hW hM hR hD q h0
    exact Qsd_cov_at hnn U u g x (qgood_pts_of_cone hD hq hQU (SFBounds.bc_mem_detB S x) h4)
      (qgood_pts_of_cone hD hq hQV (SFBounds.bc_mem_detB S x) h4)

include hme heM in
/-- **`G'_□` is covariant** under the cone conditions near `□` at both configurations. -/
lemma cubeGp'_gauge {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (U.gauge u)
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U.gauge u))
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) f x) := by
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  have hn2 : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 2 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l := fun l => le_trans (by omega) (hn l)
  have hYc : SFCov.ChartBoth (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U u := fun y =>
    ⟨SFCov.QChart_of_QGood1 _ _ _ hn2 U _ _ _ (cubeT_pts_good hme heM hD hq he U hQU y),
      SFCov.QChart_of_QGood1 _ _ _ hn2 (U.gauge u) _ _ _ (cubeT_pts_good hme heM hD hq he (U.gauge u) hQV y)⟩
  have hG := Gp'_gauge (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U (U.gauge u) u
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (SFCov.DeltaP_gauge_chart (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U u hYc 1)
  have h2 := congrArg (fun P => P * SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u) hG
  simp only [mul_assoc] at h2
  rw [SFCov.AdL0_inv_mul (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u, mul_one] at h2
  exact congrArg (fun P => P f) h2

end WalkFamilies
end CoreLean

end
