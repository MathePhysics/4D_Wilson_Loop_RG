import CoreLean.WalkBlockDirichlet
import CoreLean.WalkBlockIdentity
import CoreLean.WalkDirichletRemainder

/-! The first block remainder for the actual retained walk cubes. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox
  WalkBridge PartitionUnity CompressedInverse WalkIdentities
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- The retained determining points where the Dirichlet cutoff is nonzero. -/
noncomputable def blockDirichletCutoffData (q : (WalkBridge.toScales S hM hR).Idx) :
    Finset (Bp S) := by
  classical
  exact Finset.univ.filter fun z =>
    z.1 ∈ BD S (S.ef ⁻¹' ΩD) ∧ hWDir S hM hR hD q z.1 ≠ 0

/-- The block kernel of a retained cube, on the data of its clipped
Dirichlet domain. -/
noncomputable def blockDirichletLocalOp (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Op := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U
  else 0

/-- The local inverse used in the block walk. -/
noncomputable def blockDirichletLocalInv (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Op := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U
  else 0

/-- The given data averages with the Green operator of a clipped cube. -/
noncomputable def blockDirichletMixed (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Op := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    blockSiteKernel hG S (S.ef ⁻¹' ΩD) U
      (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (scalarCubeDir (S := S) hM hR hme heM hD q))
  else 0

private theorem chi_dirichlet_h (q : (WalkBridge.toScales S hM hR).Idx) :
    (chiq (N := N) hM hR q : Op) * hCDir S hM hR hD q = hCDir S hM hR hD q := by
  refine LinearMap.ext fun f => funext fun x => ?_
  change (chiC hM hR (q := q) x : ℂ) • ((hWDir S hM hR hD q x : ℂ) • f x) = _
  by_cases h0 : hWDir S hM hR hD q x = 0
  · simp [hCDir, h0]
  · have hnear := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD h0)
    have hs := sM_pos (S := S) q.1
    have hχ : chiC hM hR (q := q) x = 1 := ite_eq_left (by linarith)
    rw [hχ, Complex.ofReal_one, one_smul] <;> rfl

theorem block_chiq_corner (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let El : Op := blockSiteCorner hG T C
    chiq hM hR q * El = chiq hM hR q * blockSiteCorner hG S (S.ef ⁻¹' ΩD) := by
  classical
  dsimp only
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  refine LinearMap.ext fun f => funext fun (x : Fine) => ?_
  change (chiC hM hR (q := q) x : ℂ) • blockSiteCorner hG T C f x =
    (chiC hM hR (q := q) x : ℂ) • blockSiteCorner hG S D f x
  by_cases hx : chiC hM hR (q := q) x = 0
  · simp [hx]
  · have hnear := chiC_near hM hR x hx
    have hb := block_data_clip_near_iff hM hR hme heM hD hq hnear
    have hh : blockSiteCorner hG T C f x = blockSiteCorner hG S D f x := by
      by_cases hx' : x ∈ BD S D
      · exact ((blockSiteCorner_apply hG T C f x).trans (ite_eq_left (hb.2 hx'))).trans
          (((blockSiteCorner_apply hG S D f x).trans (ite_eq_left hx')).symm)
      · exact ((blockSiteCorner_apply hG T C f x).trans
          (ite_eq_right (fun hx'' => hx' (hb.1 hx'')))).trans
          (((blockSiteCorner_apply hG S D f x).trans (ite_eq_right hx')).symm)
    rw [hh]

private theorem block_chiq_forward (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) :
    let Q : Op := Qd (cubeT hM hR hq hme heM) U
    chiq hM hR q * Qd S U = chiq hM hR q * Q := by
  classical
  dsimp only
  let T := cubeT hM hR hq hme heM
  refine LinearMap.ext fun f => funext fun (x : Fine) => ?_
  change (chiC hM hR (q := q) x : ℂ) • Qd S U f x =
    (chiC hM hR (q := q) x : ℂ) • Qd T U f x
  by_cases hx : chiC hM hR (q := q) x = 0
  · simp [hx]
  · have hnear := chiC_near hM hR x hx
    have hs := sM_pos (S := S) q.1
    have hd : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
      linarith
    have hb := detB_near_iff hM hR hq hme heM hd
    congr 1
    by_cases hxB : x ∈ detB S.toDomSeq
    · have hxT := hb.2 hxB
      have eS : Qd S U f x = avgW S.toDomSeq (Wf S U) x f := by
        change extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f) x = _
        refine (dite_eq_left hxB).trans ?_
        exact (Qpseq_eq S U f _).trans (congrArg
          (fun z => avgW S.toDomSeq (Wf S U) z f) (ptOfBP_toBP S x hxB))
      have eT : Qd T U f x = avgW T.toDomSeq (Wf T U) x f := by
        change extB T (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U f) x = _
        refine (dite_eq_left hxT).trans ?_
        exact (Qpseq_eq T U f _).trans (congrArg
          (fun z => avgW T.toDomSeq (Wf T U) z f) (ptOfBP_toBP T x hxT))
      exact eS.trans ((avgW_local_eq hM hR hq hme heM U hnear f).trans eT.symm)
    · have eS : Qd S U f x = 0 := by
        change extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f) x = _
        exact dite_eq_right hxB
      have hxT : (x : Site (SequenceAverages.N0 T)) ∉ detB T.toDomSeq := fun h => hxB (hb.1 h)
      have eT : Qd T U f x = 0 := by
        change extB T (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U f) x = _
        exact dite_eq_right hxT
      exact eS.trans eT.symm

set_option maxHeartbeats 1500000 in
-- Both restrictions use determining sets with dependent lattice indices.
private theorem block_chiq_transpose (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) :
    let Qs : Op := Qsd (cubeT hM hR hq hme heM) U
    Qsd S U * chiq hM hR q = Qs * chiq hM hR q := by
  classical
  dsimp only
  let T := cubeT hM hR hq hme heM
  let ψ := chiC hM hR (q := q)
  refine LinearMap.ext fun f => ?_
  let w := hmul ψ f
  have hS : extB S (RpL S w) = hmul ψ (extB S (RpL S f)) := by
    funext x
    rw [extB_RpL S w x]
    change _ = (ψ x : ℂ) • extB S (RpL S f) x
    rw [extB_RpL S f x]
    split_ifs <;> simp [w, hmul]
  have hT : extB T (RpL T w) = hmul ψ (extB S (RpL S f)) := by
    funext (x : Fine)
    change extB T (RpL T w) x = (ψ x : ℂ) • extB S (RpL S f) x
    rw [extB_RpL T w x, extB_RpL S f x]
    by_cases hx : ψ x = 0
    · have h0 : w x = 0 := by
        change (ψ x : ℂ) • f x = 0
        simp [hx]
      simp [hx, h0]
    · have hs := sM_pos (S := S) q.1
      have h' := chiC_near hM hR x hx
      have hnear : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
        linarith
      have hb := detB_near_iff hM hR hq hme heM hnear
      by_cases hSx : x ∈ detB S.toDomSeq
      · have hTx : (x : Site (SequenceAverages.N0 T)) ∈ detB T.toDomSeq := hb.2 hSx
        refine (ite_eq_left hTx).trans ?_
        rw [ite_eq_left hSx] <;> rfl
      · have hTx : (x : Site (SequenceAverages.N0 T)) ∉ detB T.toDomSeq :=
          fun h => hSx (hb.1 h)
        refine (ite_eq_right hTx).trans ?_
        rw [ite_eq_right hSx, smul_zero]
  change QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S w) =
    QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U (RpL T w)
  rw [QpseqStar_eq S U, QpseqStar_eq T U, hS, hT]
  exact QpStar_psi_local hM hR hq hme heM U (chiC_near hM hR) _

set_option maxHeartbeats 1600000 in
-- Compatibility is checked on the shared fine lattice of the two sequences.
/-- The global and clipped local data projections agree on the cutoff. -/
theorem block_corner_on_h (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let El : Op := blockSiteCorner hG T C
    blockSiteCorner hG S (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q =
      El * hCDir S hM hR hD q := by
  dsimp only
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let E : Op := blockSiteCorner hG S (S.ef ⁻¹' ΩD)
  let El : Op := blockSiteCorner hG T C
  let χ : Op := chiq hM hR q
  let H : Op := hCDir S hM hR hD q
  change E * H = El * H
  have hχ := chi_dirichlet_h (N := N) hM hR hD q
  have hχE := block_chiq_corner hM hR hme heM hD hG q hq
  change χ * El = χ * E at hχE
  have hE : E * χ = χ * E := blockSiteCorner_hmul hG S _ (chiC hM hR (q := q))
  have hEl : El * χ = χ * El := blockSiteCorner_hmul hG T C (chiC (S := S) hM hR (q := q))
  calc
    E * H = (χ * E) * H := by rw [← hE, mul_assoc, hχ]
    _ = (χ * El) * H := by rw [hχE]
    _ = El * H := by rw [← hEl, mul_assoc, hχ]

set_option maxHeartbeats 2100000 in
-- The site representations mix the two determining sets of the same lattice.
/-- The mixed and local block kernels agree between two near-cube cutoffs. -/
theorem block_mixed_chi (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    chiq hM hR q * blockDirichletMixed hM hR hme heM hD hG U q * chiq hM hR q =
      chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q * chiq hM hR q := by
  classical
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let E : Op := blockSiteCorner hG S D
  let El : Op := blockSiteCorner hG T C
  let χ : Op := chiq hM hR q
  let Ql : Op := Qd T U
  let Qsl : Op := Qsd T U
  let Gl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  have hχE := block_chiq_corner hM hR hme heM hD hG q hq
  change χ * El = χ * E at hχE
  have hE : E * χ = χ * E := blockSiteCorner_hmul hG S D (chiC hM hR (q := q))
  have hQ : χ * Qd S U = χ * Ql := block_chiq_forward hM hR hme heM U q hqt
  have hQs : Qsd S U * χ = Qsl * χ := block_chiq_transpose hM hR hme heM U q hqt
  have hleft : χ * E * Qd S U = χ * El * Ql := by
    calc χ * E * Qd S U = E * (χ * Qd S U) := by rw [← hE, mul_assoc]
      _ = E * (χ * Ql) := by rw [hQ]
      _ = χ * E * Ql := by rw [← mul_assoc, hE]
      _ = χ * El * Ql := by rw [hχE]
  have hEl : El * χ = χ * El := blockSiteCorner_hmul hG T C (chiC (S := S) hM hR (q := q))
  have hright : Qsd S U * E * χ = Qsl * El * χ := by
    calc
      _ = (Qsd S U * χ) * E := by rw [mul_assoc, hE, ← mul_assoc]
      _ = (Qsl * χ) * E := by rw [hQs]
      _ = (Qsl * χ) * El := by rw [mul_assoc, ← hχE, ← mul_assoc]
      _ = _ := by rw [mul_assoc, ← hEl, ← mul_assoc]
  have hY : blockDirichletMixed hM hR hme heM hD hG U q = blockSiteKernel hG S D U Gl := by
    unfold blockDirichletMixed
    exact dite_eq_left hq
  have hX : blockDirichletLocalOp hM hR hme heM hD hG U q = blockSiteKernel hG T C U Gl := by
    unfold blockDirichletLocalOp
    exact dite_eq_left hq
  rw [hY, hX]
  change χ * (E * Qd S U * Gl * Gl * Qsd S U * E) * χ =
    χ * (El * Ql * Gl * Gl * Qsl * El) * χ
  calc
    _ = (χ * E * Qd S U) * Gl * Gl * (Qsd S U * E * χ) := by noncomm_ring
    _ = (χ * El * Ql) * Gl * Gl * (Qsl * El * χ) := by rw [hleft, hright]
    _ = _ := by noncomm_ring

set_option maxHeartbeats 2100000 in
-- The site representations mix the two determining sets of the same lattice.
private theorem block_mixed_local (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    chiq hM hR q * blockDirichletMixed hM hR hme heM hD hG U q * hCDir S hM hR hD q =
      chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q * hCDir S hM hR hD q := by
  let χ : Op := chiq hM hR q
  let H : Op := hCDir S hM hR hD q
  let Y := blockDirichletMixed hM hR hme heM hD hG U q
  let X := blockDirichletLocalOp hM hR hme heM hD hG U q
  have hχ : χ * H = H := chi_dirichlet_h hM hR hD q
  change χ * Y * H = χ * X * H
  calc
    _ = (χ * Y * χ) * H := by rw [mul_assoc (χ * Y) χ H, hχ]
    _ = (χ * X * χ) * H := by rw [block_mixed_chi hM hR hme heM hD hG U q hq]
    _ = _ := by rw [mul_assoc (χ * X) χ H, hχ]

set_option maxHeartbeats 3200000 in
-- The local operator acts on projected data before it is lifted to the given sites.
/-- The first block remainder on a wide Dirichlet domain. The operator
formed by the local inverses has values in the retained data corner. -/
theorem first_remainder_block_dirichlet (U : Config N (SequenceAverages.N0 S))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let E : Op := blockSiteCorner hG S (S.ef ⁻¹' ΩD)
    let X := blockSiteOp hG S (S.ef ⁻¹' ΩD) U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let C₀ := WalkIdentities.G0 H L
    let R := -∑ q, RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
    X * C₀ * E = E - R * E ∧ E * C₀ = C₀ := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let E : Op := blockSiteCorner hG S D
  let X := blockSiteOp hG S D U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let Xl := blockDirichletLocalOp hM hR hme heM hD hG U
  let Y := blockDirichletMixed hM hR hme heM hD hG U
  let C₀ := WalkIdentities.G0 H L
  let R := -∑ q, RCterm' X (Y q) (Xl q) (chiq hM hR q) (H q) (L q)
  change X * C₀ * E = E - R * E ∧ E * C₀ = C₀
  have hE : E * E = E := blockSiteCorner_idem hG S D
  have hχ (q : (WalkBridge.toScales S hM hR).Idx) :
      chiq hM hR q * H q = H q := chi_dirichlet_h hM hR hD q
  have hq0 (q : (WalkBridge.toScales S hM hR).Idx)
      (hq : ¬ (toDomainsDirichlet S hM hR hD).InD q) : H q = 0 := by
    refine LinearMap.ext fun f => funext fun (x : Fine) => ?_
    change (hWDir S hM hR hD q x : ℂ) • f x = 0
    simp [hWDir, Domains.hpu, hq]
  have hlocal (q : (WalkBridge.toScales S hM hR).Idx) :
      chiq hM hR q * Y q * H q = chiq hM hR q * Xl q * H q := by
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · exact block_mixed_local hM hR hme heM hD hG U q hq
    · rw [hq0 q hq, mul_zero, mul_zero]
  have hinv (q : (WalkBridge.toScales S hM hR).Idx) :
      chiq hM hR q * Xl q * L q * H q * E = chiq hM hR q * H q * E := by
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let El : Op := blockSiteCorner hG T C
      have hXl : Xl q = blockSiteOp hG T C U := by
        dsimp only [Xl, blockDirichletLocalOp]
        exact dite_eq_left hq
      have hL : L q = blockSiteInverse hG T C U := by
        dsimp only [L, blockDirichletLocalInv]
        exact dite_eq_left hq
      have hi : Xl q * L q = El := by rw [hXl, hL]; exact blockSiteOp_inverse hG T C U (hKl q hq)
      have hχE : chiq hM hR q * El = chiq hM hR q * E :=
        block_chiq_corner hM hR hme heM hD hG q hq
      have hEH : E * H q = H q * E := blockSiteCorner_hmul hG S D (hWDir S hM hR hD q)
      calc
        _ = chiq hM hR q * (Xl q * L q) * H q * E := by noncomm_ring
        _ = chiq hM hR q * E * H q * E := by rw [hi, hχE]
        _ = chiq hM hR q * (E * H q) * E := by noncomm_ring
        _ = (chiq hM hR q * H q) * (E * E) := by rw [hEH]; noncomm_ring
        _ = _ := by rw [hE]
    · rw [hq0 q hq]
      simp
  constructor
  · have hp : (∑ q, H q * H q) * E = E := blockDirichlet_partition hG hM hR hD
    dsimp only [C₀, R, WalkIdentities.G0]
    rw [neg_mul, sub_neg_eq_add, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun q _ => first_remainder_block_cube_E X (Y q) (Xl q)
      (chiq hM hR q) (H q) (L q) E (by rw [hlocal q]) (hinv q) (hχ q)]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, Finset.sum_mul]
  · dsimp only [C₀, WalkIdentities.G0]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let El : Op := blockSiteCorner hG T C
      have hH : E * H q = El * H q := block_corner_on_h hM hR hme heM hD hG q hq
      have hElH : El * H q = H q * El := blockSiteCorner_hmul hG T C (hWDir S hM hR hD q)
      have hL : L q = blockSiteInverse hG T C U := by
        dsimp only [L, blockDirichletLocalInv]
        exact dite_eq_left hq
      have hElL : El * L q = L q := by rw [hL]; exact blockSiteCorner_inverse hG T C U
      rw [← mul_assoc, ← mul_assoc, hH, hElH, mul_assoc (H q) El (L q), hElL]
    · simp [hq0 q hq]

end WalkLocal
end CoreLean
