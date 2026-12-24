module

public import CoreLean.SBW52

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the values of `ℰ_□` and `𝓘_□E` lie at the points of `𝐁`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks` (l. 9929–9947): `ℰ_□` and `𝓘_□ = h_□C_□h_□` are maps of
data, with values at the points of `𝐁`. In the formalisation the local operators `C_□`, `X_□` of the cube take values at
the points of the determining set `𝐁_□` of the local sequence (`blockOnSites`, `blockSiteCorner` of `cubeT`); they enter
multiplied by `h_□` or `χ_□`, which vanish beyond `2M_wa_j` from the centre, and there the points of `𝐁_□` and of `𝐁`
coincide (`detB_near_iff`). So `ℰ_□` and `𝓘_□E` vanish off `𝐁` (`Ecomm_offB`, `IE_offB`), and their families are
families into sources (`IsWalkFamily.src_out`).
* `localInv_vanish`, `localOp_vanish`, `IE_offB`, `Ecomm_offB`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

include hme heM in
/-- **`C_□` vanishes off `𝐁` within `3M_wa_j` of the centre.** -/
lemma localInv_vanish (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) {x : Fine}
    (hx : x ∉ detB S.toDomSeq) (hd : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    blockDirichletLocalInv hM hR hme heM hD hG U q g x = 0 := by
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · have e : blockDirichletLocalInv hM hR hme heM hD hG U q =
        blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (scalarCubeDir (S := S) hM hR hme heM hD q) U := by
      unfold blockDirichletLocalInv
      exact dite_eq_left hq
    have hxT : x ∉ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq := fun h =>
      hx ((detB_near_iff hM hR (inD_of_inDdir S hM hR hD hq) hme heM hd).1 h)
    refine (congrArg (fun T : Op => T g x) e).trans ?_
    show extB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ x = 0
    exact dif_neg hxT
  · have e : blockDirichletLocalInv hM hR hme heM hD hG U q = 0 := by
      unfold blockDirichletLocalInv
      exact dif_neg hq
    exact (congrArg (fun T : Op => T g x) e).trans rfl

include hme heM in
/-- **`X_□` vanishes off `𝐁` within `3M_wa_j` of the centre.** -/
lemma localOp_vanish (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) {x : Fine}
    (hx : x ∉ detB S.toDomSeq) (hd : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    blockDirichletLocalOp hM hR hme heM hD hG U q g x = 0 := by
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · have e : blockDirichletLocalOp hM hR hme heM hD hG U q =
        blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (scalarCubeDir (S := S) hM hR hme heM hD q) U := by
      unfold blockDirichletLocalOp
      exact dite_eq_left hq
    have hxT : x ∉ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq := fun h =>
      hx ((detB_near_iff hM hR (inD_of_inDdir S hM hR hD hq) hme heM hd).1 h)
    refine (congrArg (fun T : Op => T g x) e).trans ?_
    exact (blockSiteCorner_apply hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) _ x).trans (if_neg fun hB => hxT (BD_sub _ _ hB))
  · have e : blockDirichletLocalOp hM hR hme heM hD hG U q = 0 := by
      unfold blockDirichletLocalOp
      exact dif_neg hq
    exact (congrArg (fun T : Op => T g x) e).trans rfl

include hme heM in
/-- **`𝓘_□E = h_□C_□h_□E` vanishes off `𝐁`.** -/
lemma IE_offB (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) {x : Fine}
    (hx : x ∉ detB S.toDomSeq) :
    (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
      blockSiteCorner hG S DD : Op) f x = 0 := by
  show ((hWDir S hM hR hD q x : ℝ) : ℂ) • blockDirichletLocalInv hM hR hme heM hD hG U q _ x = 0
  by_cases hh : hWDir S hM hR hD q x = 0
  · simp [hh]
  · have hd := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hh)
    have hsM := sM_pos (S := S) q.1
    rw [localInv_vanish hG hme heM hD q U _ hx (by linarith), smul_zero]

include hme heM in
/-- **`ℰ_□` vanishes off `𝐁`.** -/
lemma Ecomm_offB (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) {x : Fine}
    (hx : x ∉ detB S.toDomSeq) :
    Ecomm hG hM hR hme heM hD q U f x = 0 := by
  set w := (blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q * blockSiteCorner hG S DD : Op) f
  have e : Ecomm hG hM hR hme heM hD q U f x =
      ((WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) •
          blockDirichletLocalOp hM hR hme heM hD hG U q (hCDir S hM hR hD q w) x -
        ((hWDir S hM hR hD q x : ℝ) : ℂ) • (((WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) •
          blockDirichletLocalOp hM hR hme heM hD hG U q w x) := rfl
  rw [e]
  rcases chiC_cases q x with ⟨h0, -⟩ | ⟨-, hd⟩
  · simp [h0]
  · have hsM := sM_pos (S := S) q.1
    rw [localOp_vanish hG hme heM hD q U _ hx (by linarith), localOp_vanish hG hme heM hD q U _ hx (by linarith)]
    simp

end WalkFamilies
end CoreLean

end
