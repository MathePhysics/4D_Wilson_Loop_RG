module

public import CoreLean.SBW10
public import CoreLean.SBW7
public import CoreLean.LocalUnitsCovChart2

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the covariance of the local block inverse

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): at the admissible pairs the
local operators are covariant. `localInv_gauge`: with the cone conditions near `□` at `𝐔` and at `𝐔^u` (`ConeHyp`) and
`u` with values in `G^c`, `C_□(𝐔^u)Ad_u = Ad_uC_□(𝐔)`: the charts of `Q'` of the local sequence at both configurations
(`cubeT_pts_good`, `QChart_of_QGood1`) and `blockInvD_gauge_chart`, carried to the sites by `R` and `extB`
(`uB(u)(b) = u` at the point of `b`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `uB(u)` at a point of `𝐁` of a sequence is `u` at its site. -/
lemma uB_ptOfBP (T : SeqDom) (u : Site (SequenceAverages.N0 T) → GLN) (b : SequenceIndex.BPt T) :
    SFCov.uB T u b = u (ptOfBP T b) := by
  obtain ⟨hb, hTo⟩ := ptOfBP_spec T b
  calc SFCov.uB T u b = SFCov.uB T u (toBP T (ptOfBP T b) hb) := by rw [hTo]
    _ = _ := uB_toBP u hb

/-- **The block inverse of a sequence, carried to the sites, is covariant** given the charts at both configurations. -/
theorem blockSiteInverse_gauge {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (C : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN) (huG : ∀ x, u x ∈ G.complexified) (hYc : SFCov.ChartBoth T U u)
    (f : Site (SequenceAverages.N0 T) → Mat) :
    blockSiteInverse hG T C (U.gauge u) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (blockSiteInverse hG T C U f x) := by
  classical
  have hRp : RpL T (fun x => Ad (u x) (f x)) = fun b => Ad (SFCov.uB T u b) (RpL T f b) := by
    funext b
    exact congrArg (fun w => Ad w (f (ptOfBP T b))) (uB_ptOfBP T u b).symm
  have hcov := blockInvD_gauge_chart T hG U u huG hYc 1 C (RpL T f)
  funext x
  change extB T (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 C
      (RpL T (fun x => Ad (u x) (f x)))) x =
    Ad (u x) (extB T (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C (RpL T f)) x)
  have hcov' : blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 C
      (fun b => Ad (SFCov.uB T u b) (RpL T f b)) =
      fun b => Ad (SFCov.uB T u b) (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C (RpL T f) b) :=
    hcov
  rw [hRp, hcov']
  by_cases hx : x ∈ detB T.toDomSeq
  · simp only [extB, dif_pos hx]
    rw [uB_toBP u hx]
  · simp only [extB, dif_neg hx]
    simp [Ad]

include hme heM in
/-- **`C_□` is covariant** under the gauge transformations with values in `G^c`, given the cone conditions near `□` at
both configurations. -/
theorem localInv_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (f : Site (SequenceAverages.N0 S) → Mat) :
    blockDirichletLocalInv hM hR hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (blockDirichletLocalInv hM hR hme heM hD hG U q f x) := by
  have hYc : SFCov.ChartBoth (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U u := fun y =>
    ⟨SFCov.QChart_of_QGood1 _ _ _ hn2 U _ _ _ (cubeT_pts_good hme heM hD hq he U hQU y),
      SFCov.QChart_of_QGood1 _ _ _ hn2 (U.gauge u) _ _ _ (cubeT_pts_good hme heM hD hq he (U.gauge u) hQV y)⟩
  have hL : ∀ W : Config N (SequenceAverages.N0 S), blockDirichletLocalInv hM hR hme heM hD hG W q =
      blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) W := fun W => by
    unfold blockDirichletLocalInv
    exact dite_eq_left hq
  rw [hL, hL]
  exact blockSiteInverse_gauge hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) U u huG hYc f

end WalkFamilies
end CoreLean

end
