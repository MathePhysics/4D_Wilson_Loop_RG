module

public import CoreLean.SBW37

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: covariance of `X_□` and `ℰ_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933). Under a gauge transformation
`u` with values in `G^c` and the cone conditions near `□` at `𝐔` and at `𝐔^u`:
* `blockSiteOp_gauge`: the block kernel `X = EQ'G_πG_πQ'^*E` of a sequence under the chart conditions at all its points
  of `𝐁` (`Qpseq_gauge_chart`, `QpseqStar_gauge_chart`, `Gp_gauge_chart`);
* `chartBoth_cubeT`: the chart conditions of the local sequence from `ConeHyp` at both configurations;
* `X_gauge`, `Ecomm_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block kernel `X` of a sequence is covariant** under the chart conditions at all its points of `𝐁`. -/
theorem blockSiteOp_gauge {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hYc : SFCov.ChartBoth T U u) (f : Site (SequenceAverages.N0 T) → Mat) :
    blockSiteOp hG T D (U.gauge u) (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (blockSiteOp hG T D U f x) := by
  classical
  have hQs : ∀ g : Site (SequenceAverages.N0 T) → Mat,
      Qsd T (U.gauge u) (fun x => Ad (u x) (g x)) = fun x => Ad (u x) (Qsd T U g x) := fun g => by
    have hRp : RpL T (fun x => Ad (u x) (g x)) = fun b => Ad (SFCov.uB T u b) (RpL T g b) := by
      funext b
      exact congrArg (fun w => Ad w (g (ptOfBP T b))) (uB_ptOfBP T u b).symm
    change QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (RpL T (fun x => Ad (u x) (g x))) = _
    rw [hRp, SFCov.QpseqStar_gauge_chart T U u hYc]
    rfl
  have hQ : ∀ g : Site (SequenceAverages.N0 T) → Mat,
      Qd T (U.gauge u) (fun x => Ad (u x) (g x)) = fun x => Ad (u x) (Qd T U g x) := fun g => by
    funext x
    change extB T (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (fun x => Ad (u x) (g x))) x =
      Ad (u x) (extB T (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U g) x)
    by_cases hx : x ∈ detB T.toDomSeq
    · simp only [extB, dif_pos hx]
      rw [SFCov.Qpseq_gauge_chart T U u g _ (hYc _).1 (hYc _).2, uB_toBP (S := T) u hx]
    · simp only [extB, dif_neg hx]
      simp [Ad]
  have hGp : ∀ g : Site (SequenceAverages.N0 T) → Mat,
      Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 D (fun x => Ad (u x) (g x)) =
        fun x => Ad (u x) (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D g x) := fun g =>
    SFCov.Gp_gauge_chart (S := T) hG U u huG hYc 1 D g
  change blockSiteCorner hG T D (Qd T (U.gauge u) (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 D
      (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 D
        (Qsd T (U.gauge u) (blockSiteCorner hG T D (fun x => Ad (u x) (f x))))))) = _
  rw [corner_gauge hG T D u huG, hQs, hGp, hGp, hQ, corner_gauge hG T D u huG]
  rfl

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD

include hme heM in
/-- The chart conditions at the points of `𝐁` of the local sequence at `𝐔` and `𝐔^u`, from `ConeHyp`. -/
lemma chartBoth_cubeT {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) :
    SFCov.ChartBoth (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U u := by
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  have hn2 : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 2 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l := fun l => le_trans (by omega) (hn l)
  exact fun y => ⟨SFCov.QChart_of_QGood1 _ _ _ hn2 U _ _ _ (cubeT_pts_good hme heM hD hq he U hQU y),
    SFCov.QChart_of_QGood1 _ _ _ hn2 (U.gauge u) _ _ _ (cubeT_pts_good hme heM hD hq he (U.gauge u) hQV y)⟩

include hme heM in
/-- **`X_□` is covariant.** -/
theorem X_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    blockDirichletLocalOp hM hR hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (blockDirichletLocalOp hM hR hme heM hD hG U q f x) := by
  have e : ∀ V, blockDirichletLocalOp hM hR hme heM hD hG V q =
      blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) V := fun V => by
    unfold blockDirichletLocalOp
    exact dite_eq_left hq
  rw [e, e]
  exact blockSiteOp_gauge hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) U u huG (chartBoth_cubeT hme heM hD hq he hmM U u hQU hQV) f

include hme heM in
/-- **`ℰ_□` is covariant.** -/
theorem Ecomm_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    Ecomm hG hM hR hme heM hD q (U.gauge u) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (Ecomm hG hM hR hme heM hD q U f x) := by
  have hX := X_gauge hme heM hD hG hq he hmM U u huG hQU hQV
  have hC := localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV
  have e : ∀ V g, Ecomm hG hM hR hme heM hD q V g =
      chiq hM hR q (blockDirichletLocalOp hM hR hme heM hD hG V q (hCDir S hM hR hD q
        (blockDirichletLocalInv hM hR hme heM hD hG V q (hCDir S hM hR hD q (blockSiteCorner hG S DD g))))) -
      hCDir S hM hR hD q (chiq hM hR q (blockDirichletLocalOp hM hR hme heM hD hG V q
        (blockDirichletLocalInv hM hR hme heM hD hG V q (hCDir S hM hR hD q (blockSiteCorner hG S DD g))))) :=
    fun V g => rfl
  rw [e, e, corner_gauge hG S DD u huG, hC_gauge hD q u, hC, hC_gauge hD q u, hX, chi_gauge, hX, chi_gauge,
    hC_gauge hD q u]
  funext x
  simp only [Pi.sub_apply]
  rw [Ad_sub]

end WalkFamilies
end CoreLean

end
