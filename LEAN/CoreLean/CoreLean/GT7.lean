module

public import CoreLean.GT6

@[expose] public section

/-! # `lem:g-walks`: `𝒯⁵_{□,κ}` is analytic along the moves

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒯⁵_□`, (W2). Each factor of
`D_κ(πG_q)Q'^*_□((1 − χ)C_□ + χC_□(1 − χ))Q'_□(πG_q)𝒢_□` is analytic along the moves at a quadruple with the cone
conditions near `□` and the local kernels invertible: `𝒢_□` (`gwG_analyticAt`), `G'_□` (`cubeGp'_analyticAt`), `C_□`
(`localInv_analyticAt`), `Q'_□` and `Q'^*_□` of the local sequence at every point of its determining set
(`Qpseq_analyticAt_cone`, `QpseqStar_analyticAt_cone`, with the cone conditions at these points from
`cubeT_pts_good`), and `D_κ` with the links (`Dfw_analyticAt_of_links`).
* `an_piGq`, `an_QdT`, `an_QsdT`, `an_Cl`, `an_DdL`, `gwT5_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox
  WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **`πG_q` along the moves**, applied to an analytic family. -/
lemma an_piGq {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (he : 2 ≤ e) (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    (hK : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    {w : Mv → Fine → Mat} (hw : AnalyticAt ℂ w v) :
    AnalyticAt ℂ (fun v' => ((piF0 hG Set.univ : Op) *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (Quad.move U v').U) (w v')) v := by
  have hG' : AnalyticAt ℂ (fun v' => eclm (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))) v :=
    eclm_analyticAt (cubeGp'_analyticAt hme heM hD hq he hmM U v hQG hK)
  have h := linear_analyticAt (piF0 hG Set.univ : Op) ((clm_apply_analyticAt hG' hw).fun_const_smul (c := a2))
  have e : (fun v' => ((piF0 hG Set.univ : Op) *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (Quad.move U v').U) (w v')) = fun v' =>
      (piF0 hG Set.univ : Op) (a2 • eclm (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (w v')) := by
    funext v'
    simp only [Module.End.mul_apply, Gqaop, LinearMap.smul_apply] <;> rfl
  rw [e]
  exact h

/-- **`Q'_□` of the local sequence along the moves**, applied to an analytic family. -/
lemma an_QdT {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    {w : Mv → Fine → Mat} (hw : AnalyticAt ℂ w v) :
    AnalyticAt ℂ (fun v' => Qd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U (w v')) v := by
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  refine SFBounds.pi_analyticAt fun x => ?_
  by_cases hx : x ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
  · have e : ∀ v', Qd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U (w v') x =
        SequenceOperators.Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v').U (w v')
          (SFBounds.toBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) x hx) := fun v' => dif_pos hx
    have hb : SFCov.QGood1 (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k
        (Quad.move U v).U (SFBounds.toBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) x hx).1.1 0
        (crd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (SFBounds.toBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) x hx).1.1
          (SFBounds.toBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) x hx).1.2) :=
      hPts (SFBounds.toBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) x hx)
    have hA := SFCov.Qpseq_analyticAt_cone (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) (fun l _ => hn l) w
      (fun z => analyticAt_pi_iff.1 hw z) (SFBounds.toBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) x hx) 0 hb
    simp only [e]
    exact hA
  · have e : ∀ v', Qd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U (w v') x = 0 :=
      fun v' => Qd_off _ _ hx
    simp only [e]
    exact analyticAt_const

/-- **`Q'^*_□` of the local sequence along the moves**, applied to an analytic family. -/
lemma an_QsdT {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    {w : Mv → Fine → Mat} (hw : AnalyticAt ℂ w v) :
    AnalyticAt ℂ (fun v' => Qsd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U (w v')) v := by
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  refine SFBounds.pi_analyticAt fun x => ?_
  exact QpseqStar_analyticAt_cone _ hn (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hPts
    (μ := fun v' => RpL (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (w v'))
    (fun b => analyticAt_pi_iff.1 hw _) x

/-- **`C_□` along the moves**, applied to an analytic family. -/
lemma an_Cl {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (he : 2 ≤ e) (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    (hKF : IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat))
        (Quad.move U v).U 1)))
    (hKM : IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
        (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
        (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U)
        (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U))))
    {w : Mv → Fine → Mat} (hw : AnalyticAt ℂ w v) :
    AnalyticAt ℂ (fun v' => blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) (Quad.move U v').U (w v')) v := by
  have hC : AnalyticAt ℂ (fun v' => eclm (blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q)) v :=
    eclm_analyticAt (localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM)
  have hL : ∀ W : Config N (SequenceAverages.N0 S), blockDirichletLocalInv hM hR hme heM hD hG W q =
      blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) W := fun W => by
    unfold blockDirichletLocalInv; exact dite_eq_left hq
  have h := clm_apply_analyticAt hC hw
  simp only [hL] at h
  exact h

omit [NeZero N] in
/-- **`D_κ` along the moves**, applied to an analytic family. -/
lemma an_DdL (κ : Fin 4) (U : Config N (SequenceAverages.N0 S)) (v : Mv) {w : Mv → Fine → Mat}
    (hw : AnalyticAt ℂ w v) : AnalyticAt ℂ (fun v' => DdL true (Quad.move U v').U κ (w v')) v :=
  SFBounds.pi_analyticAt fun x =>
    Dfw_analyticAt_of_links 1 (move_val_analyticAt U v) (fun z => analyticAt_pi_iff.1 hw z) κ x

/-- **`𝒯⁵_{□,κ}` is analytic along the moves** at a quadruple with the cone conditions near `□` and the local kernels
invertible. -/
theorem gwT5_analyticAt {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hGw : GwIn hme heM hD hG hq (Quad.move U v).U)
    (hK : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    (J : Forms) :
    AnalyticAt ℂ (fun v' => gwT5 hme heM hD hG κ (Quad.move U v').U hq J) v := by
  obtain ⟨hQG, hKF, hKM, hKG⟩ := hGw
  have hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM := hm2
  have h0 := gwG_analyticAt hme heM hD hG hq he hm2 U v hQG hKF hKM hKG J
  have h1 := an_piGq hme heM hD hG hq he hmM U v hQG hK h0
  have h2 := an_QdT hme heM hD hq he hmM U v hQG h1
  have h3a := linear_analyticAt (1 - hmulL (inC hM hR (q := q)) : Op)
    (an_Cl hme heM hD hG hq he hmM U v hQG hKF hKM h2)
  have h3b := linear_analyticAt (hmulL (inC hM hR (q := q)) : Op)
    (an_Cl hme heM hD hG hq he hmM U v hQG hKF hKM (linear_analyticAt (1 - hmulL (inC hM hR (q := q)) : Op) h2))
  have h4 := an_QsdT hme heM hD hq he hmM U v hQG (h3a.add h3b)
  have h5 := an_piGq hme heM hD hG hq he hmM U v hQG hK h4
  exact an_DdL κ U v h5

end WalkFamilies
end CoreLean

end
