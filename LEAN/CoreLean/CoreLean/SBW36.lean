module

public import CoreLean.SBW35

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the five terms of one cube along the moves

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "at the admissible pairs they
are defined, holomorphic, and covariant". At a quadruple with the cone conditions near `□` (`ConeHyp`) and the three
compressed kernels of the local sequence invertible, the terms `𝓘_□E = h_□C_□h_□E`, `𝒬_□`, `ℰ_□ = [χ_□X_□, h_□]C_□h_□E`,
`𝒵_□ = Z_□G'_□𝒬_□` and `𝒵'_□ = a₀²Z_□G'^2_□𝒬_□` are analytic along the moves: `C_□` by `localInv_analyticAt`, `G'_□` by
`cubeGp'_analyticAt`, `𝒬_□` by `Q1op_analyticAt`, `Z_□` on functions vanishing outside `Ω_D^□` by `Zq_analyticAt`, and
`X_□ = E Q'_□G_{π,□}G_{π,□}Q'^*_□E` of the local sequence by the cone conditions at all the points of its `𝐁`
(`cubeT_pts_good`) and the analyticity of `G_{π,□}` (`blockInvD_analyticAt_cone`).
* `blockSiteOp_analyticAt`, `X_analyticAt`;
* `IE_analyticAt`, `Ecomm_analyticAt`, `Z1_analyticAt`, `Z2_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block kernel `X = EQ'G_πG_πQ'^*E` of a sequence is analytic** along the cone conditions with the two compressed
kernels invertible. -/
theorem blockSiteOp_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : GaugeGroup N}
    (hG : G.LieInput) (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    (U : E → Config N (SequenceAverages.N0 T)) {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hPts : ∀ y : SequenceIndex.BPt T, SFCov.QGood1 (hS T) T.mT T.k (U p₀) y.1.1 0 (crd T y.1.1 y.1.2))
    (hKF : IsUnit (ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1)))
    (hKM : IsUnit (ckern (piB T hG D) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1 D)
      (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀))
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀)))))
    (f : Site (SequenceAverages.N0 T) → Mat) :
    AnalyticAt ℂ (fun p => blockSiteOp hG T D (U p) f) p₀ := by
  obtain ⟨hGp, -⟩ := blockInvD_analyticAt_cone hG T D hn U hU hPts hKF hKM
  have hF : AnalyticAt ℂ (fun p => eclm (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D)) p₀ :=
    eclm_analyticAt hGp
  have hQs : ∀ {g : E → Site (SequenceAverages.N0 T) → Mat}, AnalyticAt ℂ g p₀ →
      AnalyticAt ℂ (fun p => Qsd T (U p) (g p)) p₀ := fun {g} hg =>
    analyticAt_pi_iff.2 fun x => QpseqStar_analyticAt_cone T hn U hU hPts (μ := fun p => RpL T (g p))
      (fun b => analyticAt_pi_iff.1 hg _) x
  have hQ : ∀ {g : E → Site (SequenceAverages.N0 T) → Mat}, AnalyticAt ℂ g p₀ →
      AnalyticAt ℂ (fun p => Qd T (U p) (g p)) p₀ := fun {g} hg => by
    refine analyticAt_pi_iff.2 fun y => ?_
    change AnalyticAt ℂ (fun p => extB T (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) (U p) (g p)) y) p₀
    by_cases hy : y ∈ detB T.toDomSeq
    · simp only [extB, dif_pos hy]
      exact SFCov.Qpseq_analyticAt_cone T U hU (fun l _ => hn l) g (fun z => analyticAt_pi_iff.1 hg z) _ 0
        (hPts _)
    · simp only [extB, dif_neg hy]
      exact analyticAt_const
  have e : ∀ p, blockSiteOp hG T D (U p) f = blockSiteCorner hG T D (Qd T (U p)
      (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D
        (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D
          (Qsd T (U p) (blockSiteCorner hG T D f))))) := fun p => rfl
  simp only [e]
  exact linear_analyticAt _ (hQ (clm_apply_analyticAt hF (clm_apply_analyticAt hF (hQs analyticAt_const))))

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

include hme heM in
/-- **`X_□` is analytic along the moves.** -/
theorem X_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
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
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => blockDirichletLocalOp hM hR hme heM hD hG (Quad.move U v').U q f) v := by
  have e : ∀ v', blockDirichletLocalOp hM hR hme heM hD hG (Quad.move U v').U q =
      blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) (Quad.move U v').U := fun v' => by
    unfold blockDirichletLocalOp
    exact dite_eq_left hq
  simp only [e]
  exact blockSiteOp_analyticAt hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) (hn_of_mM _ hmM) (fun v' => (Quad.move U v').U)
    (move_val_analyticAt U v) (cubeT_pts_good hme heM hD hq he _ hQG) hKF hKM f

include hme heM in
/-- **`𝓘_□E` is analytic along the moves.** -/
theorem IE_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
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
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q *
      hCDir S hM hR hD q * blockSiteCorner hG S DD : Op) f) v := by
  simp only [Module.End.mul_apply]
  exact linear_analyticAt _ (localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM _)

include hme heM in
/-- **`ℰ_□` is analytic along the moves.** -/
theorem Ecomm_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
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
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => Ecomm hG hM hR hme heM hD q (Quad.move U v').U f) v := by
  have hC := localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM
    (hCDir S hM hR hD q (blockSiteCorner hG S DD f))
  have hX : AnalyticAt ℂ (fun v' => eclm (blockDirichletLocalOp hM hR hme heM hD hG (Quad.move U v').U q)) v :=
    eclm_analyticAt (X_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM)
  have e : ∀ v', Ecomm hG hM hR hme heM hD q (Quad.move U v').U f =
      chiq hM hR q (blockDirichletLocalOp hM hR hme heM hD hG (Quad.move U v').U q (hCDir S hM hR hD q
        (blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q (hCDir S hM hR hD q
          (blockSiteCorner hG S DD f))))) -
      hCDir S hM hR hD q (chiq hM hR q (blockDirichletLocalOp hM hR hme heM hD hG (Quad.move U v').U q
        (blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q (hCDir S hM hR hD q
          (blockSiteCorner hG S DD f))))) := fun v' => rfl
  simp only [e]
  exact (linear_analyticAt _ (clm_apply_analyticAt hX (linear_analyticAt _ hC))).sub
    (linear_analyticAt _ (linear_analyticAt _ (clm_apply_analyticAt hX hC)))

include hme heM in
/-- **`𝒵_□` and `𝒵'_□` are analytic along the moves.** -/
theorem Z12_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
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
    (hK : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (Quad.move U v').U *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (Quad.move U v').U *
        Q1op hG hM hR hme heM hD q (Quad.move U v').U : Op) f) v ∧
    AnalyticAt ℂ (fun v' => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (Quad.move U v').U *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (Quad.move U v').U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) (Quad.move U v').U *
          Q1op hG hM hR hme heM hD q (Quad.move U v').U : Op) f) v := by
  have hG' : AnalyticAt ℂ (fun v' => eclm (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))) v :=
    eclm_analyticAt (cubeGp'_analyticAt hme heM hD hq he hmM U v hQG hK)
  have hQ := Q1op_analyticAt hme heM hD hG hq he hmM hnn U v hQG hKF hKM f
  have hw1 : AnalyticAt ℂ (fun v' => Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (Q1op hG hM hR hme heM hD q (Quad.move U v').U f)) v := clm_apply_analyticAt hG' hQ
  have hw2 : AnalyticAt ℂ (fun v' => Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Q1op hG hM hR hme heM hD q (Quad.move U v').U f))) v := clm_apply_analyticAt hG' hw1
  have hsupp : ∀ (g : Fine → Mat) (U' : Config N (SequenceAverages.N0 S)) x,
      x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM →
      Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U'
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U')
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g x = 0 :=
    fun g U' x hx => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U'
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g hx
  refine ⟨?_, ?_⟩
  · simp only [Z1_apply hG hM hR hme heM hD hq]
    exact Zq_analyticAt hme heM hD hq he hmM hnn U v hQG _ hw1 (fun v' x hx => hsupp _ _ x hx)
  · simp only [Z2_apply hG hM hR hme heM hD hq]
    exact (Zq_analyticAt hme heM hD hq he hmM hnn U v hQG _ hw2 (fun v' x hx => hsupp _ _ x hx)).fun_const_smul

end WalkFamilies
end CoreLean

end
