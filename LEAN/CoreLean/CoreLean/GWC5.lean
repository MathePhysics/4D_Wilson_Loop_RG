module

public import CoreLean.GWC4
public import CoreLean.LocalUnitsCubeHolo
public import CoreLean.LocalUnitsCovChart2

@[expose] public section

/-! # `lem:g-walks`: (W2) of `P_{□,1}(h_□)G_□h_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the term satisfies (W2) as in the proof of
`lem:scalar-block-inverse-walks`.
* Holomorphy: along a holomorphic family of configurations with the cone conditions at the points of `𝐁` of the local
  sequence and its two scalar kernels invertible at the base point, `P_□` is analytic (`PsD_analyticAt_cone`, the argument
  of `propagators_analyticAt_cone`), hence so is `Q = DP_□D^*` applied to an analytic form (`vectorDirichletDP_analyticAt`);
  with `G_□` analytic (`vectorCubeGreen_analyticAt_move`) the term is analytic along the moves (`gwC_analyticAt`).
* Covariance: with the cone conditions at `𝐔` and at `𝐔^u`, `P_□` is covariant (`PsD_gauge_chart` on the local sequence),
  and `D`, `D^*` are covariant (`D0_gauge`, `Ds1_gauge`), so `Q` is (`gwQ_gauge`); with `G_□` covariant
  (`cube_cov_inputs`) and `h_□` commuting with `Ad_u`, so is the term (`gwC_gauge`).
* `PsD_analyticAt_cone`, `vectorDirichletDP_analyticAt`, `gwC_analyticAt`, `AdF1_sub'`, `gwQ_gauge`, `gwC_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Holo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`P_D` along the cone conditions at the points of `𝐁`**, with the two scalar kernels invertible at the base point
(the argument of `propagators_analyticAt_cone`). -/
theorem PsD_analyticAt_cone {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T)))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    (U : E → Config N (SequenceAverages.N0 T)) {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hPts : ∀ y : SequenceIndex.BPt T, SFCov.QGood1 (hS T) T.mT T.k (U p₀) y.1.1 0 (crd T y.1.1 y.1.2))
    (hKF : IsUnit (ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1)))
    (hKM : IsUnit (ckern (piB T hG D) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1 D)
      (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀))
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀))))) (f : Form0 N (SequenceAverages.N0 T)) :
    AnalyticAt ℂ (fun p => PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D f) p₀ := by
  let F (p : E) := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D
  let Q (p : E) := Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) (U p)
  let Qs (p : E) := QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U p)
  have hQ {f : E → Form0 N (SequenceAverages.N0 T)} (hf : AnalyticAt ℂ f p₀) :
      AnalyticAt ℂ (fun p => Q p (f p)) p₀ :=
    analyticAt_pi_iff.2 fun b => SFCov.Qpseq_analyticAt_cone T U hU (fun l _ => hn l) f
      (fun z => analyticAt_pi_iff.1 hf z) b 0 (hPts b)
  have hQs {μ : E → SequenceIndex.BPt T → Mat} (hμ : AnalyticAt ℂ μ p₀) :
      AnalyticAt ℂ (fun p => Qs p (μ p)) p₀ :=
    analyticAt_pi_iff.2 fun x => QpseqStar_analyticAt_cone T hn U hU hPts (fun b => analyticAt_pi_iff.1 hμ b) x
  let a : ℂ := ((SequenceAverages.a0 T : ℝ) : ℂ)
  let w (b : SequenceIndex.BPt T) :=
    ((SequenceOperators.aseq 1 T.L b.1.1 : ℝ) : ℂ) * (((b.ay : ℝ) : ℂ) ^ 2)⁻¹
  have hGp : ∀ f : Form0 N (SequenceAverages.N0 T), AnalyticAt ℂ (fun p => F p f) p₀ := by
    refine cinv_analyticAt (piF0 hG D)
      (T := fun p : E => DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1) (p₀ := p₀) ?_ hKF
    intro f
    refine pi_analyticAt fun x => AnalyticAt.add ?_ ?_
    · change AnalyticAt ℂ (fun p => ∑ μ : Fin 4, Dbw a (U p) μ (Dfw a (U p) μ f) x) p₀
      exact Finset.analyticAt_fun_sum _ fun μ _ =>
        Dbw_analyticAt_of_links a hU
          (fun z => Dfw_analyticAt_of_links (f := fun _ => f) a hU (fun _ => analyticAt_const) μ z) μ x
    · exact QpseqStar_analyticAt_cone T hn U hU hPts (μ := fun p => ConcretePairing.mulW w (Q p f))
        (fun b => (SFCov.Qpseq_analyticAt_cone T U hU (fun l _ => hn l) (fun _ => f) (fun _ => analyticAt_const) b 0
          (hPts b)).fun_const_smul) x
  have hF {f : E → Form0 N (SequenceAverages.N0 T)} (hf : AnalyticAt ℂ f p₀) :
      AnalyticAt ℂ (fun p => F p (f p)) p₀ :=
    clm_apply_analyticAt (eclm_analyticAt hGp) hf
  have hM (μ : SequenceIndex.BPt T → Mat) : AnalyticAt ℂ (fun p => Mop (F p) (Q p) (Qs p) μ) p₀ :=
    hQ (hF (hF (hQs analyticAt_const)))
  have hB (μ : SequenceIndex.BPt T → Mat) :
      AnalyticAt ℂ (fun p => blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D μ) p₀ :=
    cinv_analyticAt (piB T hG D) hM hKM μ
  have hBapp {μ : E → SequenceIndex.BPt T → Mat} (hμ : AnalyticAt ℂ μ p₀) :
      AnalyticAt ℂ (fun p => blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D (μ p)) p₀ :=
    clm_apply_analyticAt (eclm_analyticAt hB) hμ
  exact hF (hQs (hBapp (hQ (hGp f))))

/-- **`Q = DP_DD^*` applied to an analytic form is analytic**, if `P_D` is analytic. -/
theorem vectorDirichletDP_analyticAt {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T)))
    (U : E → Config N (SequenceAverages.N0 T)) {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hP : ∀ f, AnalyticAt ℂ (fun p => PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D f) p₀)
    {w : E → Form1 N (SequenceAverages.N0 T)} (hw : AnalyticAt ℂ w p₀) :
    AnalyticAt ℂ (fun p => vectorDirichletDP hG T (U p) D (w p)) p₀ := by
  let a : ℂ := ((SequenceAverages.a0 T : ℝ) : ℂ)
  have hs : AnalyticAt ℂ (fun p => Ds1 a (U p) (w p)) p₀ := by
    refine pi_analyticAt fun x => ?_
    change AnalyticAt ℂ (fun p => ∑ μ : Fin 4, Dbw a (U p) μ (w p μ) x) p₀
    exact Finset.analyticAt_fun_sum _ fun μ _ =>
      Dbw_analyticAt_of_links (f := fun p => w p μ) a hU
        (fun z => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hw μ) z) μ x
  have hPs : AnalyticAt ℂ (fun p => PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D
      (Ds1 a (U p) (w p))) p₀ :=
    clm_apply_analyticAt (eclm_analyticAt hP) hs
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
  change AnalyticAt ℂ (fun p => Dfw a (U p) μ (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D
    (Ds1 a (U p) (w p))) x) p₀
  exact Dfw_analyticAt_of_links a hU (fun z => analyticAt_pi_iff.1 hPs z) μ x

end Holo

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **(W2), holomorphy of `P_{□,1}(h_□)G_□h_□`** along the moves, at a moved configuration with the cone conditions and
the three units of the local sequence. -/
theorem gwC_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hm' : 2 ≤ m')
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hIn : GwIn hme heM hD hG hq (Quad.move U v).U) (J : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => gwC hG hM hR hme heM hD (Quad.move U v').U q J) v := by
  have hGs := vectorCubeGreen_analyticAt_move hme heM hD hG hq he hm' U v hIn
  obtain ⟨hQG, hKF, hKM, -⟩ := hIn
  have hT2 : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM := hm'
  have hn := hn_of_mM _ hT2
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  have hU := move_val_analyticAt U v
  have hP := PsD_analyticAt_cone hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) hn (fun v' => (Quad.move U v').U) hU hPts hKF hKM
  let H := LinearMap.toContinuousLinearMap (HL (N := N) (hWDir S hM hR hD q))
  have hw : AnalyticAt ℂ (fun v' => vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q
      (HL (hWDir S hM hR hD q) J)) v := hGs _
  have hHw : AnalyticAt ℂ (fun v' => HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q
      (HL (hWDir S hM hR hD q) J))) v := H.analyticAt _ |>.comp hw
  have h1 := vectorDirichletDP_analyticAt hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) (fun v' => (Quad.move U v').U) hU hP hHw
  have h2 := vectorDirichletDP_analyticAt hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) (fun v' => (Quad.move U v').U) hU hP hw
  have h2' := (H.analyticAt _).comp h2
  refine (h1.sub h2').congr (Filter.Eventually.of_forall fun v' => ?_)
  show _ = gwC hG hM hR hme heM hD (Quad.move U v').U q J
  rw [gwC_eq hme heM hD hG _ q, gwQ_apply hme heM hD hG _ hq, gwQ_apply hme heM hD hG _ hq]
  rfl

omit [NeZero N] in
lemma AdF1_sub' {n : ℕ} (u : Site n → GLN) (A B : Form1 N n) : AdF1 u (A - B) = AdF1 u A - AdF1 u B := by
  funext μ x
  show Ad (u x) (A μ x - B μ x) = Ad (u x) (A μ x) - Ad (u x) (B μ x)
  rw [Ad_sub]

/-- **`Q = DP_DD^*` is covariant** if `P_D` is. -/
theorem vectorDirichletDP_gauge {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN)
    (hP : ∀ f, PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 D (fun z => Ad (u z) (f z)) =
      fun x => Ad (u x) (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f x))
    (w : Form1 N (SequenceAverages.N0 T)) :
    vectorDirichletDP hG T (U.gauge u) D (AdF1 u w) = AdF1 u (vectorDirichletDP hG T U D w) := by
  let a : ℂ := ((SequenceAverages.a0 T : ℝ) : ℂ)
  change D0 a (U.gauge u) (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 D
      (Ds1 a (U.gauge u) (AdF1 u w))) =
    AdF1 u (D0 a U (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Ds1 a U w)))
  rw [Ds1_gauge]
  have h := hP (Ds1 a U w)
  change PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 D (AdF0 u (Ds1 a U w)) =
    AdF0 u (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Ds1 a U w)) at h
  rw [h, D0_gauge]

/-- **(W2), covariance of `Q = DP_□D^*`**, with the cone conditions at `𝐔` and at `𝐔^u`. -/
theorem gwQ_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hmM : 2 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (w : Form1 N (SequenceAverages.N0 S)) :
    gwQ hG hM hR hme heM hD (U.gauge u) q (AdF1 u w) = AdF1 u (gwQ hG hM hR hme heM hD U q w) := by
  have hn := hn_of_mM S hmM
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => (by omega : 4 * hS S + 2 ≤
    4 * hS S + 4).trans (hn l)
  obtain ⟨hcU, -⟩ := cubeTR_cone hme heM hD hq (le_refl m') he hn2 U hQU
  obtain ⟨hcV, -⟩ := cubeTR_cone hme heM hD hq (le_refl m') he hn2 (U.gauge u) hQV
  have hYc : SFCov.ChartBoth (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) (le_refl m')) U u :=
    fun y => ⟨hcU y, hcV y⟩
  rw [gwQ_apply hme heM hD hG _ hq, gwQ_apply hme heM hD hG _ hq]
  exact vectorDirichletDP_gauge hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) (le_refl m'))
    (scalarCubeDir (S := S) hM hR hme heM hD q) U u
    (fun f => PsD_gauge_chart (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) (le_refl m')) hG U u huG
      hYc 1 (scalarCubeDir (S := S) hM hR hme heM hD q) f) w

/-- **(W2), covariance of `P_{□,1}(h_□)G_□h_□`**, with the cone conditions at `𝐔` and at `𝐔^u`. -/
theorem gwC_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwC hG hM hR hme heM hD (U.gauge u) q (AdF1 u J) = AdF1 u (gwC hG hM hR hme heM hD U q J) := by
  have hGcov := (cube_cov_inputs hme heM hD hG hq (le_refl m') he hML hRM hmM U u huG hQU hQV).1
  rw [gwC_eq, gwC_eq, HL_AdF1, hGcov, HL_AdF1, gwQ_gauge hme heM hD hG hq he hmM U u huG hQU hQV,
    gwQ_gauge hme heM hD hG hq he hmM U u huG hQU hQV, HL_AdF1, AdF1_sub']

end WalkFamilies
end CoreLean

end
