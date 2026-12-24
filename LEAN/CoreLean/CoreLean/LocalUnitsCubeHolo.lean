module

public import CoreLean.LocalUnitsCubeCov
public import CoreLean.SFDirichletAnalytic
public import CoreLean.SFLocalityOps
public import CoreLean.RetainedCubeSmallField

@[expose] public section

/-! # `lem:local-units`(iii): the holomorphy of `G_□` and `(DPD^*)_□` at the pairs of `𝔔_u`

BALABAN_CORE.tex, proof of `lem:local-units`: the terms "are holomorphic in `A''` for a fixed gauge field, by the part
(ii) of Theorem `propagators` for the local sequence". The operators of the local sequence are built from the links, the
averages `Q'`, `Q`, their transposes, and three compressed inverses (`cinv`); they are holomorphic along a holomorphic
family of configurations where the averages are (the cone conditions at the base point, `Qpseq_analyticAt_cone`,
`Qcomp_analyticAt_active`) and the three compressed kernels are invertible at the base point (`cinv_analyticAt`).

* `QpseqStar_analyticAt_cone`: `Q'^*` along the cone conditions (`Q'^*μ(x) = Ad_{W(y,x)}^{-1}μ(y)`, the transport read
  through `Q'`, `Ad_Wf_analyticAt`);
* `propagators_analyticAt_cone`: `G_D` and `Asop − Δ_D` of a sequence along the cone conditions and the three inverses;
* `cube_inverses_of_frame`: the three compressed kernels at `𝐔` are those at the frame `V` of `lem:cube-setting`, where
  `𝐔 = V` on the bonds of `nearD D` (`cube_small_field_operators_agree`, `Mop_local`);
* `cubeTR_pts_good`: the cone conditions at the points of `𝐁` of the local sequence (the first part of `cubeTR_cone`
  before `QChart_of_QGood1`);
* `cube_holo_inputs`: the inputs `hGs` and `hPP` of `unitU_holo` and `unitV_holo`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- If `p ↦ Ad_{W(p)}Z` is analytic for every `Z`, so is `p ↦ Ad_{W(p)⁻¹}f(p)` for an analytic `f`. -/
lemma Ad_inv_apply_analyticAt {W : E → GLN} {p₀ : E} (hW : ∀ Z : Mat, AnalyticAt ℂ (fun p => Ad (W p) Z) p₀)
    {f : E → Mat} (hf : AnalyticAt ℂ f p₀) : AnalyticAt ℂ (fun p => Ad (W p)⁻¹ (f p)) p₀ := by
  have hA : AnalyticAt ℂ (fun p => RelativeAverage.AdL (W p)⁻¹) p₀ :=
    WalkLocal.triple_linear_family_analyticAt (F := fun p => (RelativeAverage.AdL (W p)⁻¹).toLinearMap)
      (Ad_inv_analyticAt hW)
  exact clm_apply_analyticAt hA hf

/-- **`Q'^*` is analytic along the cone conditions at the points of `𝐁`**: `Q'^*μ(x) = Ad_{W(y,x)}^{-1}μ(y)` for the
block centre `y` of `x` (`QpseqStar_eq`), and `p ↦ Ad_{W(p)(y,x)}` is analytic (`Ad_Wf_analyticAt`). -/
lemma QpseqStar_analyticAt_cone (T : SeqDom)
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    (U : E → Config N (SequenceAverages.N0 T)) {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hPts : ∀ y : SequenceIndex.BPt T, SFCov.QGood1 (hS T) T.mT T.k (U p₀) y.1.1 0 (crd T y.1.1 y.1.2))
    {μ : E → SequenceIndex.BPt T → Mat} (hμ : ∀ b, AnalyticAt ℂ (fun p => μ p b) p₀)
    (x : Site (SequenceAverages.N0 T)) :
    AnalyticAt ℂ (fun p => QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U p) (μ p) x) p₀ := by
  have e (p : E) : QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U p) (μ p) x =
      Ad (Wf T (U p) (bc T.toDomSeq x) x)⁻¹ (extB T (μ p) (bc T.toDomSeq x)) := by
    rw [QpseqStar_eq T (U p) (μ p)]; rfl
  simp only [e]
  have hy := bc_mem_detB T x
  refine Ad_inv_apply_analyticAt (W := fun p => Wf T (U p) (bc T.toDomSeq x) x)
    (fun Z => Ad_Wf_analyticAt U hU hn hy (mem_blk_bc T x) (hPts (toBP T _ hy)) Z) ?_
  simp only [extB, dite_eq_left hy]
  exact hμ _

/-- **The propagators along the cone conditions**: for a holomorphic family of configurations `U(p)` with the cone
conditions at `U(p₀)` at every point of `𝐁` and every bond of a layer, and the three compressed kernels invertible at
`U(p₀)`, the operators `G_D` and `Asop − Δ_D` are analytic at `p₀` (the argument of
`retained_propagators_analyticAt_of_averages`, with `Q'` and `Q'^*` analytic by the cone conditions). -/
theorem propagators_analyticAt_cone {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T)))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    (U : E → Config N (SequenceAverages.N0 T)) {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hPts : ∀ y : SequenceIndex.BPt T, SFCov.QGood1 (hS T) T.mT T.k (U p₀) y.1.1 0 (crd T y.1.1 y.1.2))
    (hLB : ∀ c : SequenceIndex.LBond T, SFCov.QGood1 (hS T) T.mT T.k (U p₀) c.1.1 c.1.2.2 (crd T c.1.1 c.1.2.1))
    (hKF : IsUnit (ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1)))
    (hKM : IsUnit (ckern (piB T hG D) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1 D)
      (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀))
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀)))))
    (hKG : IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1 D
      (PairConcrete.aC_ne T)))) :
    (∀ A : Form1 N (SequenceAverages.N0 T),
      AnalyticAt ℂ (fun p => GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D (PairConcrete.aC_ne T) A)
        p₀) ∧
    ∀ A : Form1 N (SequenceAverages.N0 T),
      AnalyticAt ℂ (fun p => (WalkLocal.Asop T hG (U p) - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p)
        1 D (PairConcrete.aC_ne T)) A) p₀ := by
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
  -- `G'`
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
  -- `P_D`, `R_D`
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
  have hP (f : Form0 N (SequenceAverages.N0 T)) :
      AnalyticAt ℂ (fun p => PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D f) p₀ :=
    hF (hQs (hBapp (hQ (hGp f))))
  have hR (f : Form0 N (SequenceAverages.N0 T)) :
      AnalyticAt ℂ (fun p => RsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D f) p₀ :=
    analyticAt_const.sub (hP f)
  -- `Q`, `Q^*𝖺Q`, `Δ_D`, `G_D`
  have hQQ (A : Form1 N (SequenceAverages.N0 T)) :
      AnalyticAt ℂ (fun p => SequenceAverages.Qseq T (fun _ => True) (fun W => LogM (W : Mat)) (U p) A) p₀ := by
    refine AnalyticAt.pi fun c => ?_
    simp only [SequenceAverages.Qseq_apply]
    exact SFAnalytic.Qcomp_analyticAt_active U hU (fun l _ => hn l) _ c.1.1 c.property.1 c.1.2.2 _ (hLB c)
  have hΔ := DeltaAD_analyticAt_of_constituents T hG D hU hR (constraintOp_analyticAt_of_average T hQQ 1)
  refine ⟨cinv_analyticAt (piF1 hG D) hΔ hKG, fun A => ?_⟩
  have hA : AnalyticAt ℂ (fun p => WalkLocal.Asop T hG (U p) A) p₀ :=
    analyticAt_pi_iff.2 fun μ => SFBounds.pi_analyticAt fun x =>
      Asop_coord_analyticAt hG hn U hU A μ x fun c _ B => (analyticAt_pi_iff.1 (hQQ B)) c
  exact hA.sub (hΔ A)

/-- **The three compressed kernels at `𝐔` are those at a configuration `V` which agrees with `𝐔` on the bonds of
`nearD D`** (`cube_small_field_operators_agree`: the precisions agree; `Mop_local`: so does `Q'G'²Q'^*`). -/
theorem inverses_of_agree {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) (hWide : WideDom T D)
    (U V : Config N (SequenceAverages.N0 T)) (hNear : ∀ i x, x ∈ nearD T D → U i x = V i x)
    (hKF : IsUnit (ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) V 1)))
    (hKM : IsUnit (ckern (piB T hG D) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D)
      (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) V)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) V))))
    (hKG : IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
      (PairConcrete.aC_ne T)))) :
    IsUnit (ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1)) ∧
    IsUnit (ckern (piB T hG D) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
      (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
    IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (PairConcrete.aC_ne T))) := by
  have hag := cube_small_field_operators_agree hG D U V hRM hn hWide hNear
  have hQp : Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) V :=
    Qpseq_local' hRM hn (fun x hx => (hWide.hwide x hx).1) hWide
      (fun μ x hx _ => hNear μ x (mem_nearD_of_mem hx))
  refine ⟨?_, ?_, ?_⟩
  · have e : ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1) =
        ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) V 1) := by
      unfold ckern
      rw [hag.scalarPrecision]
    rw [e]; exact hKF
  · rw [Mop_local hG hNear hQp 1]; exact hKM
  · have e : ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne T)) =
        ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D (PairConcrete.aC_ne T)) := by
      unfold ckern
      rw [hag.vectorPrecision]
    rw [e]; exact hKG

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

omit [NeZero N] in
include hme heM in
/-- **The cone conditions at the points of `𝐁` of the local sequence** from `ConeHyp` (`cubeTR_block_near`, with the
direction `0`). -/
theorem cubeTR_pts_good {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (he : 2 ≤ e) (U : Config N (SequenceAverages.N0 S)) (hQG : ConeHyp q U) :
    ∀ y : SequenceIndex.BPt (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm),
      SFCov.QGood1 (hS S) S.mT S.k U y.1.1 0 (crd S y.1.1 y.1.2) := by
  intro y
  obtain ⟨⟨n, z⟩, hnk, hzΓ⟩ := y
  rcases Nat.eq_zero_or_pos n with h0 | hn1
  · subst h0
    trivial
  · have hzΩ : z ∈ (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).Ωl n := hzΓ.1.1
    have hzT : z ∈ S.TL n := hzΓ.1.2
    have hzz : dist z z ≤ sp S.L S.k n := by
      rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le
    obtain ⟨hnj, hb0, hb1⟩ := cubeTR_block_near hme heM hD hq he hn1 hnk hzT hzΩ hzz 0
    exact hQG n hn1 hnk hnj 0 (crd S n z) hb0 hb1

include hme heM in
/-- **`hGs` and `hPP`**: at a quadruple `Φ = Quad.move U v` with `ConeHyp` at its configuration, and a configuration `V`
which agrees with it on the bonds of `nearD D` of the local sequence (`D` its Dirichlet domain) and at which the three
compressed kernels of the local sequence are invertible (the frame of `lem:cube-setting`, where
`thm:propagators`(i) gives them), `v' ↦ G_□(Quad.move U v')` and `v' ↦ (DPD^*)_□(Quad.move U v')` are analytic at `v`
(`inverses_of_agree`, `propagators_analyticAt_cone`). -/
theorem cube_holo_inputs {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') (he : 2 ≤ e) (hmM : 2 ≤ S.mM)
    (hRMT : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hQG : ConeHyp q (Quad.move U v).U) (V : Config N (SequenceAverages.N0 S))
    (hNear : ∀ i x, x ∈ nearD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q) → (Quad.move U v).U i x = V i x)
    (hKF : IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaP (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) (fun _ => True)
        (fun W => LogM (W : Mat)) V 1)))
    (hKM : IsUnit (ckern (piB (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG
        (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
          (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
        (Qpseq (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) (fun _ => True)
          (fun W => LogM (W : Mat)) V)
        (QpseqStar (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) (fun _ => True)
          (fun W => LogM (W : Mat)) V))))
    (hKG : IsUnit (ckern (piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaAD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
        (PairConcrete.aC_ne (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))))) :
    (∀ A : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun v' => vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q A) v) ∧
    ∀ A : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun v' => vectorCubeProjectionPart hM hR hme heM hD hG (Quad.move U v').U q A) v := by
  have hn := hn_of_mM S hmM
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => (by omega : 4 * hS S + 2 ≤
    4 * hS S + 4).trans (hn l)
  have hPts := cubeTR_pts_good hme heM hD hq hm he _ hQG
  have hLB := (cubeTR_cone hme heM hD hq hm he hn2 _ hQG).2
  obtain ⟨hKF', hKM', hKG'⟩ := inverses_of_agree hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
    (scalarCubeDir (S := S) hM hR hme heM hD q) hRMT hn hWideD (Quad.move U v).U V hNear hKF hKM hKG
  obtain ⟨hGs, hPP⟩ := propagators_analyticAt_cone hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
    (scalarCubeDir (S := S) hM hR hme heM hD q) hn (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hPts hLB
    hKF' hKM' hKG'
  have eG : ∀ W : Config N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG W q =
      GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) W 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
        (Complex.ofReal_ne_zero.2
          (SequenceAverages.a0_pos (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)).ne') :=
    fun W => vectorCubeGreen_eq_GsD hM hR hme heM hD hG W hq hm
  have eP : ∀ W : Config N (SequenceAverages.N0 S), vectorCubeProjectionPart hM hR hme heM hD hG W q =
      WalkLocal.Asop (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG W -
        DeltaAD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) W 1
          (scalarCubeDir (S := S) hM hR hme heM hD q)
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne') :=
    fun W => vectorCubeProjectionPart_active (hG := hG) (hM := hM) (hR := hR) (hme := hme) (heM := heM) (hD := hD) W q hq
  refine ⟨fun A => ?_, fun A => ?_⟩
  · simp only [eG]
    exact hGs A
  · simp only [eP]
    exact hPP A

end WalkFamilies
end CoreLean

end
