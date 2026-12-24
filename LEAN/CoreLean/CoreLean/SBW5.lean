module

public import CoreLean.LocalUnitsCubeHolo
public import CoreLean.SBW4

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: holomorphy of the local block inverse

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the terms are formed from
the local operators of `□` and "at the admissible pairs they are defined, holomorphic, and covariant, the local operators
by Lemma `cube-small-field`(iii)". The local block inverse `C_□ = (Q'_□G'^2_□Q'^*_□)^{-1}` of the local sequence is a
compressed inverse (`blockInvD`) of an operator built from the links, the averages `Q'`, `Q'^*` of the local sequence and
the compressed inverse `G'_□`; it is holomorphic along a holomorphic family of configurations where the averages are
(the cone conditions at the base point) and the two compressed kernels are invertible at the base point
(`cinv_analyticAt`), as in `propagators_analyticAt_cone`.
* `blockInvD_analyticAt_cone`: `G'` and the block inverse of a sequence along the cone conditions;
* `cubeT_pts_good`: the cone conditions at the points of `𝐁` of the local sequence `cubeT` from `ConeHyp`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`G'` and the block inverse along the cone conditions**: for a holomorphic family of configurations `U(p)` with
the cone conditions at `U(p₀)` at every point of `𝐁`, and the two compressed kernels invertible at `U(p₀)`, the
operators `G'_D` and `(Q'G'_D^2Q'^*)^{-1}_D` are analytic at `p₀`. -/
theorem blockInvD_analyticAt_cone {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T)))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    (U : E → Config N (SequenceAverages.N0 T)) {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hPts : ∀ y : SequenceIndex.BPt T, SFCov.QGood1 (hS T) T.mT T.k (U p₀) y.1.1 0 (crd T y.1.1 y.1.2))
    (hKF : IsUnit (ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1)))
    (hKM : IsUnit (ckern (piB T hG D) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1 D)
      (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀))
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) (U p₀))))) :
    (∀ f : Form0 N (SequenceAverages.N0 T),
      AnalyticAt ℂ (fun p => Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D f) p₀) ∧
    ∀ μ : SequenceIndex.BPt T → Mat,
      AnalyticAt ℂ (fun p => blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D μ) p₀ := by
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
  exact ⟨hGp, fun μ => cinv_analyticAt (piB T hG D) hM hKM μ⟩

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

omit [NeZero N] in
include hme heM in
/-- **The cone conditions at the points of `𝐁` of the local sequence `cubeT`** from `ConeHyp` (`cubeTR_block_near`,
with the direction `0`; at the level `0` they are empty). -/
theorem cubeT_pts_good {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (he : 2 ≤ e) (U : Config N (SequenceAverages.N0 S)) (hQG : ConeHyp q U) :
    ∀ y : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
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

end WalkFamilies
end CoreLean

end
