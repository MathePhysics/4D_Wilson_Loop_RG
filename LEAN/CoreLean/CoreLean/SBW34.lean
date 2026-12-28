module

public import CoreLean.SBW33
public import CoreLean.LocalUnitsII
public import CoreLean.SupW11

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `𝒬_□` along the moves

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the terms are "formed from
the local operators of `□` … and from the averages … of the given sequence at the sites of `□̃⁶` and their blocks …; at
the admissible pairs they are defined, holomorphic". `𝒬_□ = Q'^*Eh_□C_□h_□E`: the local block inverse `C_□` is analytic
along the moves (`localInv_analyticAt`), `E` and `h_□` do not depend on the configuration, and the value of `Q'^*μ` at a
site `x` is the inverse transport of `μ(y(x))` (`Qsd_val`). Where `h_□(y(x)) = 0` this value vanishes for every
configuration; otherwise `y(x) ∈ □̃⁴`, where the cone condition holds (`qgood_pts_of_cone`), and the transport acts
analytically (`Ad_Wf_analyticAt`).
* `linear_analyticAt`: a fixed linear map of an analytic family;
* `Q1op_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A fixed linear map of an analytic family is analytic. -/
lemma linear_analyticAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (A : Module.End ℂ V) {g : E → V} {p₀ : E} (hg : AnalyticAt ℂ g p₀) :
    AnalyticAt ℂ (fun p => A (g p)) p₀ :=
  clm_apply_analyticAt (analyticAt_const (v := eclm A)) hg

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD

/-- **`𝒬_□` is analytic along the moves** at a quadruple with the cone conditions near `□` and the two compressed
kernels of the local sequence invertible. -/
theorem Q1op_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hQG : ConeHyp q (Quad.move U v).U)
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
    AnalyticAt ℂ (fun v' => Q1op hG hM hR hme heM hD q (Quad.move U v').U f) v := by
  classical
  -- the argument of `Q'^*`
  set g : (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) → Fine → Mat := fun v' =>
    blockSiteCorner hG S DD (hCDir S hM hR hD q (blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q
      (hCDir S hM hR hD q (blockSiteCorner hG S DD f)))) with hgd
  have hC := localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM
    (hCDir S hM hR hD q (blockSiteCorner hG S DD f))
  have hg : AnalyticAt ℂ g v :=
    linear_analyticAt (blockSiteCorner hG S DD) (linear_analyticAt (hCDir S hM hR hD q) hC)
  have e : ∀ v', Q1op hG hM hR hme heM hD q (Quad.move U v').U f = Qsd S (Quad.move U v').U (g v') :=
    fun v' => Q1op_apply hG hM hR hme heM hD q _ f
  simp only [e]
  refine SFBounds.pi_analyticAt fun x => ?_
  simp only [Qsd_val]
  by_cases h0 : hWDir S hM hR hD q (bc S.toDomSeq x) = 0
  · -- `h_□` vanishes at the block centre: the value vanishes for every configuration
    have hz : ∀ v', g v' (bc S.toDomSeq x) = 0 := fun v' => by
      simp only [hgd]
      rw [blockSiteCorner_apply]
      split_ifs
      · change piProj hG (((hWDir S hM hR hD q (bc S.toDomSeq x) : ℝ) : ℂ) • _) = 0
        rw [h0]; simp [piProj]
      · rfl
    simp only [hz]
    have : ∀ v', Ad (Wf S (Quad.move U v').U (bc S.toDomSeq x) x)⁻¹ (0 : Mat) = 0 := fun v' => by simp [Ad]
    simp only [this]
    exact analyticAt_const
  · -- the block centre lies in `□̃⁴`, where the cone condition holds
    have h4 := mem_enl4_of_hW hM hR hD q h0
    have hQ := qgood_pts_of_cone hD hq hQG (SFBounds.bc_mem_detB S x) h4
    exact Ad_inv_apply_analyticAt (W := fun v' => Wf S (Quad.move U v').U (bc S.toDomSeq x) x)
      (fun Z => Ad_Wf_analyticAt (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hnn
        (SFBounds.bc_mem_detB S x) (mem_blockOf_bcB x) hQ Z) (analyticAt_pi_iff.1 hg _)

end WalkFamilies
end CoreLean

end
