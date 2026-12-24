module

public import CoreLean.SBW5
public import CoreLean.SBW6

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the local block inverse along the moves

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): at the admissible pairs the
local operators of `□` are holomorphic. `localInv_analyticAt`: at a quadruple `Quad.move U v` with the cone conditions
near `□` (`ConeHyp`) and the two compressed kernels of the local sequence invertible (`clipped_cube_units3`), the local
block inverse `C_□ = blockDirichletLocalInv` is analytic along `v' ↦ Quad.move U v'` at `v`
(`blockInvD_analyticAt_cone` with `cubeT_pts_good`; `C_□ = extB ∘ blockInvD ∘ R`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **`C_□` is analytic along the moves** at a quadruple with the cone conditions near `□` and the local kernels
invertible. -/
theorem localInv_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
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
    (f : Site (SequenceAverages.N0 S) → Mat) :
    AnalyticAt ℂ (fun v' => blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q f) v := by
  classical
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  have hT2 : 2 ≤ T.mM := hmM
  have hn := hn_of_mM T hT2
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  obtain ⟨-, hB⟩ := blockInvD_analyticAt_cone hG T (scalarCubeDir (S := S) hM hR hme heM hD q) hn
    (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hPts hKF hKM
  have e (v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
      blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q f =
        extB T (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) (Quad.move U v').U 1
          (scalarCubeDir (S := S) hM hR hme heM hD q) (RpL T f)) := by
    have hL : blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q =
        blockSiteInverse hG T (scalarCubeDir (S := S) hM hR hme heM hD q) (Quad.move U v').U := by
      unfold blockDirichletLocalInv
      exact dite_eq_left hq
    rw [hL]
    rfl
  simp only [e]
  refine SFBounds.pi_analyticAt fun x => ?_
  by_cases hx : x ∈ detB T.toDomSeq
  · simp only [extB, dif_pos hx]
    exact analyticAt_pi_iff.1 (hB (RpL T f)) _
  · simp only [extB, dif_neg hx]
    exact analyticAt_const

end WalkFamilies
end CoreLean

end
