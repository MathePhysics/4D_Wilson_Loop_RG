module

public import CoreLean.WalkProjIIIAlg
public import CoreLean.WalkScalarDirichlet
public import CoreLean.WalkCornerSeries

@[expose] public section

/-! The block operators and the first remainder on the Dirichlet data corner. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox
  WalkBridge PartitionUnity CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section BlockOperators

variable (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
local notation "Fine" => Site (SequenceAverages.N0 T)
local notation "Sites" => Fine → Mat
local notation "Data" => SequenceIndex.BPt T → Mat

/-- A data operator carried to the sites by restriction and extension. -/
noncomputable def blockOnSites (M : Module.End ℂ Data) : Module.End ℂ Sites :=
  extBL T ∘ₗ M ∘ₗ RpL T

theorem blockOnSites_mul (M K : Module.End ℂ Data) :
    blockOnSites T (M * K) = blockOnSites T M * blockOnSites T K := by
  refine LinearMap.ext fun f => ?_
  change extBL T (M (K (RpL T f))) = extBL T (M (RpL T (extBL T (K (RpL T f)))))
  rw [RpL_extBL]

/-- The projection onto retained determining values, carried to the fine
sites. -/
noncomputable def blockSiteCorner : Module.End ℂ Sites :=
  blockOnSites T (piB T hG D)

theorem blockSiteCorner_apply (f : Sites) (x : Fine) :
    blockSiteCorner hG T D f x = if x ∈ BD T D then piProj hG (f x) else 0 := by
  classical
  change extB T (piB T hG D (RpL T f)) x = _
  by_cases hx : x ∈ detB T.toDomSeq
  · rw [show extB T (piB T hG D (RpL T f)) x =
      piB T hG D (RpL T f) (toBP T x hx) from dif_pos hx]
    change (if ptOfBP T (toBP T x hx) ∈ BD T D then piProj hG (f (ptOfBP T (toBP T x hx)))
      else 0) = _
    rw [ptOfBP_toBP T x hx]
  · rw [show extB T (piB T hG D (RpL T f)) x = 0 from dif_neg hx]
    exact (if_neg (fun hy => hx (BD_sub T D hy))).symm

theorem blockSiteCorner_idem : blockSiteCorner hG T D * blockSiteCorner hG T D =
    blockSiteCorner hG T D := by
  have h : piB T hG D * piB T hG D = piB T hG D :=
    LinearMap.ext (piB_idem T hG D)
  exact (blockOnSites_mul T _ _).symm.trans (congrArg (blockOnSites T) h)

theorem blockSiteCorner_hmul (ψ : Fine → ℝ) :
    blockSiteCorner hG T D * hmulL ψ = hmulL ψ * blockSiteCorner hG T D := by
  classical
  refine LinearMap.ext fun f => funext fun x => ?_
  change blockSiteCorner hG T D (hmul ψ f) x = (ψ x : ℂ) • blockSiteCorner hG T D f x
  rw [blockSiteCorner_apply, blockSiteCorner_apply]
  by_cases hx : x ∈ BD T D
  · rw [ite_eq_left hx, ite_eq_left hx]
    exact proj_smul hG (ψ x : ℂ) (f x)
  · rw [ite_eq_right hx, ite_eq_right hx, smul_zero]

/-- A projected block kernel with a specified scalar Green operator.
This includes the mixed kernel with the given averages and the local
Green operator. -/
noncomputable def blockSiteKernel (U : Config N (SequenceAverages.N0 T))
    (Gq : Module.End ℂ Sites) : Module.End ℂ Sites :=
  blockSiteCorner hG T D * Qd T U * Gq * Gq * Qsd T U * blockSiteCorner hG T D

/-- The block kernel of the given sequence, formed on its retained data. -/
noncomputable def blockSiteOp (U : Config N (SequenceAverages.N0 T)) : Module.End ℂ Sites :=
  blockSiteKernel hG T D U (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)

/-- The compressed inverse of the block kernel, carried to the sites. -/
noncomputable def blockSiteInverse (U : Config N (SequenceAverages.N0 T)) : Module.End ℂ Sites :=
  blockOnSites T (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)

theorem blockSiteOp_transport (U : Config N (SequenceAverages.N0 T)) :
    blockSiteOp hG T D U = blockOnSites T (piB T hG D *
      Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U) * piB T hG D) := by
  refine LinearMap.ext fun f => ?_
  simp only [blockSiteOp, blockSiteKernel, blockSiteCorner, blockOnSites,
    Qd, Qsd, Mop, mul_apply_eq_comp, LinearMap.comp_apply, RpL_extBL]

theorem blockSiteCorner_inverse (U : Config N (SequenceAverages.N0 T)) :
    blockSiteCorner hG T D * blockSiteInverse hG T D U = blockSiteInverse hG T D U := by
  rw [blockSiteCorner, blockSiteInverse, ← blockOnSites_mul]
  congr 1
  exact LinearMap.ext (P_cinv (piB_idem T hG D))
-- The equality is transported through the dependent determining indices.
theorem blockSiteInverse_corner (U : Config N (SequenceAverages.N0 T)) :
    blockSiteInverse hG T D U * blockSiteCorner hG T D = blockSiteInverse hG T D U := by
  let P : Module.End ℂ Data := piB T hG D
  let X : Module.End ℂ Data := Mop
    (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
    (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
    (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)
  have hx : cinv P X * P = cinv P X :=
    LinearMap.ext fun f => cinv_P (T := X) (piB_idem T hG D) f
  change blockOnSites T (cinv P X) * blockOnSites T P = blockOnSites T (cinv P X)
  rw [← blockOnSites_mul, hx]

theorem blockSiteOp_inverse (U : Config N (SequenceAverages.N0 T))
    (hK : IsUnit (ckern (piB T hG D)
      (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    blockSiteOp hG T D U * blockSiteInverse hG T D U = blockSiteCorner hG T D := by
  rw [blockSiteOp_transport, blockSiteInverse, ← blockOnSites_mul, blockSiteCorner]
  congr 1
  refine LinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, blockInvD]
  rw [P_cinv (piB_idem T hG D)]
  exact P_T_cinv (piB_idem T hG D) hK f

end BlockOperators

section CubeGeometry

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Sites" => Fine → Mat

/-- Near a retained cube, the local clipped data and the global retained
data coincide. Each of these sets tests inclusion of the entire block. -/
theorem block_data_clip_near_iff {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Fine}
    (hy : dist (S.ef y) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1) :
    y ∈ BD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) ↔ y ∈ BD S (S.ef ⁻¹' ΩD) := by
  classical
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  change y ∈ BD T C ↔ y ∈ BD S D
  have hs := sM_pos (S := S) q.1
  have hnear : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
  have hsc := sc_near_eq hM hR hqt hme heM hnear
  have hb := detB_near_iff hM hR hqt hme heM hnear
  have hblk (x : Fine) :
      x ∈ Blk (T.toDomSeq) (T.toDomSeq.sc y) y ↔ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y := by
    change x ∈ Blk S.toDomSeq (T.toDomSeq.sc y) y ↔ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y
    rw [hsc]
  have hC : C = D ∩ cubeD (S := S) hM hR hqt hme heM := by
    simp only [C, scalarCubeDir, dite_eq_left hq, D, cubeD, hqt] <;> rfl
  constructor
  · intro hg
    obtain ⟨hyB, hyD⟩ := (mem_BD T).1 hg
    refine (mem_BD S).2 ⟨hb.1 hyB, fun x hx => ?_⟩
    have hh : x ∈ C := hyD x ((hblk x).2 hx)
    rw [hC] at hh
    exact hh.1
  · intro hg
    obtain ⟨hyB, hyD⟩ := (mem_BD S).1 hg
    refine (mem_BD T).2 ⟨hb.2 hyB, fun x hx => ?_⟩
    have hx' := (hblk x).1 hx
    change x ∈ C
    rw [hC]
    exact ⟨hyD x hx', blk_near_cubeD hM hR hqt hme heM hy hx'⟩

/-- The square partition acts as the identity on the retained data. -/
theorem blockDirichlet_partition :
    (∑ q, hCDir (N := N) S hM hR hD q * hCDir S hM hR hD q) *
      blockSiteCorner hG S (S.ef ⁻¹' ΩD) = blockSiteCorner hG S (S.ef ⁻¹' ΩD) := by
  classical
  refine LinearMap.ext fun f => funext fun x => ?_
  let D := S.ef ⁻¹' ΩD
  let E : Module.End ℂ Sites := blockSiteCorner hG S D
  let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Sites := hCDir S hM hR hD
  change ((∑ q, H q * H q) * E) f x = E f x
  rw [Finset.sum_mul, LinearMap.sum_apply, Finset.sum_apply]
  have he (q : (WalkBridge.toScales S hM hR).Idx) :
      ((H q * H q) * E) f x =
        ((hWDir S hM hR hD q x ^ 2 : ℝ) : ℂ) • E f x := by
    change (hWDir S hM hR hD q x : ℂ) • ((hWDir S hM hR hD q x : ℂ) • E f x) = _
    rw [smul_smul, Complex.ofReal_pow, pow_two]
  simp only [he]
  change (∑ q, ((hWDir S hM hR hD q x ^ 2 : ℝ) : ℂ) • E f x) = E f x
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum S hM hR hD hx,
      Complex.ofReal_one, one_smul]
  · have hb : x ∉ BD S D := by
      intro h
      have hxB : x ∈ Blk S.toDomSeq (S.toDomSeq.sc x) x := by
        simpa only [bc_of_detB S (BD_sub S D h)] using mem_blk_bc S x
      exact hx (((mem_BD S).mp h).2 x hxB)
    have hx0 : E f x = 0 := by rw [blockSiteCorner_apply, if_neg hb]
    simp [hx0]

end CubeGeometry

end WalkLocal
end CoreLean
