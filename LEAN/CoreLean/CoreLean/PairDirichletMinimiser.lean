import CoreLean.PairDirichletLayerBlock
import CoreLean.PairDirichletGauge
import CoreLean.SequenceSymmetry

/-! The supported Dirichlet minimiser and its physical transpose. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators ConcretePairing
  BlockFormDirichlet PairConcrete CompressedInverse SFBounds SequenceSymmetry

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U

/-- Restriction to the retained layer bonds. -/
def retainedLayerRestrictL (ΩD : Set (Tor (ellT S.L S.mT))) :
    (LBond S → Mat) →ₗ[ℂ] (retainedLayerBonds S ΩD → Mat) :=
  LinearMap.pi fun c => LinearMap.proj c.val

/-- Zero extension of a field on the retained layer bonds. -/
def retainedLayerExtendL (ΩD : Set (Tor (ellT S.L S.mT))) :
    (retainedLayerBonds S ΩD → Mat) →ₗ[ℂ] (LBond S → Mat) := by
  classical
  exact LinearMap.pi fun c => if h : c ∈ retainedLayerBonds S ΩD then
    LinearMap.proj (⟨c, h⟩ : retainedLayerBonds S ΩD) else 0

/-- Restrict the data to the retained bonds, solve the layer equation,
and extend the solution by zero. -/
def retainedLayerInverseL {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) : Module.End ℂ (LBond S → Mat) :=
  retainedLayerExtendL ΩD ∘ₗ retainedLayerGreenSolve hG U F ∘ₗ retainedLayerRestrictL ΩD

theorem retainedLayerInverseL_apply {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (ν : LBond S → Mat) (c : LBond S) :
    retainedLayerInverseL hG ΩD U F ν c =
      extendLayerData S (retainedLayerGreenSolve hG U F
        (fun p : retainedLayerBonds S ΩD => ν p.val)) c := by
  classical
  simp only [retainedLayerInverseL, retainedLayerExtendL, retainedLayerRestrictL,
    LinearMap.comp_apply, LinearMap.pi_apply]
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · simp only [extendLayerData, dif_pos hc, LinearMap.proj_apply]
    rfl
  · simp only [extendLayerData, dif_neg hc, LinearMap.zero_apply]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- The layer equation unfolds nested compressions and trace pairings.
private theorem retainedLayerInverseL_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hU : IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))))
    (ν η : LBond S → Mat) :
    let L := retainedLayerInverseL hG ΩD U F
    pairLB S N (L ν) (Q[U] (F (Qs[U] (L η)))) = pairLB S N (L ν) η := by
  classical
  intro L
  simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · let p : retainedLayerBonds S ΩD := ⟨c, hc⟩
    have hLie : L ν c ∈ G.lieC := by
      dsimp only [L]
      rw [retainedLayerInverseL_apply]
      simp only [extendLayerData, dif_pos hc]
      exact retainedLayerUnscale_mem hG _ _
    have h := retainedLayerGreenSolve_projected hG U F (fun q : retainedLayerBonds S ΩD => η q.val) hU p
    have he : L η = extendLayerData S (retainedLayerGreenSolve hG U F
        (fun q : retainedLayerBonds S ΩD => η q.val)) :=
      funext (retainedLayerInverseL_apply hG ΩD U F η)
    rw [← he] at h
    change piProj hG (Q[U] (F (Qs[U] (L η))) c) = piProj hG (η c) at h
    congr 1
    calc
      _ = ntr (piProj hG (L ν c) * Q[U] (F (Qs[U] (L η))) c) := by
        rw [RelativeAverage.piProj_self hG hLie]
      _ = ntr (L ν c * piProj hG (Q[U] (F (Qs[U] (L η))) c)) :=
        CriticalSequence.ntr_proj_symm hG _ _
      _ = ntr (L ν c * piProj hG (η c)) := by rw [h]
      _ = ntr (L ν c * η c) := by
        rw [← CriticalSequence.ntr_proj_symm, RelativeAverage.piProj_self hG hLie]
  · have hzero : L ν c = 0 := by
      dsimp only [L]
      rw [retainedLayerInverseL_apply]
      exact extendLayerData_zero _ _ hc
    simp [hzero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- The layer equation unfolds nested compressions and trace pairings.
/-- Symmetry of the retained layer inverse in the physical pairings. -/
theorem retainedLayerInverseL_symm {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hU : IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))))
    (hF : ∀ A B, pairForm1 (aC S) (F A) B = pairForm1 (aC S) A (F B))
    (ν η : LBond S → Mat) :
    let L := retainedLayerInverseL hG ΩD U F
    pairLB S N (L ν) η = pairLB S N ν (L η) := by
  intro L
  calc
    _ = pairLB S N (L ν) (Q[U] (F (Qs[U] (L η)))) :=
      (retainedLayerInverseL_pair hG ΩD U F hU ν η).symm
    _ = pairForm1 (aC S) (Qs[U] (L ν)) (F (Qs[U] (L η))) :=
      (QseqStar_spec S _ _ _ _ _).symm
    _ = pairForm1 (aC S) (F (Qs[U] (L ν))) (Qs[U] (L η)) := (hF _ _).symm
    _ = pairForm1 (aC S) (Qs[U] (L η)) (F (Qs[U] (L ν))) := pairForm1_symm _ _ _
    _ = pairLB S N (L η) (Q[U] (F (Qs[U] (L ν)))) := QseqStar_spec S _ _ _ _ _
    _ = pairLB S N (L η) ν := retainedLayerInverseL_pair hG ΩD U F hU η ν
    _ = _ := pairLB_symm S N _ _

set_option quotPrecheck false in
local notation "data[" ΩD "," U "," J "]" =>
  (⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- The minimiser (G_{pi,D}Q^*Y_D^{-1}) on the retained layer bonds. -/
def dirichletHpi {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms) :
    (LBond S → Mat) →ₗ[ℂ] Forms :=
  let F := dirichletGpi S hG data[ΩD,U,J]
  F ∘ₗ Qs[U] ∘ₗ retainedLayerInverseL hG ΩD U F

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- The layer equation unfolds nested compressions and trace pairings.
/-- The transpose of a supported layer response applies the retained
inverse to the average of the symmetric fine Green response. -/
theorem retained_layer_response_transpose {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hU : IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))))
    (hF : ∀ A B, pairForm1 (aC S) (F A) B = pairForm1 (aC S) A (F B)) (J : Forms) :
    let L := retainedLayerInverseL hG ΩD U F
    transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
      (F ∘ₗ Qs[U] ∘ₗ L) J = L (Q[U] (F J)) := by
  intro L
  apply sub_eq_zero.mp
  apply (pairLB_nondegenerate S N).1
  intro f
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc
    _ = pairForm1 (aC S) J ((F ∘ₗ Qs[U] ∘ₗ L) f) := transpose_spec _ _ _ _ _ _
    _ = pairForm1 (aC S) J (F (Qs[U] (L f))) := rfl
    _ = pairForm1 (aC S) (F J) (Qs[U] (L f)) := (hF _ _).symm
    _ = pairForm1 (aC S) (Qs[U] (L f)) (F J) := pairForm1_symm _ _ _
    _ = pairLB S N (L f) (Q[U] (F J)) := QseqStar_spec S _ _ _ _ _
    _ = pairLB S N f (L (Q[U] (F J))) := retainedLayerInverseL_symm hG ΩD U F hU hF _ _
    _ = _ := pairLB_symm S N _ _

set_option maxRecDepth 4096 in
/-- The transpose of the supported first-order minimiser applies the
layer inverse to the averaged first-order Green response. -/
theorem dirichletHpi_transpose_current {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms) :
    let d := data[ΩD,U,J]
    let F := dirichletGpi S hG d
    UnitG' S hG d → UnitMD S hG d →
    IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))) →
    transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
      (dirichletHpi hG ΩD U J) J = retainedLayerInverseL hG ΩD U F (Q[U] (F J)) := by
  intro d F hK0 hKD hKπ hU
  exact retained_layer_response_transpose hG ΩD U F hU
    (dirichletGpi_symm S hG d hK0 hKD hKπ) J

end

end CoreLean.WalkLocal
