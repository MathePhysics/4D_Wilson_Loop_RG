import CoreLean.RetainedFluctuationPropagator

/-! The projection identities for the concrete supported fluctuation operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFBounds PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "rawQ[" V "]" => Qseq S (fun _ => True) logM V
local notation "rawQs[" V "]" => QseqStar S (fun _ => True) logM V
set_option quotPrecheck false in
local notation "layerUnit[" S "," hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

set_option maxRecDepth 4096 in
/-- On retained layer fields the average of the supported minimiser
is the layer compression. This is the scaled layer equation. -/
theorem retainedFluctuation_QH1 {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J]) :
    retainedFluctuationQ hG ΩD V ∘ₗ dirichletH1 hG ΩD V J =
      retainedLayerExtendL ΩD ∘ₗ piFun hG (retainedLayerBonds S ΩD) ∘ₗ retainedLayerRestrictL ΩD := by
  classical
  let F := dirichletG1 hG ΩD V J
  let L := retainedLayerInverseL hG ΩD V F
  let B := retainedLayerExtendL ΩD ∘ₗ piFun hG (retainedLayerBonds S ΩD) ∘ₗ retainedLayerRestrictL ΩD
  have hF (A : Forms) : piF1 hG (S.ef ⁻¹' ΩD) (F A) = F A :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) A
  have hH (ν : LayerFields) : dirichletH1 hG ΩD V J ν = F (rawQs[V] (L ν)) := rfl
  refine LinearMap.ext fun ν => funext fun c => ?_
  change B (rawQ[V] (piF1 hG (S.ef ⁻¹' ΩD) (dirichletH1 hG ΩD V J ν))) c = B ν c
  rw [hH, hF]
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · let b : retainedLayerBonds S ΩD := ⟨c, hc⟩
    have hb := retainedLayerGreenSolve_projected hG V F (fun q : retainedLayerBonds S ΩD => ν q.val) hLayer b
    have hL : L ν = extendLayerData S
        (retainedLayerGreenSolve hG V F (fun q : retainedLayerBonds S ΩD => ν q.val)) :=
      funext (retainedLayerInverseL_apply hG ΩD V F ν)
    rw [← hL] at hb
    simpa only [B, retainedLayerExtendL, retainedLayerRestrictL, LinearMap.comp_apply,
      LinearMap.pi_apply, dite_eq_left hc, LinearMap.proj_apply, piFun, LinearMap.coe_mk,
      AddHom.coe_mk, b] using hb
  · simp only [B, retainedLayerExtendL, LinearMap.comp_apply, LinearMap.pi_apply, dite_eq_right hc,
      LinearMap.zero_apply]

set_option maxRecDepth 4096 in
/-- The projection identity needed on the image of the retained average. -/
theorem retainedFluctuation_QH1Q {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J]) :
    retainedFluctuationQ hG ΩD V ∘ₗ dirichletH1 hG ΩD V J ∘ₗ retainedFluctuationQ hG ΩD V =
      retainedFluctuationQ hG ΩD V := by
  classical
  rw [← LinearMap.comp_assoc, retainedFluctuation_QH1 hG ΩD V J hLayer]
  refine LinearMap.ext fun A => funext fun c => ?_
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · simp only [retainedFluctuationQ, retainedLayerExtendL, retainedLayerRestrictL,
      LinearMap.comp_apply, LinearMap.pi_apply, dite_eq_left hc,
      LinearMap.proj_apply, piFun, LinearMap.coe_mk, AddHom.coe_mk, piProj_idem]
  · simp only [retainedFluctuationQ, retainedLayerExtendL, LinearMap.comp_apply,
      LinearMap.pi_apply, dite_eq_right hc, LinearMap.zero_apply]

end
end CoreLean.WalkLocal
