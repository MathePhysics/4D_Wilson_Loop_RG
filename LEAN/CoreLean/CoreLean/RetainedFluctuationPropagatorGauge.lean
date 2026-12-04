import CoreLean.RetainedFluctuationPropagatorProjection
import CoreLean.RetainedLandauOperatorsGauge

/-! Physical transposes and gauge directions of the retained fluctuation operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFBounds PairConcrete CompressedInverse SequenceSymmetry SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "rawQ[" V "]" => Qseq S (fun _ => True) logM V
local notation "rawQs[" V "]" => QseqStar S (fun _ => True) logM V

/-- The supported gradient and divergence are transposes for the physical pairings. -/
theorem retainedFluctuationD_adjoint {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (f : Scalars) (A : Forms) :
    pairForm1 (aC S) (retainedFluctuationD hG ΩD V f) A =
      pairForm0 (aC S) f (retainedFluctuationDs hG ΩD V A) :=
  retainedLandauD_transpose hG ΩD V f A

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
-- Remove the layer compression by transposing it onto the supported inverse.
private theorem retainedFluctuation_layer_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (ν : LayerFields) (A : Forms)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    pairLB S N (retainedLayerInverseL hG ΩD V F ν) (retainedFluctuationQ hG ΩD V A) =
      pairLB S N (retainedLayerInverseL hG ΩD V F ν) (rawQ[V] A) := by
  classical
  let L := retainedLayerInverseL hG ΩD V F
  simp only [retainedFluctuationQ, LinearMap.comp_apply, hA, pairLB, CriticalConcrete.pairF, wpair_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · have hLie : L ν c ∈ G.lieC := by
      dsimp only [L]
      rw [retainedLayerInverseL_apply]
      simp only [extendLayerData, dite_eq_left hc]
      exact retainedLayerUnscale_mem hG _ _
    simp only [retainedLayerExtendL, retainedLayerRestrictL, LinearMap.pi_apply, dite_eq_left hc,
      LinearMap.proj_apply, piFun, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    change ntr (L ν c * piProj hG (rawQ[V] A c)) = ntr (L ν c * rawQ[V] A c)
    rw [← CriticalSequence.ntr_proj_symm hG, RelativeAverage.piProj_self hG hLie]
  · have hz : L ν c = 0 := by
      dsimp only [L]
      rw [retainedLayerInverseL_apply]
      exact extendLayerData_zero S _ hc
    change _ * ntr (L ν c * _) = _ * ntr (L ν c * _)
    simp only [hz, zero_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Take the physical transpose of the supported gradient equality.
/-- The transposed gauge identity follows from the direct gauge identity. -/
theorem retainedFluctuation_gauge_transpose {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))) :
    let D := retainedFluctuationD hG ΩD V
    let Ds := retainedFluctuationDs hG ΩD V
    let F := dirichletG1 hG ΩD V J
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let Gp₀ := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    F ∘ₗ D ∘ₗ R = D ∘ₗ Gp₀ ∘ₗ R →
    R ∘ₗ Ds ∘ₗ F = R ∘ₗ Gp₀ ∘ₗ Ds := by
  intro D Ds F R Gp₀ hGauge
  let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
  have hR (f g : Scalars) : pairForm0 (aC S) (R f) g = pairForm0 (aC S) f (R g) :=
    RsD_symm S hG d hUnits.1 hUnits.2.1 f g
  have hG' (f g : Scalars) : pairForm0 (aC S) (Gp₀ f) g = pairForm0 (aC S) f (Gp₀ g) :=
    SequenceSymmetry.Gp_symm S hG d hUnits.1 f g
  have hF (A A' : Forms) : pairForm1 (aC S) (F A) A' = pairForm1 (aC S) A (F A') :=
    dirichletG1_symm hG hUnits J A A' hFine
  have hD (f : Scalars) (A : Forms) :
      pairForm1 (aC S) (D f) A = pairForm0 (aC S) f (Ds A) :=
    retainedFluctuationD_adjoint hG ΩD V f A
  refine LinearMap.ext fun A => ?_
  change R (Ds (F A)) = R (Gp₀ (Ds A))
  apply sub_eq_zero.mp
  apply (pairForm0_nondegenerate (a0_pos S)).1
  intro f
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have he : F (D (R f)) = D (Gp₀ (R f)) := LinearMap.congr_fun hGauge f
  calc
    _ = pairForm0 (aC S) (Ds (F A)) (R f) := hR _ _
    _ = pairForm1 (aC S) (D (R f)) (F A) := (pairForm0_symm _ _ _).trans (hD _ _).symm
    _ = pairForm1 (aC S) (F (D (R f))) A := (hF _ _).symm
    _ = pairForm1 (aC S) (D (Gp₀ (R f))) A := by rw [he]
    _ = pairForm0 (aC S) (Gp₀ (R f)) (Ds A) := hD _ _
    _ = pairForm0 (aC S) (R f) (Gp₀ (Ds A)) := hG' _ _
    _ = pairForm0 (aC S) (Gp₀ (Ds A)) (R f) := pairForm0_symm _ _ _
    _ = _ := (hR _ _).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2700000 in
-- Pair the minimiser with a supported gauge direction and use the layer constraint.
/-- The supported minimiser has zero gauge divergence if the average
of the Green response in the gauge directions vanishes. -/
theorem retainedFluctuation_RDsH1_zero {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))) :
    let D := retainedFluctuationD hG ΩD V
    let Ds := retainedFluctuationDs hG ΩD V
    let Q := retainedFluctuationQ hG ΩD V
    let F := dirichletG1 hG ΩD V J
    let H := dirichletH1 hG ΩD V J
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    Q ∘ₗ F ∘ₗ D ∘ₗ R = 0 → R ∘ₗ Ds ∘ₗ H = 0 := by
  intro D Ds Q F H R hGauge
  let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
  let L := retainedLayerInverseL hG ΩD V F
  have hR (f g : Scalars) : pairForm0 (aC S) (R f) g = pairForm0 (aC S) f (R g) :=
    RsD_symm S hG d hUnits.1 hUnits.2.1 f g
  have hF (A A' : Forms) : pairForm1 (aC S) (F A) A' = pairForm1 (aC S) A (F A') :=
    dirichletG1_symm hG hUnits J A A' hFine
  have hP (A : Forms) : piF1 hG (S.ef ⁻¹' ΩD) (F A) = F A :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) A
  have hD (f : Scalars) (A : Forms) :
      pairForm1 (aC S) (D f) A = pairForm0 (aC S) f (Ds A) :=
    retainedFluctuationD_adjoint hG ΩD V f A
  refine LinearMap.ext fun ν => ?_
  change R (Ds (H ν)) = 0
  apply (pairForm0_nondegenerate (a0_pos S)).1
  intro f
  have hz : Q (F (D (R f))) = 0 := LinearMap.congr_fun hGauge f
  calc
    _ = pairForm0 (aC S) (Ds (H ν)) (R f) := hR _ _
    _ = pairForm1 (aC S) (D (R f)) (H ν) := (pairForm0_symm _ _ _).trans (hD _ _).symm
    _ = pairForm1 (aC S) (F (D (R f))) (rawQs[V] (L ν)) := (hF _ _).symm
    _ = pairForm1 (aC S) (rawQs[V] (L ν)) (F (D (R f))) := pairForm1_symm _ _ _
    _ = pairLB S N (L ν) (rawQ[V] (F (D (R f)))) := QseqStar_spec S _ _ _ _ _
    _ = pairLB S N (L ν) (Q (F (D (R f)))) :=
      (retainedFluctuation_layer_pair hG ΩD V F ν _ (hP _)).symm
    _ = 0 := by rw [hz, LinearMap.map_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- Keep the scalar inverse and its constraint on the supported spaces.
/-- The third gauge identity on the wide domain, using the supported
gradient of the coarse-kernel potential and the scalar Green equation. -/
theorem retainedFluctuation_RDsG1DR {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hUnits : RetainedPropagatorInvertible hG ΩD V) :
    let D := retainedFluctuationD hG ΩD V
    let Ds := retainedFluctuationDs hG ΩD V
    let F := dirichletG1 hG ΩD V J
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let Gp₀ := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    F ∘ₗ D ∘ₗ R = D ∘ₗ Gp₀ ∘ₗ R → R ∘ₗ Ds ∘ₗ F ∘ₗ D ∘ₗ R = R := by
  intro D Ds F R Gp₀ hGauge
  let dom := S.ef ⁻¹' ΩD
  let P₀ := piF0 hG dom
  let P₁ := piF1 hG dom
  let d : Data S N := ⟨fun _ => True, logM, V, 0, 1, dom⟩
  let Δ := DeltaP S d.inN d.log d.U d.aa
  refine LinearMap.ext fun f => ?_
  let u := Gp₀ (R f)
  have hu : P₀ u = u := P_cinv (P := P₀) (T := Δ) (piF0_idem hG dom) _
  have hQu : Qpseq S d.inN d.log V u = 0 :=
    retained_landau_Qpseq_Gp_RsD_zero hG ΩD V hWide hW hUnits.2.1 f
  have hGrad : D u = D0L (aC S) V u :=
    retained_landau_gradient_supported hG ΩD V hV hWide hu hQu
  have hDout : P₁ (D u) = D u := piF1_idem hG dom _
  have hΔ : Δ u = Ds1L (aC S) V (D0L (aC S) V u) := by
    simp only [Δ, d, DeltaP, aC, LinearMap.add_apply, LinearMap.comp_apply,
      constraintOp0, hQu, map_zero, add_zero]
  have hDsD : Ds (D u) = P₀ (Δ u) := by
    change P₀ (Ds1L (aC S) V (P₁ (D u))) = P₀ (Δ u)
    rw [hDout, hGrad, hΔ]
  have hPg (v : Scalars) : P₀ (Gp₀ v) = Gp₀ v :=
    P_cinv (P := P₀) (T := Δ) (piF0_idem hG dom) v
  have hPr : P₀ (R f) = R f := by
    change P₀ (P₀ f - Xop (piB S hG dom) Gp₀ (Qpseq S d.inN d.log V)
      (QpseqStar S d.inN d.log V) f) = _
    rw [map_sub, piF0_idem, Xop_apply, hPg]
    rfl
  have hInv : P₀ (Δ u) = P₀ (R f) := P_T_cinv (piF0_idem hG dom) hUnits.1 (R f)
  have hGD : F (D (R f)) = D u := LinearMap.congr_fun hGauge f
  change R (Ds (F (D (R f)))) = R f
  rw [hGD, hDsD, hInv, hPr]
  exact dirichlet_Rs_idem S hG d hUnits.2.1 f

set_option quotPrecheck false in
local notation "layerUnit[" S "," hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Transfer symmetry through the two physical pairings and the retained compression.
/-- The retained covariance is symmetric in the physical bilinear pairing
where the corrected fine and retained layer inverses are defined. -/
theorem retainedFluctuationCovariance_symm {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J]) (A B : Forms) :
    pairForm1 (aC S) (retainedFluctuationCovariance hG ΩD V J A) B =
      pairForm1 (aC S) A (retainedFluctuationCovariance hG ΩD V J B) := by
  let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
  let D := retainedFluctuationD hG ΩD V
  let Ds := retainedFluctuationDs hG ΩD V
  let Q := retainedFluctuationQ hG ΩD V
  let F := dirichletG1 hG ΩD V J
  let H := dirichletH1 hG ΩD V J
  let L := retainedLayerInverseL hG ΩD V F
  let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
  let B₁ : LinearMap.BilinForm ℂ Forms := pairForm1 (aC S)
  let B₀ : LinearMap.BilinForm ℂ Scalars := pairForm0 (aC S)
  have hR (u v : Scalars) : B₀ (R u) v = B₀ u (R v) := RsD_symm S hG d hUnits.1 hUnits.2.1 u v
  have hF (X Y : Forms) : B₁ (F X) Y = B₁ X (F Y) := dirichletG1_symm hG hUnits J X Y hFine
  have hP (X : Forms) : piF1 hG (S.ef ⁻¹' ΩD) (F X) = F X :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) X
  have hD (u : Scalars) (X : Forms) : B₁ (D u) X = B₀ u (Ds X) :=
    retainedFluctuationD_adjoint hG ΩD V u X
  have hGauge : B₁ (F (D (R (Ds (F A))))) B = B₁ A (F (D (R (Ds (F B))))) := by
    calc
      _ = B₁ (D (R (Ds (F A)))) (F B) := hF _ _
      _ = B₀ (R (Ds (F A))) (Ds (F B)) := hD _ _
      _ = B₀ (Ds (F A)) (R (Ds (F B))) := hR _ _
      _ = B₀ (R (Ds (F B))) (Ds (F A)) := pairForm0_symm _ _ _
      _ = B₁ (D (R (Ds (F B)))) (F A) := (hD _ _).symm
      _ = B₁ (F A) (D (R (Ds (F B)))) := pairForm1_symm _ _ _
      _ = _ := hF _ _
  have hLayerPair (X Y : Forms) : B₁ (H (Q (F X))) Y = pairLB S N (L (Q (F X))) (Q (F Y)) := by
    calc
      _ = B₁ (rawQs[V] (L (Q (F X)))) (F Y) := hF _ _
      _ = pairLB S N (L (Q (F X))) (rawQ[V] (F Y)) := QseqStar_spec S _ _ _ _ _
      _ = _ := (retainedFluctuation_layer_pair hG ΩD V F _ _ (hP Y)).symm
  have hAverage : B₁ (H (Q (F A))) B = B₁ A (H (Q (F B))) := by
    calc
      _ = pairLB S N (L (Q (F A))) (Q (F B)) := hLayerPair A B
      _ = pairLB S N (Q (F A)) (L (Q (F B))) := retainedLayerInverseL_symm hG ΩD V F hLayer hF _ _
      _ = pairLB S N (L (Q (F B))) (Q (F A)) := pairLB_symm S N _ _
      _ = B₁ (H (Q (F B))) A := (hLayerPair B A).symm
      _ = _ := pairForm1_symm _ _ _
  change B₁ (F A - F (D (R (Ds (F A)))) - H (Q (F A))) B =
    B₁ A (F B - F (D (R (Ds (F B)))) - H (Q (F B)))
  simp only [map_sub, LinearMap.sub_apply]
  rw [hF A B, hGauge, hAverage]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- The physical transpose of C = P G₁ is G₁ Pᵀ.
/-- The second factorisation of the retained covariance, by the physical transpose. -/
theorem retainedFluctuationCovariance_eq_green_transpose {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J]) :
    let P := retainedFluctuationProjection hG ΩD V J
    let F := dirichletG1 hG ΩD V J
    let C := retainedFluctuationCovariance hG ΩD V J
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let Pt := transpose B B (pairForm1_nondegenerate (a0_pos S)) P
    C = P ∘ₗ F → C = F ∘ₗ Pt := by
  intro P F C B Pt hC
  refine LinearMap.ext fun A => ?_
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro X
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  change B (C A) X = B (F (Pt A)) X
  calc
    _ = B A (C X) := retainedFluctuationCovariance_symm hG ΩD V J hUnits hFine hLayer A X
    _ = B A (P (F X)) := by rw [hC]; rfl
    _ = B (Pt A) (F X) := (transpose_spec B B _ P A (F X)).symm
    _ = _ := (dirichletG1_symm hG hUnits J (Pt A) X hFine).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Supply the scalar equation, layer equation and physical transposes to the projection identities.
/-- Clause (ii) from the two supported Landau identities at the physical current. -/
theorem retainedFluctuation_gauge_identities {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J]) :
    let D := retainedFluctuationD hG ΩD V
    let Ds := retainedFluctuationDs hG ΩD V
    let Q := retainedFluctuationQ hG ΩD V
    let F := dirichletG1 hG ΩD V J
    let Gp₀ := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let P := retainedFluctuationProjection hG ΩD V J
    let C := retainedFluctuationCovariance hG ΩD V J
    let Pt := transpose (pairForm1 (aC S)) (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) P
    F ∘ₗ D ∘ₗ R = D ∘ₗ Gp₀ ∘ₗ R → Q ∘ₗ F ∘ₗ D ∘ₗ R = 0 →
    R ∘ₗ Ds ∘ₗ F = R ∘ₗ Gp₀ ∘ₗ Ds ∧ F ∘ₗ D ∘ₗ R = D ∘ₗ Gp₀ ∘ₗ R ∧
    R ∘ₗ Ds ∘ₗ F ∘ₗ D ∘ₗ R = R ∧ Q ∘ₗ P = 0 ∧ R ∘ₗ Ds ∘ₗ P = 0 ∧
    P ∘ₗ P = P ∧
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → Q A = 0 → R (Ds A) = 0 → P A = A) ∧
    C = P ∘ₗ F ∧ C = F ∘ₗ Pt := by
  intro D Ds Q F Gp₀ R P C Pt hGauge hQGauge
  have hTranspose := retainedFluctuation_gauge_transpose hG ΩD V J hUnits hFine hGauge
  have hRDG := retainedFluctuation_RDsG1DR hG ΩD V J hV hWide hW hUnits hGauge
  have hRDH := retainedFluctuation_RDsH1_zero hG ΩD V J hUnits hFine hQGauge
  obtain ⟨hQ, hR, hP, hFixed, hC⟩ :=
    retainedFluctuation_projection_identities hG ΩD V J hLayer hRDG hQGauge hRDH
  exact ⟨hTranspose, hGauge, hRDG, hQ, hR, hP, hFixed, hC,
    retainedFluctuationCovariance_eq_green_transpose hG ΩD V J hUnits hFine hLayer hC⟩

end

end CoreLean.WalkLocal
