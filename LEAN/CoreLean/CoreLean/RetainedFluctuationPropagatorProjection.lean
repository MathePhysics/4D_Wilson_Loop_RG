import CoreLean.RetainedFluctuationPropagatorLayer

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

private theorem fluctuation_projection_on_support {E₀ E₁ W : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup W] [Module ℂ W]
    (P₁ F : Module.End ℂ E₁) (R : Module.End ℂ E₀)
    (D : E₀ →ₗ[ℂ] E₁) (Ds : E₁ →ₗ[ℂ] E₀) (Q : E₁ →ₗ[ℂ] W) (H : W →ₗ[ℂ] E₁)
    (hP₁ : ∀ A, P₁ (P₁ A) = P₁ A) (hF : ∀ A, P₁ (F A) = F A) (hH : ∀ ν, P₁ (H ν) = H ν)
    (hQ : ∀ A, Q (P₁ A) = Q A) (hDs : ∀ A, Ds (P₁ A) = Ds A)
    (hQH : ∀ A, Q (H (Q A)) = Q A) (hQFD : ∀ f, Q (F (D (R f))) = 0)
    (hRDFD : ∀ f, R (Ds (F (D (R f)))) = R f) (hRDH : ∀ ν, R (Ds (H ν)) = 0) :
    let P := P₁ - H ∘ₗ Q - F ∘ₗ D ∘ₗ R ∘ₗ Ds
    let C := F - F ∘ₗ D ∘ₗ R ∘ₗ Ds ∘ₗ F - H ∘ₗ Q ∘ₗ F
    Q ∘ₗ P = 0 ∧ R ∘ₗ Ds ∘ₗ P = 0 ∧ P ∘ₗ P = P ∧
    (∀ A, P₁ A = A → Q A = 0 → R (Ds A) = 0 → P A = A) ∧ C = P ∘ₗ F := by
  intro P C
  have hP (A : E₁) : P A = P₁ A - H (Q A) - F (D (R (Ds A))) := rfl
  have hPout (A : E₁) : P₁ (P A) = P A := by
    rw [hP, map_sub, map_sub, hP₁, hH, hF]
  have hQP (A : E₁) : Q (P A) = 0 := by
    rw [hP, map_sub, map_sub, hQ, hQH, hQFD, sub_self, sub_zero]
  have hRP (A : E₁) : R (Ds (P A)) = 0 := by
    rw [hP, map_sub, map_sub, map_sub, map_sub, hDs, hRDH, hRDFD, sub_zero, sub_self]
  have hFix (A : E₁) (h₁ : P₁ A = A) (h₂ : Q A = 0) (h₃ : R (Ds A) = 0) : P A = A := by
    rw [hP, h₁, h₂, h₃, map_zero, map_zero, map_zero, sub_zero, sub_zero]
  refine ⟨LinearMap.ext hQP, LinearMap.ext hRP,
    LinearMap.ext fun A => hFix _ (hPout A) (hQP A) (hRP A), hFix, LinearMap.ext fun A => ?_⟩
  change F A - F (D (R (Ds (F A)))) - H (Q (F A)) = P (F A)
  rw [hP, hF]
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- Reduce the compressed compositions at an arbitrary fine field.
/-- Projection and covariance identities after the supported gauge
equations have been established for the current. -/
theorem retainedFluctuation_projection_identities {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J]) :
    let P₁ := piF1 hG (S.ef ⁻¹' ΩD)
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let Q := retainedFluctuationQ hG ΩD V
    let D := retainedFluctuationD hG ΩD V
    let Ds := retainedFluctuationDs hG ΩD V
    let F := dirichletG1 hG ΩD V J
    let H := dirichletH1 hG ΩD V J
    let P := retainedFluctuationProjection hG ΩD V J
    let C := retainedFluctuationCovariance hG ΩD V J
    R ∘ₗ Ds ∘ₗ F ∘ₗ D ∘ₗ R = R →
    Q ∘ₗ F ∘ₗ D ∘ₗ R = 0 →
    R ∘ₗ Ds ∘ₗ H = 0 →
    Q ∘ₗ P = 0 ∧ R ∘ₗ Ds ∘ₗ P = 0 ∧ P ∘ₗ P = P ∧
    (∀ A : Forms, P₁ A = A → Q A = 0 → R (Ds A) = 0 → P A = A) ∧ C = P ∘ₗ F := by
  intro P₁ R Q D Ds F H P C hGauge hQGauge hRLayer
  have hP₁ (A : Forms) : P₁ (P₁ A) = P₁ A := piF1_idem hG (S.ef ⁻¹' ΩD) A
  have hF (A : Forms) : P₁ (F A) = F A :=
    P_cinv (P := P₁) (T := dirichletG1Operator hG ΩD V J) hP₁ A
  have hH (ν : LayerFields) : P₁ (H ν) = H ν := hF _
  have hQ (A : Forms) : Q (P₁ A) = Q A := by
    let L := retainedLayerExtendL ΩD ∘ₗ piFun hG (retainedLayerBonds S ΩD) ∘ₗ retainedLayerRestrictL ΩD
    change L (rawQ[V] (P₁ (P₁ A))) = L (rawQ[V] (P₁ A))
    rw [hP₁]
  have hDs (A : Forms) : Ds (P₁ A) = Ds A := by
    let T := piF0 hG (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V
    change T (P₁ (P₁ A)) = T (P₁ A)
    rw [hP₁]
  have hQH (A : Forms) : Q (H (Q A)) = Q A :=
    LinearMap.congr_fun (retainedFluctuation_QH1Q hG ΩD V J hLayer) A
  have hQFD (A : Form0 N (SequenceAverages.N0 S)) : Q (F (D (R A))) = 0 :=
    LinearMap.congr_fun hQGauge A
  have hRDFD (A : Form0 N (SequenceAverages.N0 S)) : R (Ds (F (D (R A)))) = R A :=
    LinearMap.congr_fun hGauge A
  have hRDH (ν : LayerFields) : R (Ds (H ν)) = 0 := LinearMap.congr_fun hRLayer ν
  exact fluctuation_projection_on_support P₁ F R D Ds Q H hP₁ hF hH hQ hDs hQH hQFD hRDFD hRDH

end

end CoreLean.WalkLocal
