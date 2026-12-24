module

public import CoreLean.RetainedTripleGradientResponse

@[expose] public section

/-! The physical gradient depends only on the support restriction of the correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

private theorem triple_compress_transpose_congr (hG : G.LieInput) (ΩD : Set Torus)
    (d₁ d₂ : Forms →ₗ[ℂ] Rows[ΩD]) (hEq : ∀ B : Space[hG,ΩD], d₁ B.val = d₂ B.val)
    (ν : Rows[ΩD]) :
    retainedTripleCompress hG ΩD (retainedConstraintTranspose ΩD d₁ ν) =
      retainedTripleCompress hG ΩD (retainedConstraintTranspose ΩD d₂ ν) := by
  let P := retainedTripleCompress hG ΩD
  let π := piF1 hG (S.ef ⁻¹' ΩD)
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let Q := wpair (N := N) (fun c : retainedLayerBonds S ΩD => c.val.ac^4)
  let T₁ := retainedConstraintTranspose ΩD d₁ ν
  let T₂ := retainedConstraintTranspose ΩD d₂ ν
  apply Subtype.ext
  change π T₁ = π T₂
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  change B (π T₁ - π T₂) A = 0
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  have hP (W : Forms) : B (π W) A = B W (π A) :=
    CriticalSequence.piF1_symm hG _ _ _ _
  rw [hP,hP]
  change B (transpose B Q _ d₁ ν) (P A).val = B (transpose B Q _ d₂ ν) (P A).val
  rw [transpose_spec,transpose_spec,hEq]

omit [NeZero N] in
private theorem triple_supported_fderiv_congr (hG : G.LieInput) (ΩD : Set Torus)
    (D₁ D₂ : Forms → Rows[ΩD]) (A : Space[hG,ΩD])
    (h₁ : AnalyticAt ℂ D₁ A.val) (h₂ : AnalyticAt ℂ D₂ A.val)
    (hEq : ∀ B : Space[hG,ΩD], D₁ B.val = D₂ B.val) (B : Space[hG,ΩD]) :
    fderiv ℂ D₁ A.val B.val = fderiv ℂ D₂ A.val B.val := by
  let L := (Space[hG,ΩD]).subtypeL
  have h₁' := h₁.differentiableAt.hasFDerivAt.comp A L.hasFDerivAt
  have h₂' := h₂.differentiableAt.hasFDerivAt.comp A L.hasFDerivAt
  have hEq' : (fun X => D₁ (L X)) =ᶠ[𝓝 A] fun X => D₂ (L X) := Eventually.of_forall hEq
  have he := h₁'.unique (h₂'.congr_of_eventuallyEq hEq')
  exact congrArg (fun F : Space[hG,ΩD] →L[ℂ] Rows[ΩD] => F B) he

/-- An ambient correction and its extension from the supported space
have the same physical trace gradient. -/
theorem retainedTriple_gradient_supported_congr (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (D₁ D₂ : Forms → Rows[ΩD]) (A : Space[hG,ΩD])
    (h₁ : AnalyticAt ℂ D₁ A.val) (h₂ : AnalyticAt ℂ D₂ A.val)
    (hEq : ∀ B : Space[hG,ΩD], D₁ B.val = D₂ B.val) :
    retainedTripleGradient hG ΩD V J op D₁ A = retainedTripleGradient hG ΩD V J op D₂ A := by
  let P := retainedTripleCompress hG ΩD
  let H := retainedTripleLift hG ΩD op
  let Ht := retainedDivergenceLiftTranspose ΩD H
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let T := A.val - H (D₁ A.val)
  let Y := N0 (aC S) hG V T
  let Q (X : Forms) := retainedConstraintQuadratic ΩD V X X
  let μ₁ := Ht (Y + Δ T)
  let μ₂ := Ht J
  let u₁ := retainedConstraintTranspose ΩD (fderiv ℂ D₁ A.val).toLinearMap μ₁
  let u₂ := retainedConstraintTranspose ΩD (fderiv ℂ D₂ A.val).toLinearMap μ₁
  let v₁ := retainedConstraintTranspose ΩD (fderiv ℂ (fun X => D₁ X - Q X) A.val).toLinearMap μ₂
  let v₂ := retainedConstraintTranspose ΩD (fderiv ℂ (fun X => D₂ X - Q X) A.val).toLinearMap μ₂
  have hd := triple_supported_fderiv_congr hG ΩD D₁ D₂ A h₁ h₂ hEq
  have hQ : AnalyticAt ℂ Q A.val :=
    ((retainedConstraintQuadraticL ΩD V).analyticAt_bilinear (A.val,A.val)).comp_of_eq
      (analyticAt_id.prod analyticAt_id) rfl
  have hQeq (B : Space[hG,ΩD]) : D₁ B.val - Q B.val = D₂ B.val - Q B.val :=
    congrArg (fun Z => Z - Q B.val) (hEq B)
  have hc := triple_supported_fderiv_congr hG ΩD _ _ A (h₁.sub hQ) (h₂.sub hQ) hQeq
  have hu : P u₁ = P u₂ := triple_compress_transpose_congr hG ΩD _ _ hd μ₁
  have hv : P v₁ = P v₂ := triple_compress_transpose_congr hG ΩD _ _ hc μ₂
  have he₁ := retainedTripleGradient_formula hG ΩD V hV J op D₁ A h₁
  have he₂ := retainedTripleGradient_formula hG ΩD V hV J op D₂ A h₂
  change retainedTripleGradient hG ΩD V J op D₁ A = P (Y - Δ (H (D₁ A.val)) - u₁ - v₁) at he₁
  dsimp only [retainedPotentialGradientExpressionForLift] at he₂
  rw [← hEq A] at he₂
  change retainedTripleGradient hG ΩD V J op D₂ A = P (Y - Δ (H (D₁ A.val)) - u₂ - v₂) at he₂
  rw [he₁,he₂]
  simp only [map_sub,hu,hv]

end

end CoreLean.WalkLocal
