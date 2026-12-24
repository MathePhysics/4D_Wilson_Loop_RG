module

public import CoreLean.RetainedTripleSetGradientBounds
public import CoreLean.RetainedTripleGradientJoint

@[expose] public section

/-! Estimates for the moving cubic gradient in the supported triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)

/-- The compressed cubic derivative and the weighted Hessian moment control
the moving argument of the first layer transpose. -/
theorem retainedTripleSet_gradient_cubic_tangent (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z]) (A B' : Space[hG,Z])
    (hD : AnalyticAt ℂ D A.val)
    {β B θ σ δ εp α₁ c₆ Csum : ℝ} {trivial : Prop}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/8)
    (hεp : 0 ≤ εp) (hα₀ : 0 ≤ α₁) (hα : α₁ ≤ 1/32)
    (hc₆ : 0 ≤ c₆) (hc₆s : c₆ ≤ min (1/512) (48*Real.sqrt N)⁻¹)
    (hSmall : Real.sqrt N*εp+10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hRM : 8*(S.L : ℝ)^2 ≤ RM) (hRM₁ : 1 ≤ S.R*S.L^S.mM) (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ-σ)*dB S y c))) ≤ Csum)
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate σ w) :
    let H := retainedTripleSetLift hG Z op
    let Ht := retainedTripleSetLiftTranspose hG Z op
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let T (Q : Space[hG,Z]) := Q - op.H (piFun hG (retainedTripleSetRows Z) (D Q.val))
    let X := B' - op.H (piFun hG (retainedTripleSetRows Z) (fderiv ℂ D A.val B'.val))
    let Y (Q : Space[hG,Z]) := N0 (aC S) hG (retainedTripleSetContinuation Z V) (T Q).val
    let Y' := fderiv ℂ Y A B'
    let C₀ := 4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(512*N)*(S.L : ℝ)^4)
    let E := Real.exp (σ*(4+3*(S.L : ℝ)))
    let CN := 4*Real.sqrt N*C₀*E
    let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
    let CΔ := (N : ℝ)*(B*Real.sqrt N)*Csum*
      (64+4*(252*(N : ℝ)*Real.sqrt N*S.L*c₆*retainedAverageWeightLoss S δ))
    let n := landauFieldNorm V (fun _ => 1) (T A).val
    let m := landauFieldNorm V w X.val
    4*n ≤ 1/(48*Real.sqrt N)/(2*S.L) →
    AnalyticAt ℂ Y A ∧ landauValueNorm w (-3) (piF1 hG (S.ef ⁻¹' Z) Y') ≤ CN*n*m ∧
      retainedTripleSetLayerOrderThreeNorm Z w (Ht (Y'+Δ X.val)) ≤ BT*(CN*n*m)+CΔ*m := by
  intro H Ht Δ T X Y Y' C₀ E CN BT CΔ n m hA
  let W := Space[hG,Z]
  let P := piF1 hG (S.ef ⁻¹' Z)
  let PL : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap P
  let L : W →L[ℂ] Forms := W.subtypeL
  let H₀ : Rows[Z] →L[ℂ] W := (op.H.comp (piFun hG (retainedTripleSetRows Z))).toContinuousLinearMap
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℂ W - H₀.comp ((fderiv ℂ D A.val).comp L)) A :=
    (hasFDerivAt_id A).sub (H₀.comp_hasFDerivAt (hD.differentiableAt.hasFDerivAt.comp A L.hasFDerivAt))
  have hT' : AnalyticAt ℂ T A := analyticAt_id.sub
    ((H₀.analyticAt _).comp (hD.comp (f := L) (L.analyticAt A)))
  have hTval : AnalyticAt ℂ (fun Q => (T Q).val) A := (L.analyticAt _).comp (f := T) hT'
  have hV := (retainedTripleSetContinuation_transport hCarrier Z V hα hBg).1
  have hY : AnalyticAt ℂ Y A := retainedTriple_N0_analyticAt hG
    (fun _ _ => analyticAt_const) hTval (Filter.Eventually.of_forall fun Q =>
      ⟨hV,retainedTripleFineSpace_mem_lie hG Z (T Q)⟩)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hSmall₀ : Real.sqrt N*εp+10*α₁ ≤ c₆/(S.L : ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_right hL₂ hα₀
    nlinarith only [h,hSmall]
  have hSmall₁ := hSmall₀.trans ((div_le_self hc₆ hL₂).trans (hc₆s.trans (min_le_left _ _)))
  have hp₁ : Real.sqrt N*εp ≤ 1/512 := by nlinarith only [hSmall₁,hα₀]
  have hp₂ : α₁ ≤ 1/512 := by nlinarith only [hSmall₁,mul_nonneg (Real.sqrt_nonneg N) hεp]
  have hp₃ : (S.L : ℝ)^2*(Real.sqrt N*εp+10*α₁) ≤ 1/(48*Real.sqrt N) := by
    have he := mul_le_mul_of_nonneg_left hSmall₀ (sq_nonneg (S.L : ℝ))
    have hL' : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    have hCancel : (S.L : ℝ)^2*(c₆/(S.L : ℝ)^2) = c₆ := by field_simp [hL']
    rw [hCancel] at he
    exact he.trans ((hc₆s.trans (min_le_right _ _)).trans_eq (one_div _).symm)
  let G (U : W) := P (N0 (aC S) hG V U.val)
  have hGerm : (G ∘ T) = fun Q => P (Y Q) := by
    funext Q
    exact (congrArg Subtype.val (retainedTripleSetContinuation_cubic_source hG Z V (T Q).val)).symm
  have hg := retainedTripleSet_cubic_derivative_bound hG hCarrier Z V hBg hεp hα₀ hp₁ hp₂ hp₃ hRM₁
    (T A) X hA w hσ hw
  have hComp : HasFDerivAt (G ∘ T) ((fderiv ℂ G (T A)).comp
      (ContinuousLinearMap.id ℂ W - H₀.comp ((fderiv ℂ D A.val).comp L))) A :=
    hg.1.differentiableAt.hasFDerivAt.comp A hT
  have hP : HasFDerivAt (G ∘ T) (PL.comp (fderiv ℂ Y A)) A := by
    rw [hGerm]
    exact PL.comp_hasFDerivAt hY.differentiableAt.hasFDerivAt
  have hDer : P Y' = fderiv ℂ G (T A) X :=
    congrArg (fun f : W →L[ℂ] Forms => f B') (hP.fderiv.symm.trans hComp.fderiv)
  refine ⟨hY,?_,?_⟩
  · rw [hDer]
    exact hg.2
  have hN : landauValueNorm w (-3) (P Y') ≤ CN*n*m := by rw [hDer]; exact hg.2
  have hn : 0 ≤ n := landauFieldNorm_nonneg V (fun _ => 1) (fun _ => zero_le_one) (T A).val
  have hm : 0 ≤ m := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) X.val
  have hCN : 0 ≤ CN := by dsimp only [CN,C₀,E]; positivity
  have hMoment := retainedTripleSet_value_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum
    (mul_nonneg (mul_nonneg hCN hn) hm) hOp hSum w hw (P Y')
    ((retainedTripleSet_value_le (retainedTripleSetEnlargement Z) w hw.1 (-3) (P Y')).trans hN)
  have hLoc : Ht (P Y') = Ht Y' := retainedTripleSetLiftTranspose_compress_congr hG Z op
    (Subtype.ext (piF1_idem hG (S.ef ⁻¹' Z) Y'))
  rw [hLoc] at hMoment
  have hHess := retainedTripleSet_hessian_transpose_bound hG hCarrier Z V op hBg hεp hα₀ hα hc₆
    (hc₆s.trans (min_le_left _ _)) hSmall hRM hRM₁ hB hθ hσ hσδ hCsum hOp hSum w hw X
  have hNorm (μ : Rows[Z]) := retainedTripleSetLayerOrderThreeNorm_eq Z w (fun y => (hw.1 y).le) μ
  rw [map_add,hNorm]
  exact (retainedTripleLayerOrderThreeNormOn_add_le (retainedTripleSetRows Z) w _ _).trans
    (add_le_add ((hNorm _).symm.trans_le hMoment) ((hNorm _).symm.trans_le hHess))

end

end CoreLean.WalkLocal

