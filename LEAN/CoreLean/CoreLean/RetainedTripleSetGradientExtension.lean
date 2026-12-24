module

public import CoreLean.RetainedTripleSetGradientSource

@[expose] public section

/-! Independence of the ambient extension of the supported correction. -/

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

private theorem tripleSet_transpose_compress_congr (hG : G.LieInput) (Z : Set Torus)
    (L L' : Forms →ₗ[ℂ] Rows[Z]) (hL : ∀ A : Space[hG,Z], L A.val = L' A.val) (μ : Rows[Z]) :
    piF1 hG (S.ef ⁻¹' Z) (retainedTripleSetConstraintTranspose Z L μ) =
      piF1 hG (S.ef ⁻¹' Z) (retainedTripleSetConstraintTranspose Z L' μ) := by
  let P := piF1 hG (S.ef ⁻¹' Z)
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let W := wpair (N := N) (fun c : retainedTripleSetRows Z => c.val.ac^4)
  let T := retainedTripleSetConstraintTranspose Z L μ
  let T' := retainedTripleSetConstraintTranspose Z L' μ
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro U
  change B (P T-P T') U = 0
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z),
    CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z)]
  have he : L (P U) = L' (P U) := hL (retainedTripleCompress hG Z U)
  calc
    B T (P U) = W μ (L (P U)) := transpose_spec _ _ _ _ _ _
    _ = W μ (L' (P U)) := congrArg (W μ) he
    _ = B T' (P U) := (transpose_spec _ _ _ _ _ _).symm

private theorem tripleSet_derivative_on_support (hG : G.LieInput) (Z : Set Torus)
    {D D' : Forms → Rows[Z]} (A B : Space[hG,Z])
    (hD : AnalyticAt ℂ D A.val) (hD' : AnalyticAt ℂ D' A.val)
    (hEq : ∀ᶠ X : Space[hG,Z] in 𝓝 A, D X.val = D' X.val) :
    fderiv ℂ D A.val B.val = fderiv ℂ D' A.val B.val := by
  let K := (Space[hG,Z]).subtypeL
  have hd : HasFDerivAt (fun X : Space[hG,Z] => D X.val) ((fderiv ℂ D A.val).comp K) A :=
    hD.differentiableAt.hasFDerivAt.comp A K.hasFDerivAt
  have hd' : HasFDerivAt (fun X : Space[hG,Z] => D' X.val) ((fderiv ℂ D' A.val).comp K) A :=
    hD'.differentiableAt.hasFDerivAt.comp A K.hasFDerivAt
  exact congrArg (fun L : Space[hG,Z] →L[ℂ] Rows[Z] => L B)
    (hd.unique (hd'.congr_of_eventuallyEq hEq))

/-- The regional source of the gradient depends only on the germ of
the correction on the supported fine subspace. -/
theorem retainedTripleSet_gradient_source_extension (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (D D' : Forms → Rows[Z]) (A : Space[hG,Z])
    (hD : AnalyticAt ℂ D A.val) (hD' : AnalyticAt ℂ D' A.val)
    (hEq : ∀ᶠ X : Space[hG,Z] in 𝓝 A, D X.val = D' X.val) :
    retainedTripleSetGradientSource hG Z V J op D A.val =
      retainedTripleSetGradientSource hG Z V J op D' A.val := by
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let P := piF1 hG (S.ef ⁻¹' Z)
  let T := A.val-H (D A.val)
  let F := retainedTripleHessianSources hG Z V (H (D A.val))
  let Y := N0 (aC S) hG V T
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let μ := Ht (Y+Δ T)
  let d := (fderiv ℂ D A.val).toLinearMap
  let d' := (fderiv ℂ D' A.val).toLinearMap
  let C := fun X => D X-retainedTripleSetQuadratic Z V X X
  let C' := fun X => D' X-retainedTripleSetQuadratic Z V X X
  let c := (fderiv ℂ C A.val).toLinearMap
  let c' := (fderiv ℂ C' A.val).toLinearMap
  have h₀ := hEq.self_of_nhds
  have hd (W : Space[hG,Z]) : d W.val = d' W.val :=
    tripleSet_derivative_on_support hG Z A W hD hD' hEq
  have hQ : AnalyticAt ℂ (fun X => retainedTripleSetQuadratic Z V X X) A.val :=
    ((retainedTripleSetQuadraticL Z V).analyticAt_bilinear (A.val,A.val)).comp_of_eq
      (analyticAt_id.prod analyticAt_id) rfl
  have hc (W : Space[hG,Z]) : c W.val = c' W.val :=
    tripleSet_derivative_on_support hG Z A W (hD.sub hQ) (hD'.sub hQ)
      (hEq.mono fun W h => congrArg (fun r => r-retainedTripleSetQuadratic Z V W.val W.val) h)
  have h₁ := tripleSet_transpose_compress_congr hG Z d d' hd μ
  have h₂ := tripleSet_transpose_compress_congr hG Z c c' hc (Ht J)
  change P (retainedTripleSetConstraintTranspose Z d μ) = P (retainedTripleSetConstraintTranspose Z d' μ) at h₁
  change P (retainedTripleSetConstraintTranspose Z c (Ht J)) = P (retainedTripleSetConstraintTranspose Z c' (Ht J)) at h₂
  unfold retainedTripleSetGradientSource
  dsimp only
  rw [← h₀]
  change (-F.1,-F.2.1,P (Y-F.2.2-retainedTripleSetConstraintTranspose Z d μ-retainedTripleSetConstraintTranspose Z c (Ht J))) =
    (-F.1,-F.2.1,P (Y-F.2.2-retainedTripleSetConstraintTranspose Z d' μ-retainedTripleSetConstraintTranspose Z c' (Ht J)))
  simp only [map_sub,h₁,h₂]

/-- The supported gradient also depends only on the correction restricted
to the supported fine subspace. -/
theorem retainedTripleSet_gradient_extension (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (D D' : Forms → Rows[Z]) (A : Space[hG,Z])
    (hD : AnalyticAt ℂ D A.val) (hD' : AnalyticAt ℂ D' A.val)
    (hEq : ∀ᶠ X : Space[hG,Z] in 𝓝 A, D X.val = D' X.val) :
    retainedTripleSetGradient hG Z V J op D A = retainedTripleSetGradient hG Z V J op D' A :=
  retainedTripleSet_gradient_congr_of_potential hG V V J J op A D D'
    (hEq.mono fun W h => retainedTripleSet_potential_congr_of_parts hG V V (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) J J rfl op W D D' h) hD hD'

/-- The ambient correction and its physical extension agree on all
tangent derivatives of the supported fine space. -/
theorem retainedTripleSet_projected_correction (hG : G.LieInput) (Z : Set Torus)
    {D : Forms → Rows[Z]} (A : Space[hG,Z]) (hD : AnalyticAt ℂ D A.val) :
    let D' (X : Forms) := D (retainedTripleCompress hG Z X).val
    AnalyticAt ℂ D' A.val ∧
    ∀ B : Space[hG,Z], fderiv ℂ D' A.val B.val = fderiv ℂ D A.val B.val := by
  intro D'
  let P := LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' Z))
  have hP : P A.val = A.val := congrArg Subtype.val (retainedTripleCompress_self hG Z A)
  have hAn : AnalyticAt ℂ D' A.val := by
    rw [← hP] at hD
    exact hD.comp (f := P) (P.analyticAt _)
  refine ⟨hAn,fun B => tripleSet_derivative_on_support hG Z A B hAn hD ?_⟩
  exact Eventually.of_forall fun X => congrArg (fun Q : Space[hG,Z] => D Q.val) (retainedTripleCompress_self hG Z X)

/-- The supported gradient germ is unchanged by applying the fixed
fine projection before the ambient analytic correction. -/
theorem retainedTripleSet_gradient_projected_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (Z : Set Torus) (V : E → Cfg) (J : E → Forms)
    (op : E → RetainedTripleSetOperators hG Z) (D : E × Forms → Rows[Z])
    (q₀ : E) (A : Space[hG,Z]) (hD : AnalyticAt ℂ D (q₀,A.val)) :
    ∀ᶠ z : E × Space[hG,Z] in 𝓝 (q₀,A),
      retainedTripleSetGradient hG Z (V z.1) (J z.1) (op z.1) (fun B => D (z.1,B)) z.2 =
      retainedTripleSetGradient hG Z (V z.1) (J z.1) (op z.1)
        (fun B => D (z.1,(retainedTripleCompress hG Z B).val)) z.2 := by
  let coord (z : E × Space[hG,Z]) := (z.1,z.2.val)
  have hCoord : Tendsto coord (𝓝 (q₀,A)) (𝓝 (q₀,A.val)) :=
    (continuous_fst.prodMk ((Space[hG,Z]).subtypeL.continuous.comp continuous_snd)).continuousAt
  filter_upwards [hCoord.eventually hD.eventually_analyticAt] with z hz
  have hD' : AnalyticAt ℂ (fun B => D (z.1,B)) z.2.val :=
    hz.comp (f := fun B : Forms => (z.1,B)) (analyticAt_const.prod analyticAt_id)
  have he (B : Space[hG,Z]) : D (z.1,B.val) = D (z.1,(retainedTripleCompress hG Z B.val).val) := by
    rw [retainedTripleCompress_self]
  exact retainedTripleSet_gradient_extension hG Z (V z.1) (J z.1) (op z.1) _ _ z.2 hD'
    (retainedTripleSet_projected_correction hG Z z.2 hD').1 (Eventually.of_forall he)

end

end CoreLean.WalkLocal

