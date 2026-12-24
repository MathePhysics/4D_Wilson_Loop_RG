module

public import CoreLean.RetainedTripleSetGradientSource
public import CoreLean.RetainedTripleGradientJoint

@[expose] public section

/-! Joint analytic dependence using only the local pair data. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SFBounds SFAnalytic BlockFormDirichlet MultiscaleAverages Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z

/-- The supported trace gradient is the same for the continued and
original pair, using the same nonlinear correction. -/
theorem retainedTripleSetContinuation_gradient (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (s : Source) (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z]) (A : Space[hG,Z])
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hD : AnalyticAt ℂ D A.val) :
    retainedTripleSetGradient hG Z (retainedTripleSetContinuation Z V)
      (retainedTripleSource (retainedTripleSetContinuation Z V) s) op D A =
      retainedTripleSetGradient hG Z V (retainedTripleSource V s) op D A :=
  retainedTripleSet_gradient_congr_of_potential hG _ V _ _ op A D D
    (Eventually.of_forall fun B => retainedTripleSet_potential_congr_of_parts hG _ V
      (fun A B => (retainedTripleSetContinuation_averages Z V hn hRM A).2 B)
      (retainedTripleSetContinuation_cubic hG Z V)
      (retainedTripleSetContinuation_hessian hG Z V) _ _
      (retainedTripleSetContinuation_current hG Z V s) op B D D rfl) hD hD

/-- The physical trace source is unchanged, including its curl and the
projection of its value, by the same continuation. -/
theorem retainedTripleSetContinuation_gradient_source (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (s : Source) (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z]) (A : Space[hG,Z])
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) (hRM : 2*S.L ≤ S.R*S.L^S.mM) :
    retainedTripleSetGradientSource hG Z (retainedTripleSetContinuation Z V)
      (retainedTripleSource (retainedTripleSetContinuation Z V) s) op D A.val =
      retainedTripleSetGradientSource hG Z V (retainedTripleSource V s) op D A.val := by
  let W := retainedTripleSetContinuation Z V
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let T := A-op.H (piFun hG (retainedTripleSetRows Z) (D A.val))
  let X := op.H (piFun hG (retainedTripleSetRows Z) (D A.val))
  let Y (U : Cfg) := N0 (aC S) hG U T.val
  let Δ (U : Cfg) := hessLin (aC S) hG (aC_ne S) U
  let C₂ (U : Cfg) (B : Forms) := D B-retainedTripleSetQuadratic Z U B B
  let F (U : Cfg) := retainedTripleHessianSources hG Z U X.val
  let L := retainedTripleSetConstraintTranspose Z (fderiv ℂ D A.val).toLinearMap
  let L₃ (U : Cfg) := retainedTripleSetConstraintTranspose Z (fderiv ℂ (C₂ U) A.val).toLinearMap
  let P := retainedTripleCompress hG Z
  let p := piF1 hG (S.ef ⁻¹' Z)
  have hf : F W = F V := retainedTripleSetContinuation_hessian_sources hG Z V X
  have hy : P (Y W) = P (Y V) := retainedTripleSetContinuation_cubic_source hG Z V T.val
  have hΔ : P (Δ W T.val) = P (Δ V T.val) := retainedTripleSetContinuation_hessian hG Z V T.val
  have hJ : Ht (retainedTripleSource W s) = Ht (retainedTripleSource V s) :=
    retainedTripleSetLiftTranspose_compress_congr hG Z op (retainedTripleSetContinuation_current hG Z V s)
  have hM : Ht (Y W+Δ W T.val) = Ht (Y V+Δ V T.val) := by
    apply retainedTripleSetLiftTranspose_compress_congr hG Z op
    rw [map_add,map_add,hy,hΔ]
  have hC : C₂ W = C₂ V := by
    funext B
    exact congrArg (fun K => D B-K) ((retainedTripleSetContinuation_averages Z V hn hRM B).2 B)
  have hL : L₃ W = L₃ V := congrArg (fun C => retainedTripleSetConstraintTranspose Z (fderiv ℂ C A.val).toLinearMap) hC
  change (-(F W).1,-(F W).2.1,p (Y W-(F W).2.2-L (Ht (Y W+Δ W T.val))-L₃ W (Ht (retainedTripleSource W s)))) =
    (-(F V).1,-(F V).2.1,p (Y V-(F V).2.2-L (Ht (Y V+Δ V T.val))-L₃ V (Ht (retainedTripleSource V s))))
  rw [hf,hM,hJ,hL,map_sub,map_sub,map_sub,map_sub,map_sub,map_sub]
  have hpy : p (Y W) = p (Y V) := congrArg Subtype.val hy
  rw [hpy]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The analyticity of the selected trace transpose follows from that of
the lift and the fixed physical pairings. -/
theorem retainedTripleSetLiftTranspose_analyticAt (hG : G.LieInput) (Z : Set Torus)
    (op : E → RetainedTripleSetOperators hG Z) (q₀ : E)
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀) :
    AnalyticAt ℂ (fun q => (retainedTripleSetLiftTranspose hG Z (op q)).toContinuousLinearMap) q₀ := by
  let Q := wpair (N := N) (fun c : retainedTripleSetRows Z => (c.val.ac : ℂ)^4)
  have hQ : Q.Nondegenerate := by
    simpa only [Q,Complex.ofReal_pow] using
      (wpair_nondegenerate (N := N) (fun c : retainedTripleSetRows Z => c.val.ac^4)
        fun c => pow_pos c.val.ac_pos 4)
  let T := retainedTraceTransposeCLM (X := Rows[Z]) (Y := Forms) Q (pairForm1 (aC S)) hQ
  have hLift : AnalyticAt ℂ (fun q => (retainedTripleSetLift hG Z (op q)).toContinuousLinearMap) q₀ := by
    apply triple_linear_family_analyticAt
    intro ν
    exact ((Space[hG,Z]).subtypeL.analyticAt _).comp (hH (piFun hG (retainedTripleSetRows Z) ν))
  exact (T.analyticAt _).comp (f := fun q => (retainedTripleSetLift hG Z (op q)).toContinuousLinearMap) hLift

/-- The actual regional source has a joint analytic germ, as does
the physical representation of the compressed gradient by that source. -/
theorem retainedTripleSet_gradient_source_joint (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z Y : Set Torus) (V : E → Cfg) (s : E → Source) (op : E → RetainedTripleSetOperators hG Z)
    (D : E × Forms → Rows[Z]) (q₀ : E) (A : Space[hG,Z])
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hY : ∀ y ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube y ⊆ Y)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (hs : AnalyticAt ℂ s q₀) (hD : AnalyticAt ℂ D (q₀,A.val))
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hQ : ∀ X W : Forms, AnalyticAt ℂ (fun q => retainedTripleSetQuadratic Z (V q) X W) q₀)
    {εp α₁ : ℝ} {trivial : Prop} (hα : α₁ ≤ 1/32)
    (hBg : ∀ᶠ q in 𝓝 q₀, RetainedTripleSetBackground (G := G) Z (V q) εp α₁ trivial) :
    let J (q : E) := retainedTripleSource (V q) (s q)
    let g (z : E × Space[hG,Z]) := retainedTripleSetGradientSource hG Z (V z.1) (J z.1)
      (op z.1) (fun X => D (z.1,X)) z.2.val
    let Grad (z : E × Space[hG,Z]) := retainedTripleSetGradient hG Z (V z.1) (J z.1)
      (op z.1) (fun X => D (z.1,X)) z.2
    AnalyticAt ℂ g (q₀,A) ∧ AnalyticAt ℂ Grad (q₀,A) ∧
    ∀ᶠ z in 𝓝 (q₀,A), RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) (g z) ∧
      retainedTripleCompress hG Z (retainedTripleSource (V z.1) (g z)) = Grad z := by
  intro J g F
  let W (q : E) := retainedTripleSetContinuation Z (V q)
  let J' (q : E) := retainedTripleSource (W q) (s q)
  let H (q : E) := retainedTripleSetLift hG Z (op q)
  let Ht (q : E) := retainedTripleSetLiftTranspose hG Z (op q)
  let Q (q : E) := retainedTripleSetQuadraticL Z (W q)
  let Dq (q : E) (X : Forms) := D (q,X)
  let g' (z : E × Space[hG,Z]) := retainedTripleSetGradientSource hG Z (W z.1) (J' z.1) (op z.1) (Dq z.1) z.2.val
  have hW := retainedTripleSetContinuation_analyticAt Z Y V q₀ hY hV
  have hWc : ∀ᶠ q in 𝓝 q₀, ∀ i x, W q i x ∈ G.complexified :=
    hBg.mono fun q hq => (retainedTripleSetContinuation_transport hCarrier Z (V q) hα hq).1
  have hJ' : AnalyticAt ℂ J' q₀ := retainedTripleSource_analyticAt hW hs
  have hLift : AnalyticAt ℂ (fun q => (H q).toContinuousLinearMap) q₀ := by
    apply triple_linear_family_analyticAt
    intro ν
    exact ((Space[hG,Z]).subtypeL.analyticAt _).comp (hH (piFun hG (retainedTripleSetRows Z) ν))
  have hHt := retainedTripleSetLiftTranspose_analyticAt hG Z op q₀ hH
  have hHLie (q : E) (ν : Rows[Z]) : H q ν ∈ lieForms hG :=
    retainedTripleFineSpace_mem_lie hG Z ((op q).H (piFun hG (retainedTripleSetRows Z) ν))
  have hQ' (B C : Forms) : AnalyticAt ℂ (fun q => Q q B C) q₀ :=
    (hQ B C).congr (Eventually.of_forall fun q => ((retainedTripleSetContinuation_averages Z (V q) hn hRM B).2 C).symm)
  have hSrc : AnalyticAt ℂ g' (q₀,A) :=
    retainedTriple_gradient_source_jointOn hG Z (retainedTripleSetRows Z) H Ht Q D A
      hW hJ' hD hLift hHt hHLie hQ' hWc
  have hSame (z : E × Space[hG,Z]) : g' z = g z :=
    retainedTripleSetContinuation_gradient_source hG Z (V z.1) (s z.1) (op z.1) (Dq z.1) z.2 hn hRM
  have hGerm : ∀ᶠ z : E × Space[hG,Z] in 𝓝 (q₀,A),
      RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) (g' z) ∧
      retainedTripleCompress hG Z (retainedTripleSource (W z.1) (g' z)) = F z := by
    have h₁ : Tendsto (Prod.fst : E × Space[hG,Z] → E) (𝓝 (q₀,A)) (𝓝 q₀) := continuous_fst.continuousAt
    let coord (z : E × Space[hG,Z]) := (z.1,z.2.val)
    have hCoord : Tendsto coord (𝓝 (q₀,A)) (𝓝 (q₀,A.val)) :=
      (continuous_fst.prodMk ((Space[hG,Z]).subtypeL.continuous.comp continuous_snd)).continuousAt
    filter_upwards [h₁.eventually hBg,h₁.eventually hWc,hCoord.eventually hD.eventually_analyticAt] with z hBz hWz hDz
    have hD'z : AnalyticAt ℂ (Dq z.1) z.2.val :=
      hDz.comp (f := fun X : Forms => (z.1,X)) (analyticAt_const.prod analyticAt_id)
    obtain ⟨hLie,hEq⟩ := retainedTripleSet_gradient_source_spec hG hCarrier Z (W z.1) hWz (J' z.1) (op z.1)
      (Dq z.1) z.2 hD'z (retainedTripleSetContinuation_background Z (V z.1) hBz)
    exact ⟨hLie,hEq.trans (retainedTripleSetContinuation_gradient hG Z (V z.1) (s z.1) (op z.1)
      (Dq z.1) z.2 hn hRM hD'z)⟩
  have hg : AnalyticAt ℂ g (q₀,A) := hSrc.congr (Eventually.of_forall hSame)
  have hW' (i : Fin 4) (x : Fine) :
      AnalyticAt ℂ (fun z : E × Space[hG,Z] => (W z.1 i x : Mat)) (q₀,A) :=
    (hW i x).comp_of_eq analyticAt_fst rfl
  let P := (retainedTripleCompress hG Z).toContinuousLinearMap
  let K (z : E × Space[hG,Z]) := retainedTripleSource (W z.1) (g' z)
  have hK : AnalyticAt ℂ K (q₀,A) := retainedTripleSource_analyticAt hW' hSrc
  have hF : AnalyticAt ℂ F (q₀,A) := ((P.analyticAt _).comp (f := K) hK).congr
    (hGerm.mono fun _ h => h.2)
  refine ⟨hg,hF,?_⟩
  filter_upwards [hGerm] with z hz
  have hl := retainedTripleSetContinuation_current hG Z (V z.1) (g' z)
  change P (retainedTripleSource (W z.1) (g' z)) = P (retainedTripleSource (V z.1) (g' z)) at hl
  rw [← hSame z]
  exact ⟨hz.1,hl.symm.trans hz.2⟩

/-- Joint holomorphy of the physical quadratic forcing uses the same
selected trace pairing and the same continued current. -/
theorem retainedTripleSet_quadratic_operator_analyticAt (hG : G.LieInput)
    (Z Y : Set Torus) (V : E → Cfg) (s : E → Source) (op : E → RetainedTripleSetOperators hG Z)
    (q₀ : E) (A : E → Forms)
    (hY : ∀ y ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube y ⊆ Y)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (hs : AnalyticAt ℂ s q₀) (hA : AnalyticAt ℂ A q₀)
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hQ : ∀ U W : Forms, AnalyticAt ℂ (fun q => retainedTripleSetQuadratic Z (V q) U W) q₀)
    (hSym : ∀ᶠ q in 𝓝 q₀, ∀ U W : Forms,
      retainedTripleSetQuadratic Z (V q) U W = retainedTripleSetQuadratic Z (V q) W U) :
    AnalyticAt ℂ (fun q => retainedTripleSetQuadraticOperator hG Z (V q) (retainedTripleSource (V q) (s q))
      (op q) (A q)) q₀ := by
  let Ht (q : E) := retainedTripleSetLiftTranspose hG Z (op q)
  let W (q : E) := retainedTripleSetContinuation Z (V q)
  let Q (q : E) := retainedTripleSetQuadraticL Z (V q)
  let M (q : E) := Ht q (retainedTripleSource (W q) (s q))
  have hHt := retainedTripleSetLiftTranspose_analyticAt hG Z op q₀ hH
  have hμ : AnalyticAt ℂ M q₀ :=
    clm_apply_analyticAt hHt (retainedTripleSource_analyticAt (retainedTripleSetContinuation_analyticAt Z Y V q₀ hY hV) hs)
  have hP (B : Forms) : AnalyticAt ℂ (fun q => Q q (A q) B) q₀ := by
    let L (q : E) := ((ContinuousLinearMap.apply ℂ Rows[Z] B).comp (Q q)).toLinearMap
    exact analyticAt_linearMap_apply (T := L) (fun U => hQ U B) hA
  have hL := triple_linear_family_analyticAt (F := fun q => (Q q (A q)).toLinearMap) hP
  have h₂ : AnalyticAt ℂ (fun q => (2 : ℂ) • Q q (A q)) q₀ := hL.fun_const_smul
  let L := retainedTripleTransposeOnCLM (N := N) (retainedTripleSetRows Z)
  refine (clm_apply_analyticAt ((L.analyticAt _).comp h₂) hμ).congr ?_
  filter_upwards [hSym] with q hq
  have hJ : M q = Ht q (retainedTripleSource (V q) (s q)) :=
    retainedTripleSetLiftTranspose_compress_congr hG Z (op q)
      (retainedTripleSetContinuation_current hG Z (V q) (s q))
  change L ((2 : ℂ) • Q q (A q)) (M q) =
    retainedTripleSetQuadraticOperator hG Z (V q) (retainedTripleSource (V q) (s q)) (op q) (A q)
  rw [hJ]
  exact (retainedTripleSetQuadraticOperator_apply hG Z (V q) _ (op q) hq (A q)).symm

end

end CoreLean.WalkLocal

