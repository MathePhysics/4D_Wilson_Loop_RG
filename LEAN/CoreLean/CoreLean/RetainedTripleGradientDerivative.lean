module

public import CoreLean.RetainedTripleGradientBounds

@[expose] public section

/-! Differentiation of the retained layer traces in the triple gradient. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet ConcretePairing Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Source" => Tensors × Scalars × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

/-- Continuity of the trace transpose between the finite field spaces. -/
def retainedTraceTransposeCLM {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    (B : LinearMap.BilinForm ℂ X) (Q : LinearMap.BilinForm ℂ Y) (hB : B.Nondegenerate) :
    (X →L[ℂ] Y) →L[ℂ] (Y →L[ℂ] X) :=
  let T : (X →L[ℂ] Y) →ₗ[ℂ] (Y →L[ℂ] X) :=
    { toFun := fun f => (transpose B Q hB f.toLinearMap).toContinuousLinearMap
      map_add' := by
        intro f g
        apply ContinuousLinearMap.ext
        intro μ
        change transpose B Q hB (f.toLinearMap + g.toLinearMap) μ =
          transpose B Q hB f.toLinearMap μ + transpose B Q hB g.toLinearMap μ
        apply sub_eq_zero.1
        apply hB.1
        intro A
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_add, LinearMap.add_apply,
          transpose_spec, transpose_spec, transpose_spec, LinearMap.add_apply, map_add]
      map_smul' := by
        intro c f
        apply ContinuousLinearMap.ext
        intro μ
        change transpose B Q hB (c • f.toLinearMap) μ = c • transpose B Q hB f.toLinearMap μ
        apply sub_eq_zero.1
        apply hB.1
        intro A
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul, LinearMap.smul_apply,
          transpose_spec, transpose_spec, LinearMap.smul_apply, map_smul] }
  T.toContinuousLinearMap

/-- The trace transpose on an arbitrary selected set of layer rows. -/
def retainedTripleTransposeOnCLM (R : Set (LBond S)) [Fintype R] :
    (Forms →L[ℂ] (R → Mat)) →L[ℂ] ((R → Mat) →L[ℂ] Forms) :=
  retainedTraceTransposeCLM (pairForm1 (aC S)) (wpair fun c : R => c.val.ac^4)
    (pairForm1_nondegenerate (a0_pos S))

theorem retainedTripleTransposeOnCLM_apply (R : Set (LBond S)) [Fintype R]
    (f : Forms →L[ℂ] (R → Mat)) (μ : R → Mat) :
    retainedTripleTransposeOnCLM R f μ = retainedConstraintTransposeOn R f.toLinearMap μ := rfl
omit [NeZero N] in
/-- The trace transpose is a continuous linear function of the ambient
derivative between the finite fine and layer spaces. -/
def retainedTripleTransposeCLM (ΩD : Set Torus) :
    (Forms →L[ℂ] Rows[ΩD]) →L[ℂ] (Rows[ΩD] →L[ℂ] Forms) :=
  retainedTripleTransposeOnCLM (retainedLayerBonds S ΩD)

omit [NeZero N] in
theorem retainedTripleTransposeCLM_apply (ΩD : Set Torus) (f : Forms →L[ℂ] Rows[ΩD])
    (μ : Rows[ΩD]) :
    retainedTripleTransposeCLM ΩD f μ = retainedConstraintTranspose ΩD f.toLinearMap μ := rfl

omit [NeZero N] in
/-- The product rule for the actual retained transpose. -/
theorem retainedTriple_hasFDerivAt_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ΩD : Set Torus) {d : E → Forms →L[ℂ] Rows[ΩD]} {μ : E → Rows[ΩD]} {p : E}
    {dd : E →L[ℂ] Forms →L[ℂ] Rows[ΩD]} {dμ : E →L[ℂ] Rows[ΩD]}
    (hd : HasFDerivAt d dd p) (hμ : HasFDerivAt μ dμ p) :
    let T := retainedTripleTransposeCLM (N := N) ΩD
    HasFDerivAt (fun z => retainedConstraintTranspose ΩD (d z).toLinearMap (μ z))
      ((T (d p)).comp dμ + (T.comp dd).flip (μ p)) p := by
  intro T
  have hTc := @ContinuousLinearMap.comp_hasFDerivAt ℂ _ E _ _
    (Forms →L[ℂ] Rows[ΩD]) _ _ (Rows[ΩD] →L[ℂ] Forms) _ _ T d dd p hd
  exact hTc.clm_apply hμ

omit [NeZero N] in
/-- The two terms from differentiating the traces in the physical source. -/
theorem retainedTriple_transpose_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ΩD : Set Torus) {d : E → Forms →L[ℂ] Rows[ΩD]} {μ : E → Rows[ΩD]} {p b : E}
    {dd : E →L[ℂ] Forms →L[ℂ] Rows[ΩD]} {dμ : E →L[ℂ] Rows[ΩD]}
    (hd : HasFDerivAt d dd p) (hμ : HasFDerivAt μ dμ p) :
    fderiv ℂ (fun z => retainedConstraintTranspose ΩD (d z).toLinearMap (μ z)) p b =
      retainedConstraintTranspose ΩD (dd b).toLinearMap (μ p) +
        retainedConstraintTranspose ΩD (d p).toLinearMap (dμ b) := by
  let T := retainedTripleTransposeCLM (N := N) ΩD
  have h := retainedTriple_hasFDerivAt_transpose ΩD hd hμ
  change fderiv ℂ (fun z => T (d z) (μ z)) p b = T (dd b) (μ p) + T (d p) (dμ b)
  have hb := congrArg (fun L : E →L[ℂ] Forms => L b) h.fderiv
  exact hb.trans (add_comm _ _)

/-- The second derivative of a correction above quadratic order
subtracts the polarized bilinear term. -/
theorem retainedTriple_cubic_correction_second_for {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (Q : Forms →L[ℂ] Forms →L[ℂ] Y) (F : Forms → Y) {A : Forms}
    (hF : AnalyticAt ℂ F A) (hSym : ∀ X Y, Q X Y = Q Y X) (B : Forms) :
    fderiv ℂ (fderiv ℂ (fun X => F X - Q X X)) A B =
      fderiv ℂ (fderiv ℂ F) A B - (2 : ℂ) • Q B := by
  let T := (2 : ℂ) • Q
  have hNear : fderiv ℂ (fun X => F X - Q X X) =ᶠ[𝓝 A]
      fun X => fderiv ℂ F X - T X := by
    filter_upwards [hF.eventually_analyticAt] with X hX
    have hQ : HasFDerivAt (fun Y => Q Y Y) (T X) X := by
      apply (Q.hasFDerivAt_of_bilinear (hasFDerivAt_id X) (hasFDerivAt_id X)).congr_fderiv
      apply ContinuousLinearMap.ext
      intro W
      change Q X W + Q W X = (2 : ℂ) • Q X W
      rw [hSym W X,two_smul]
    exact (hX.differentiableAt.hasFDerivAt.sub hQ).fderiv
  have hd := (hF.fderiv.differentiableAt.hasFDerivAt.sub
    (T.hasFDerivAt : HasFDerivAt T T A)).congr_of_eventuallyEq hNear
  exact congrArg (fun U : Forms →L[ℂ] Forms →L[ℂ] Y => U B) hd.fderiv

/-- The second derivative of a constraint correction above quadratic
order subtracts the polarized quadratic operator at the direction. -/
theorem retainedTriple_cubic_correction_second (ΩD : Set Torus) (V : Cfg)
    (F : Forms → Rows[ΩD]) {A : Forms}
    (hF : AnalyticAt ℂ F A)
    (hSym : ∀ X Y : Forms, retainedConstraintQuadratic ΩD V X Y = retainedConstraintQuadratic ΩD V Y X)
    (B : Forms) :
    fderiv ℂ (fderiv ℂ (fun X => F X - retainedConstraintQuadratic ΩD V X X)) A B =
      fderiv ℂ (fderiv ℂ F) A B - retainedDivergenceQuadraticDerivative ΩD V B :=
  retainedTriple_cubic_correction_second_for (retainedConstraintQuadraticL ΩD V) F hF hSym B

omit [NeZero N] in
private theorem tripleSource_combine_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Forms →L[ℂ] Forms) {z : E → Source} {y u v : E → Forms}
    {dZ : E →L[ℂ] Source} {dY dU dV : E →L[ℂ] Forms} {a b : E}
    (hz : HasFDerivAt z dZ a) (hy : HasFDerivAt y dY a)
    (hu : HasFDerivAt u dU a) (hv : HasFDerivAt v dV a) :
    fderiv ℂ (fun x => (-(z x).1,-(z x).2.1,P (y x - (z x).2.2 - u x - v x))) a b =
      (-(dZ b).1,-(dZ b).2.1,P (dY b - (dZ b).2.2 - dU b - dV b)) := by
  have hP := P.comp_hasFDerivAt (((hy.sub hz.snd.snd).sub hu).sub hv)
  have h := hz.fst.neg.prodMk (hz.snd.fst.neg.prodMk hP)
  exact congrArg (fun F : E →L[ℂ] Source => F b) h.fderiv

private theorem tripleSource_current_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : Set (LBond S)) [Fintype R] (L : E →L[ℂ] Forms) (D : Forms → (R → Mat)) (A : E)
    (hD : AnalyticAt ℂ D (L A)) {m : E → (R → Mat)} {dm : E →L[ℂ] (R → Mat)}
    (hm : HasFDerivAt m dm A) :
    let T := retainedTripleTransposeOnCLM (N := N) R
    let d := fderiv ℂ D (L A)
    let dd := (fderiv ℂ (fderiv ℂ D) (L A)).comp L
    HasFDerivAt (fun X => retainedConstraintTransposeOn R (fderiv ℂ D (L X)).toLinearMap (m X))
      ((T d).comp dm + (T.comp dd).flip (m A)) A := by
  intro T d dd
  have hd : HasFDerivAt (fun X => fderiv ℂ D (L X)) dd A :=
    hD.fderiv.differentiableAt.hasFDerivAt.comp A L.hasFDerivAt
  have hTd := @ContinuousLinearMap.comp_hasFDerivAt ℂ _ E _ _
      (Forms →L[ℂ] (R → Mat)) _ _ ((R → Mat) →L[ℂ] Forms) _ _
      T (fun X => fderiv ℂ D (L X)) dd A hd
  exact hTd.clm_apply hm

private theorem tripleSource_fixed_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : Set (LBond S)) [Fintype R] (L : E →L[ℂ] Forms) (D : Forms → (R → Mat)) (A : E) (μ : (R → Mat))
    (hD : AnalyticAt ℂ D (L A)) :
    let T := (retainedTripleTransposeOnCLM (N := N) R).flip μ
    let dd := (fderiv ℂ (fderiv ℂ D) (L A)).comp L
    HasFDerivAt (fun X => retainedConstraintTransposeOn R (fderiv ℂ D (L X)).toLinearMap μ)
      (T.comp dd) A := by
  intro T dd
  have hd : HasFDerivAt (fun X => fderiv ℂ D (L X)) dd A :=
    hD.fderiv.differentiableAt.hasFDerivAt.comp A L.hasFDerivAt
  exact @ContinuousLinearMap.comp_hasFDerivAt ℂ _ E _ _ (Forms →L[ℂ] (R → Mat)) _ _ Forms _ _
    T (fun X => fderiv ℂ D (L X)) dd A hd

/-- Differentiate the actual source on the supported fine space.
The derivative's two trace terms retain their physical row arguments. -/
theorem retainedTriple_gradient_source_derivativeOn (hG : G.LieInput) (ΩD : Set Torus)
    (R : Set (LBond S)) [Fintype R]
    (V : Cfg) (J : Forms) (H : (R → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R → Mat))
    (Q : Forms →L[ℂ] Forms →L[ℂ] (R → Mat))
    (D : Forms → (R → Mat)) (F : (R → Mat) →ₗ[ℂ] Source) (A B : Space[hG,ΩD])
    (hD : AnalyticAt ℂ D A.val) :
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let T (X : Space[hG,ΩD]) := X.val - H (D X.val)
    let Y (X : Space[hG,ΩD]) := N0 (aC S) hG V (T X)
    AnalyticAt ℂ Y A →
    let d := fderiv ℂ D A.val
    let d₂ := fderiv ℂ (fderiv ℂ D) A.val B.val
    let D₃ := fun X => D X - Q X X
    let d₃₂ := fderiv ℂ (fderiv ℂ D₃) A.val B.val
    let b := d B.val
    let ε := B.val - H b
    let μ₁ := Ht (Y A + Δ (T A))
    let μ₂ := Ht J
    let Y' := fderiv ℂ Y A B
    let μ₁' := Ht (Y' + Δ ε)
    let s := F b
    let u := retainedConstraintTransposeOn R d₂.toLinearMap μ₁ +
      retainedConstraintTransposeOn R d.toLinearMap μ₁'
    let v := retainedConstraintTransposeOn R d₃₂.toLinearMap μ₂
    fderiv ℂ (fun X : Space[hG,ΩD] => (-(F (D X.val)).1,-(F (D X.val)).2.1,
      piF1 hG (S.ef ⁻¹' ΩD) (Y X - (F (D X.val)).2.2 -
        retainedConstraintTransposeOn R (fderiv ℂ D X.val).toLinearMap (Ht (Y X + Δ (T X))) -
        retainedConstraintTransposeOn R (fderiv ℂ D₃ X.val).toLinearMap (Ht J)))) A B =
      (-s.1,-s.2.1,piF1 hG (S.ef ⁻¹' ΩD) (Y' - s.2.2 - u - v)) := by
  intro Δ T Y hY d d₂ D₃ d₃₂ b ε μ₁ μ₂ Y' μ₁' s u v
  let E := Space[hG,ΩD]
  let P := LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' ΩD))
  let L := E.subtype.toContinuousLinearMap
  let Hd := H.toContinuousLinearMap
  let Htd := Ht.toContinuousLinearMap
  let Δd := LinearMap.toContinuousLinearMap Δ
  let Fd := F.toContinuousLinearMap
  let z (X : E) := F (D X.val)
  let m (X : E) := Ht (Y X + Δ (T X))
  have hD₃ : AnalyticAt ℂ D₃ A.val := by
    have hBase := Q.analyticAt_bilinear (A.val,A.val)
    have hQ : AnalyticAt ℂ (fun X => Q X X) A.val :=
      hBase.comp_of_eq (analyticAt_id.prod analyticAt_id) rfl
    exact hD.sub hQ
  have hD' : HasFDerivAt (fun X : E => D X.val) (d.comp L) A :=
    hD.differentiableAt.hasFDerivAt.comp A L.hasFDerivAt
  have hT : HasFDerivAt T (L - Hd.comp (d.comp L)) A :=
    L.hasFDerivAt.sub (Hd.comp_hasFDerivAt hD')
  have hz : HasFDerivAt z (Fd.comp (d.comp L)) A := Fd.comp_hasFDerivAt hD'
  have hm : HasFDerivAt m (Htd.comp ((fderiv ℂ Y A) + Δd.comp (L - Hd.comp (d.comp L)))) A :=
    Htd.comp_hasFDerivAt (hY.differentiableAt.hasFDerivAt.add (Δd.comp_hasFDerivAt hT))
  have ht := tripleSource_current_trace R L D A hD hm
  have ht₃ := tripleSource_fixed_trace R L D₃ A μ₂ hD₃
  have he := tripleSource_combine_derivative P (b := B) hz hY.differentiableAt.hasFDerivAt ht ht₃
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply, retainedTripleTransposeOnCLM_apply] at he
  have hreorder : retainedConstraintTransposeOn R d.toLinearMap μ₁' +
      retainedConstraintTransposeOn R d₂.toLinearMap μ₁ = u := add_comm _ _
  rw [← hreorder]
  exact he

/-- Differentiate the actual source on the supported fine space.
The derivative's two trace terms retain their physical row arguments. -/
theorem retainedTriple_gradient_source_derivative (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (D : Forms → Rows[ΩD]) (F : Rows[ΩD] →ₗ[ℂ] Source) (A B : Space[hG,ΩD])
    (hD : AnalyticAt ℂ D A.val) :
    let H := retainedTripleLift hG ΩD op
    let Ht := retainedDivergenceLiftTranspose ΩD H
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let T (X : Space[hG,ΩD]) := X.val - H (D X.val)
    let Y (X : Space[hG,ΩD]) := N0 (aC S) hG V (T X)
    AnalyticAt ℂ Y A →
    let d := fderiv ℂ D A.val
    let d₂ := fderiv ℂ (fderiv ℂ D) A.val B.val
    let D₃ := fun X => D X - retainedConstraintQuadratic ΩD V X X
    let d₃₂ := fderiv ℂ (fderiv ℂ D₃) A.val B.val
    let b := d B.val
    let ε := B.val - H b
    let μ₁ := Ht (Y A + Δ (T A))
    let μ₂ := Ht J
    let Y' := fderiv ℂ Y A B
    let μ₁' := Ht (Y' + Δ ε)
    let s := F b
    let u := retainedConstraintTranspose ΩD d₂.toLinearMap μ₁ +
      retainedConstraintTranspose ΩD d.toLinearMap μ₁'
    let v := retainedConstraintTranspose ΩD d₃₂.toLinearMap μ₂
    fderiv ℂ (fun X : Space[hG,ΩD] => retainedTripleGradientSource hG ΩD V J op D F X.val) A B =
      (-s.1,-s.2.1,piF1 hG (S.ef ⁻¹' ΩD) (Y' - s.2.2 - u - v)) := by
  intro H Ht Δ T Y hY
  exact retainedTriple_gradient_source_derivativeOn hG ΩD (retainedLayerBonds S ΩD)
    V J H Ht (retainedConstraintQuadraticL ΩD V) D F A B hD hY
private theorem tripleValueNorm_add (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y) (A B : Forms) :
    landauValueNorm w (-3) (A + B) ≤ landauValueNorm w (-3) A + landauValueNorm w (-3) B := by
  have hNeg : landauValueNorm w (-3) (-B) = landauValueNorm w (-3) B := by
    simp only [landauValueNorm,Pi.neg_apply,norm_neg]
  have h := retainedTripleValueNorm_sub_le w hw (-3) A (-B)
  rwa [sub_neg_eq_add,hNeg] at h

/-- The weighted estimate for the source derivative combines the four
physical value bounds and the differentiated Hessian source. -/
theorem retainedTriple_gradient_source_derivative_le (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (D : Forms → Rows[ΩD]) (F : Rows[ΩD] →ₗ[ℂ] Source) (A B : Space[hG,ΩD])
    (hD : AnalyticAt ℂ D A.val) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {β C₀ C_F C₂ C_μ C₃ : ℝ} :
    let H := retainedTripleLift hG ΩD op
    let Ht := retainedDivergenceLiftTranspose ΩD H
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let T (X : Space[hG,ΩD]) := X.val - H (D X.val)
    let Y (X : Space[hG,ΩD]) := N0 (aC S) hG V (T X)
    let n := landauFieldNorm V (fun _ => 1) A.val * landauFieldNorm V w B.val
    let Y' := fderiv ℂ Y A B
    let d := fderiv ℂ D A.val
    let d₂ := fderiv ℂ (fderiv ℂ D) A.val B.val
    let d₃₂ := fderiv ℂ (fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X)) A.val B.val
    let b := d B.val
    let μ₁ := Ht (Y A + Δ (T A))
    let μ₂ := Ht J
    let μ₁' := Ht (Y' + Δ (B.val - H b))
    let s := F b
    let p := landauValueNorm (N := N) (ι := Fin 4) w (-3)
    let Q := fun src : Source => retainedDivergenceOperatorSourceNorm V w β src.1 src.2.1 src.2.2
    AnalyticAt ℂ Y A →
    Q s ≤ C_F * n →
    p (piF1 hG (S.ef ⁻¹' ΩD) Y') ≤ C₀ * n →
    p (retainedConstraintTranspose ΩD d₂.toLinearMap μ₁) ≤ C₂ * n →
    p (retainedConstraintTranspose ΩD d.toLinearMap μ₁') ≤ C_μ * n →
    p (retainedConstraintTranspose ΩD d₃₂.toLinearMap μ₂) ≤ C₃ * n →
    Q (fderiv ℂ (fun X : Space[hG,ΩD] => retainedTripleGradientSource hG ΩD V J op D F X.val) A B) ≤
      ((1 + Real.sqrt N) * C_F + C₀ + Real.sqrt N * (C₂ + C_μ + C₃)) * n := by
  intro H Ht Δ T Y n Y' d d₂ d₃₂ b μ₁ μ₂ μ₁' s p Q hY hF h₀ h₂ hμ h₃
  let u₂ := retainedConstraintTranspose ΩD d₂.toLinearMap μ₁
  let u₁ := retainedConstraintTranspose ΩD d.toLinearMap μ₁'
  let v := retainedConstraintTranspose ΩD d₃₂.toLinearMap μ₂
  have he := retainedTriple_gradient_source_derivative hG ΩD V J op D F A B hD hY
  have h := retainedTriple_gradient_source_norm hG (S.ef ⁻¹' ΩD) V w hw β s Y' (u₂ + u₁) v
  have hU : p (u₂ + u₁) ≤ p u₂ + p u₁ := tripleValueNorm_add w (fun y => (hw y).le) u₂ u₁
  have hu := hU.trans (add_le_add h₂ hμ)
  have hs := mul_le_mul_of_nonneg_left hF (show 0 ≤ 1 + Real.sqrt N by positivity)
  have hv := mul_le_mul_of_nonneg_left (add_le_add hu h₃) (Real.sqrt_nonneg (N : ℝ))
  have hTotal := (add_le_add (add_le_add hs h₀) hv).trans_eq
    (show (1 + Real.sqrt N) * (C_F * n) + C₀ * n + Real.sqrt N * ((C₂ * n + C_μ * n) + C₃ * n) =
      ((1 + Real.sqrt N) * C_F + C₀ + Real.sqrt N * (C₂ + C_μ + C₃)) * n by ring)
  exact (congrArg Q he).trans_le (h.trans hTotal)

end

end CoreLean.WalkLocal
