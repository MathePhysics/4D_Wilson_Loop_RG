module

public import CoreLean.RetainedTripleSetWeightedCorrections
public import CoreLean.RetainedTripleSetCubicBounds
public import CoreLean.RetainedPotentialFormula

@[expose] public section

/-! The physical gradient and its three source parts on the supported triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SFBounds BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "B[" U "," W "]" => pairForm1 (aC S) U W

/-- The fine gradient expression with the actual row transposes of the
physical linearising and cubic corrections. -/
def retainedTripleSetGradientExpression (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (D : Forms → Rows[Z]) (A' : Forms) : Forms :=
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let A := A' - H (D A')
  let Y := N0 (aC S) hG V A
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let d := fderiv ℂ D A'
  let d₃ := fderiv ℂ (fun X => D X - retainedTripleSetQuadratic Z V X X) A'
  Y - Δ (H (D A')) -
    retainedTripleSetConstraintTranspose Z d.toLinearMap (Ht (Y+Δ A)) -
    retainedTripleSetConstraintTranspose Z d₃.toLinearMap (Ht J)

private theorem tripleSet_gradient_pair (hG : G.LieInput) (Z : Set Torus)
    (op : RetainedTripleSetOperators hG Z) (L : Forms →ₗ[ℂ] Rows[Z]) (A W : Forms) :
    B[A,retainedTripleSetConstraintTranspose Z L (retainedTripleSetLiftTranspose hG Z op W)] =
      B[retainedTripleSetLift hG Z op (L A),W] := by
  rw [pairForm1_symm]
  calc
    _ = wpair (fun c : retainedTripleSetRows Z => c.val.ac^4)
        (retainedTripleSetLiftTranspose hG Z op W) (L A) := transpose_spec _ _ _ _ _ _
    _ = wpair (fun c : retainedTripleSetRows Z => c.val.ac^4)
        (L A) (retainedTripleSetLiftTranspose hG Z op W) := wpair_symm _ _ _
    _ = _ := (retainedTripleSetLiftTranspose_pair hG Z op W _).trans (pairForm1_apply _ _ _).symm

/-- The symmetrised physical quadratic operator is the selected-row
transpose of the mixed derivative against the actual current. -/
theorem retainedTripleSetQuadraticOperator_apply (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (hSym : ∀ A B, retainedTripleSetQuadratic Z V A B = retainedTripleSetQuadratic Z V B A) (A : Forms) :
    retainedTripleSetQuadraticOperator hG Z V J op A = retainedTripleSetConstraintTranspose Z
      (retainedTripleSetQuadraticDerivative Z V A).toLinearMap (retainedTripleSetLiftTranspose hG Z op J) := by
  let H := retainedTripleSetLift hG Z op
  let P := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let T := retainedTripleSetQuadraticOperator hG Z V J op
  let q := retainedTripleSetQuadraticDerivative Z V A
  let U := retainedTripleSetConstraintTranspose Z q.toLinearMap (retainedTripleSetLiftTranspose hG Z op J)
  change T A = U
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro B
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  have hP : P (T A) B = 2 * P (H (retainedTripleSetQuadratic Z V A B)) J := by
    change P (symOp P (pairForm1_nondegenerate (a0_pos S)) _ A) B = _
    rw [symOp_spec]
    change (2 : ℂ)⁻¹ * (2 * P (H (retainedTripleSetQuadratic Z V A B)) J +
      2 * P (H (retainedTripleSetQuadratic Z V B A)) J) = _
    rw [hSym B A]
    ring
  have hU : P B U = P (H (q B)) J := tripleSet_gradient_pair hG Z op q.toLinearMap B J
  have hq : q B = (2 : ℂ) • retainedTripleSetQuadratic Z V A B := rfl
  rw [hP,pairForm1_symm (aC S) U B,hU,hq,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]

/-- The trace gradient formula applies to the actual potential and
both transposes on the selected rows. -/
theorem retainedTripleSet_gradient_formula (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (D : Forms → Rows[Z]) (A' : Space[hG,Z]) (hD : AnalyticAt ℂ D A'.val) :
    retainedTripleSetGradient hG Z V J op D A' =
      retainedTripleCompress hG Z (retainedTripleSetGradientExpression hG Z V J op D A'.val) := by
  let H := retainedTripleSetLift hG Z op
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let a : Lie[hG] := ⟨A'.val,retainedTripleFineSpace_mem_lie hG Z A'⟩
  let T := A'.val-H (D A'.val)
  let Y := N0 (aC S) hG V T
  let D₃ (X : Forms) := D X-retainedTripleSetQuadratic Z V X X
  let Ψ (B : Lie[hG]) := retainedTripleSetPotential hG Z V J op D B.val
  have hH (ν : Rows[Z]) : H ν ∈ lieForms hG :=
    retainedTripleFineSpace_mem_lie hG Z (op.H (piFun hG (retainedTripleSetRows Z) ν))
  have hQ : AnalyticAt ℂ (fun X : Forms => retainedTripleSetQuadratic Z V X X) A'.val :=
    ((retainedTripleSetQuadraticL Z V).analyticAt_bilinear (A'.val,A'.val)).comp_of_eq
      (analyticAt_id.prod analyticAt_id) rfl
  have hD₃ : AnalyticAt ℂ D₃ A'.val := hD.sub hQ
  have hΨ : AnalyticAt ℂ Ψ a := retainedTripleSet_potential_analytic hG Z V J op D a hD
  have hSym (U : Forms) (hU : U ∈ lieForms hG) (W : Forms) (hW : W ∈ lieForms hG) :
      pair1 (aC S) U (Δ W) = pair1 (aC S) W (Δ U) :=
    pair1_hessOp_symm (aC S) hG (aC_ne S) V hU hW
  have hRay (B : Lie[hG]) : HasDerivAt (fun t : ℂ => Ψ (a+t•B))
      (B[B.val,Y-Δ (H (D A'.val))] -
        B[H (fderiv ℂ D A'.val B.val),Y+Δ T] -
        B[H (fderiv ℂ D₃ A'.val B.val),J]) 0 :=
    hasDerivAt_Vpot (aC S) hG (aC_ne S) hV J H hH D D₃ Δ hSym a.property B.property
      (retainedPotential_ray_derivative hD B.val) (retainedPotential_ray_derivative hD₃ B.val)
  let E := retainedTripleSetGradientExpression hG Z V J op D A'.val
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let U := retainedTripleSetConstraintTranspose Z (fderiv ℂ D A'.val).toLinearMap (Ht (Y+Δ T))
  let W := retainedTripleSetConstraintTranspose Z (fderiv ℂ D₃ A'.val).toLinearMap (Ht J)
  have hPair (B : Lie[hG]) : HasDerivAt (fun t : ℂ => Ψ (a+t•B)) (B[B.val,E]) 0 := by
    refine (hRay B).congr_deriv ?_
    symm
    change B[B.val,Y-Δ (H (D A'.val))-U-W] = _
    have hU : B[B.val,U] = B[H (fderiv ℂ D A'.val B.val),Y+Δ T] :=
      tripleSet_gradient_pair hG Z op (fderiv ℂ D A'.val).toLinearMap B.val (Y+Δ T)
    have hW : B[B.val,W] = B[H (fderiv ℂ D₃ A'.val B.val),J] :=
      tripleSet_gradient_pair hG Z op (fderiv ℂ D₃ A'.val).toLinearMap B.val J
    rw [map_sub,map_sub,hU,hW]
  have hGrad := retainedPotentialGradient_of_directions hG hΨ E hPair
  have ha : retainedLieProjection hG A'.val = a := retainedLieProjection_self hG a
  unfold retainedTripleSetGradient
  rw [ha]
  change retainedTripleCompress hG Z (retainedPotentialGradient hG Ψ a) = _
  rw [hGrad,retainedTripleCompress_lie_projection]

/-- The three physical gradient parts of the supported triple, with
the fine source compressed to the supported bonds. -/
def retainedTripleSetGradientSource (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (D : Forms → Rows[Z]) (A' : Forms) : Source :=
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let A := A'-H (D A')
  let Y := N0 (aC S) hG V A
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let s := retainedTripleHessianSources hG Z V (H (D A'))
  let d := fderiv ℂ D A'
  let d₃ := fderiv ℂ (fun X => D X - retainedTripleSetQuadratic Z V X X) A'
  (-s.1,-s.2.1,piF1 hG (S.ef ⁻¹' Z)
    (Y - s.2.2 - retainedTripleSetConstraintTranspose Z d.toLinearMap (Ht (Y+Δ A)) -
      retainedTripleSetConstraintTranspose Z d₃.toLinearMap (Ht J)))

/-- The supported gradient equals the divergence current of its
three physical source parts. -/
theorem retainedTripleSet_gradient_source_spec (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms)
    (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z]) (A' : Space[hG,Z])
    (hD : AnalyticAt ℂ D A'.val) {εp α₁ : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial) :
    let s := retainedTripleSetGradientSource hG Z V J op D A'.val
    RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) s ∧
    retainedTripleCompress hG Z (retainedTripleSource V s) = retainedTripleSetGradient hG Z V J op D A' := by
  intro s
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let X := op.H (piFun hG (retainedTripleSetRows Z) (D A'.val))
  let A := A'.val-X.val
  let Y := N0 (aC S) hG V A
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let p := piF1 hG (S.ef ⁻¹' Z)
  let P := retainedTripleCompress hG Z
  let m := retainedTripleHessianSources hG Z V X.val
  let U := retainedTripleSetConstraintTranspose Z (fderiv ℂ D A'.val).toLinearMap (Ht (Y+Δ A))
  let W := retainedTripleSetConstraintTranspose Z
    (fderiv ℂ (fun X => D X-retainedTripleSetQuadratic Z V X X) A'.val).toLinearMap (Ht J)
  obtain ⟨hM,hEq⟩ := retainedTripleSet_hessian_sources_spec hG hCarrier Z V hBg X
  have hg (i : Fin 4) (x : Fine) : s.2.2 i x ∈ G.lieC :=
    QLieC.piF1_mem hG (S.ef ⁻¹' Z) (Y-m.2.2-U-W) i x
  refine ⟨⟨⟨fun i j x => (G.lieCSubmodule hG).neg_mem (hM.1.1 i j x),
      fun i j x => by change -m.1 i j x = _; rw [hM.1.2.1 i j x]; rfl,
      fun x => (G.lieCSubmodule hG).neg_mem (hM.1.2.2.1 x),hg⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hK,hψ,_⟩ := hM.2 x hx
    change (∀ i j, -m.1 i j x = 0) ∧ -m.2.1 x = 0 ∧ (∀ i, s.2.2 i x = 0)
    refine ⟨fun i j => neg_eq_zero.mpr (hK i j),neg_eq_zero.mpr hψ,fun i => ?_⟩
    exact retainedTripleSet_supported_zero hG Z (P (Y-m.2.2-U-W)) i x
      (fun h => hx (retainedTripleSet_mem_enlargement h (by rw [dist_self]; exact (a0_pos S).le)))
  · rw [retainedTripleSet_gradient_formula hG Z V hV J op D A' hD]
    have hId (B : Forms) : P (p B) = P B := Subtype.ext (piF1_idem hG (S.ef ⁻¹' Z) B)
    let L := landauDivergenceCurrentL (S := S) V
    have hM' : P (L m) = P (Δ X.val) := hEq
    have hs : s = -m + (0,0,p (Y-m.2.2-U-W)+m.2.2) := by
      change (-m.1,-m.2.1,p (Y-m.2.2-U-W)) = _
      apply Prod.ext
      · change -m.1 = -m.1 + 0
        rw [add_zero]
      · apply Prod.ext
        · change -m.2.1 = -m.2.1 + 0
          rw [add_zero]
        · change p (Y-m.2.2-U-W) = -m.2.2 + (p (Y-m.2.2-U-W)+m.2.2)
          abel
    change P (L s) = P (Y-Δ X.val-U-W)
    rw [hs,map_add,map_neg,map_add,map_neg,hM']
    have hVal (z : Forms) : L (0,0,z) = z := by
      change Ds2 (aC S) V (0 : Form2 N (SequenceAverages.N0 S)) + D0 (aC S) V
        (0 : Form0 N (SequenceAverages.N0 S)) + z = z
      have h₀ : Ds2 (aC S) V (0 : Form2 N (SequenceAverages.N0 S)) = 0 := by
        funext i x
        simp [Ds2,Dbw,Ad]
      rw [h₀,show D0 (aC S) V (0 : Form0 N (SequenceAverages.N0 S)) = 0 from map_zero (D0L (aC S) V),
        zero_add,zero_add]
    rw [hVal,map_add,hId,map_sub,map_sub,map_sub,map_sub,map_sub,map_sub]
    abel

/-- Differentiate the actual source on the supported fine space.
The derivative's two trace terms retain their physical row arguments. -/
theorem retainedTripleSet_gradient_source_derivative (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (D : Forms → Rows[Z]) (A B : Space[hG,Z])
    (hD : AnalyticAt ℂ D A.val) :
    let H := retainedTripleSetLift hG Z op
    let Ht := retainedTripleSetLiftTranspose hG Z op
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let T (X : Space[hG,Z]) := X.val - H (D X.val)
    let Y (X : Space[hG,Z]) := N0 (aC S) hG V (T X)
    AnalyticAt ℂ Y A →
    let d := fderiv ℂ D A.val
    let d₂ := fderiv ℂ (fderiv ℂ D) A.val B.val
    let D₃ := fun X => D X - retainedTripleSetQuadratic Z V X X
    let d₃₂ := fderiv ℂ (fderiv ℂ D₃) A.val B.val
    let b := d B.val
    let ε := B.val - H b
    let μ₁ := Ht (Y A + Δ (T A))
    let μ₂ := Ht J
    let Y' := fderiv ℂ Y A B
    let μ₁' := Ht (Y' + Δ ε)
    let s := retainedTripleHessianSources hG Z V (H b)
    let u := retainedTripleSetConstraintTranspose Z d₂.toLinearMap μ₁ +
      retainedTripleSetConstraintTranspose Z d.toLinearMap μ₁'
    let v := retainedTripleSetConstraintTranspose Z d₃₂.toLinearMap μ₂
    fderiv ℂ (fun X : Space[hG,Z] => retainedTripleSetGradientSource hG Z V J op D X.val) A B =
      (-s.1,-s.2.1,piF1 hG (S.ef ⁻¹' Z) (Y' - s.2.2 - u - v)) := by
  intro H Ht Δ T Y hY
  exact retainedTriple_gradient_source_derivativeOn hG Z (retainedTripleSetRows Z)
    V J H Ht (retainedTripleSetQuadraticL Z V) D
    ((retainedTripleHessianSources hG Z V).comp H) A B hD hY
end

end CoreLean.WalkLocal
