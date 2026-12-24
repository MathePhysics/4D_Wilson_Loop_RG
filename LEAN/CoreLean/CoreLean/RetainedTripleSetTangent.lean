module

public import CoreLean.RetainedTripleSetRemainderTranspose
public import CoreLean.RetainedTripleSetWeightedCorrections

@[expose] public section

/-! The weighted first-order bound for the differentiated correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "u[" w "," A "]" => landauValueNorm w (-1) A
local notation "t[" A "]" => ((S.L : ℝ)*u[fun _ => 1,A])
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)

/-- A quadratic selected-row correction stays within three times the
original fine norm on the small unweighted ball. -/
theorem retainedTripleSet_linearising_field_bound (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z]) (A : Forms)
    {β B θ κ a : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ) :
    let w : Bp S → ℝ := fun _ => 1
    let n := landauFieldNorm V w A
    let H := retainedTripleSetLift hG Z op
    let B' := B*Real.sqrt N
    n ≤ a → B'*κ*a ≤ 1 →
    retainedTripleSetLayerNorm Z w (D A) ≤ 2*κ*u[w,A]^2 →
    landauFieldNorm V w (A-H (D A)) ≤ 3*n ∧
    landauFieldNorm V w (H (D A)) ≤ (2*B'*κ)*n^2 := by
  intro w n H B' hna hSmall hQuad
  have hw := retainedLinearisingWeight_one (S := S) θ hθ
  have hn : 0 ≤ n := landauFieldNorm_nonneg V w (fun _ => zero_le_one) A
  have hB' : 0 ≤ B' := mul_nonneg hB (Real.sqrt_nonneg _)
  have hQ : retainedTripleSetLayerNorm Z w (D A) ≤ (2*κ)*n^2 :=
    hQuad.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (retainedLinearisingValue_nonneg w (fun _ => zero_le_one) A) (le_max_left _ _) 2)
      (mul_nonneg (by norm_num) hκ))
  have hLift : landauFieldNorm V w (H (D A)) ≤ (2*B'*κ)*n^2 :=
    ((retainedTripleSetLift_weighted_bound hG Z V op hB hOp w hw (D A)).trans
      (mul_le_mul_of_nonneg_left hQ hB')).trans_eq (by ring)
  have hs : (2*B'*κ)*n^2 ≤ 2*n := by
    have h := mul_le_mul_of_nonneg_left hna (mul_nonneg hB' hκ)
    nlinarith only [mul_le_mul_of_nonneg_right (h.trans hSmall) hn]
  exact ⟨((landauFieldNorm_sub_le V w (fun _ => zero_le_one) A (H (D A))).trans
    (add_le_add le_rfl (hLift.trans hs))).trans_eq (by ring),hLift⟩

/-- The first derivative of the actual remainder preserves the
order-minus-one scale, with the weight on the varying fine form. -/
theorem retainedTripleSet_remainder_derivative_bound (Z : Set Torus) (V : Cfg)
    {ε C₂ C₃ C_Q C_K δ : ℝ} (hC₃ : 0 ≤ C₃)
    (hδ : 0 ≤ δ) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A B : Forms) (hA : t[A] ≤ ε) :
    retainedTripleSetLayerNorm Z w (fderiv ℂ (retainedTripleSetRemainder Z V) A B) ≤
      C₃*retainedAverageWeightLoss S δ*t[A]*u[w,B] := by
  let E := retainedAverageWeightLoss S δ
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have hB : 0 ≤ u[w,B] := retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) B
  have ht : 0 ≤ t[A] := constraintSize_nonneg A
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM,Nat.cast_nonneg (α := ℝ) S.L]
  have hAn : AnalyticAt ℂ (retainedTripleSetRemainder Z V) A :=
    analyticAt_pi_iff.2 fun b => (hChart b).analytic A _ ht hA
      (constraintSize_le_on_support hRM₂ A b.val)
  have hBound : 0 ≤ C₃*E*t[A]*u[w,B] := mul_nonneg (mul_nonneg (mul_nonneg hC₃ hE) ht) hB
  apply (retainedTripleSetLayerNorm_le Z w _ hBound).2
  intro b
  have hb := (congrArg (fun D : Forms →L[ℂ] Mat => D B)
    (fderiv_apply hAn.differentiableAt b)).symm
  change fderiv ℂ (retainedTripleSetRemainder Z V) A B b =
    fderiv ℂ (constraintRemainderRow V b.val) A B at hb
  rw [hb]
  let v := w (layerInitialCenter b.val)
  let m := E*u[w,B]/(v*b.val.ac)
  have hv : 0 < v := hw.1 _
  have hm : 0 ≤ m := div_nonneg (mul_nonneg hE hB) (mul_nonneg hv.le b.val.ac_pos.le)
  have hSup (x : Fine × Fin 4) (hx : x ∈ layerAverageSupport S b.val) : ‖B x.2 x.1‖ ≤ m := by
    have h := (le_div_iff₀ hv).1 (triple_weighted_value_on_support hδ hRM hw B b.val x hx)
    apply (le_div_iff₀ (mul_pos hv b.val.ac_pos)).2
    exact (show ‖B x.2 x.1‖*(v*b.val.ac) = b.val.ac*‖B x.2 x.1‖*v by ring).trans_le h
  have h := (hChart b).derivative A B _ m ht hA hm (constraintSize_le_on_support hRM₂ A b.val) hSup
  change v*b.val.ac^(-(-1 : ℝ))*‖fderiv ℂ (constraintRemainderRow V b.val) A B‖ ≤ _
  rw [neg_neg,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hv.le b.val.ac_pos.le)).trans_eq ?_
  dsimp only [m]
  field_simp [hv.ne',b.val.ac_pos.ne']

/-- Weighted inversion of the actual first derivative of the selected-row
equation, with both the correction and its fine displacement bounded. -/
theorem retainedTripleSet_linearising_tangent_bound (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    (D : Forms → Rows[Z]) (A B : Forms) (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedTripleSetRemainder Z V
      (X - retainedTripleSetLift hG Z op (D X)))
    {ε C₂ C₃ C_Q C_K β B₀ θ δ : ℝ} (hC₃ : 0 ≤ C₃) (hB₀ : 0 ≤ B₀)
    (hδ : 0 ≤ δ) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B₀ θ)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (hwθ : landauWeightOfRate θ w) :
    let H := retainedTripleSetLift hG Z op
    let T := A-H (D A)
    let d := fderiv ℂ D A
    let C := C₃*retainedAverageWeightLoss S δ*t[T]
    let B' := B₀*Real.sqrt N
    t[T] ≤ ε → B'*C ≤ 1/2 →
    retainedTripleSetLayerNorm Z w (d B) ≤ 2*C*u[w,B] ∧
      landauFieldNorm V w (B-H (d B)) ≤ 2*landauFieldNorm V w B ∧
      u[w,H (d B)] ≤ 2*B'*C*u[w,B] := by
  intro H T d C B' hT hSmall
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM,Nat.cast_nonneg (α := ℝ) S.L]
  have ht : 0 ≤ t[T] := constraintSize_nonneg T
  have hR : AnalyticAt ℂ (retainedTripleSetRemainder Z V) T :=
    analyticAt_pi_iff.2 fun b => (hChart b).analytic T _ ht hT
      (constraintSize_le_on_support hRM₂ T b.val)
  have hDiff := retainedDivergence_linearising_derivative_equation_for (retainedTripleSetRemainder Z V) H D A hD hR hEq B
  let X := B-H (d B)
  have he : d B = fderiv ℂ (retainedTripleSetRemainder Z V) T X := by
    change d B + fderiv ℂ (retainedTripleSetRemainder Z V) T (H (d B)) =
      fderiv ℂ (retainedTripleSetRemainder Z V) T B at hDiff
    rw [map_sub]
    exact eq_sub_of_add_eq hDiff
  let n := retainedTripleSetLayerNorm Z w (d B)
  have hE : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hC₃ hE) ht
  have hB' : 0 ≤ B' := mul_nonneg hB₀ (Real.sqrt_nonneg N)
  have hLift : landauFieldNorm V w (H (d B)) ≤ B'*n :=
    retainedTripleSetLift_weighted_bound hG Z V op hB₀ hOp w hwθ (d B)
  have hDX : n ≤ C*u[w,X] := by
    dsimp only [n]
    rw [he]
    exact retainedTripleSet_remainder_derivative_bound Z V hC₃ hδ hRM hChart w hw T X hT
  have hSub : u[w,X] ≤ u[w,B] + B'*n :=
    (retainedLinearisingValue_sub w (fun y => (hw.1 y).le) B (H (d B))).trans
      (add_le_add le_rfl ((le_max_left _ _).trans hLift))
  have hN := hDX.trans (mul_le_mul_of_nonneg_left hSub hC)
  have hn : 0 ≤ n := retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw.1 y).le) (d B)
  have hu : 0 ≤ u[w,B] := retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) B
  have hN' : n ≤ 2*C*u[w,B] := by
    have h := mul_le_mul_of_nonneg_right hSmall hn
    nlinarith only [hN,h]
  have hDisp := hLift.trans (mul_le_mul_of_nonneg_left hN' hB')
  have hDisp' : landauFieldNorm V w (H (d B)) ≤ u[w,B] := by
    have h := mul_le_mul_of_nonneg_right hSmall hu
    nlinarith only [hDisp,h]
  refine ⟨hN',?_,?_⟩
  · have hSub := landauFieldNorm_sub_le V w (fun y => (hw.1 y).le) B (H (d B))
    have hU : u[w,B] ≤ landauFieldNorm V w B := le_max_left _ _
    exact (hSub.trans (add_le_add le_rfl (hDisp'.trans hU))).trans_eq (by rw [two_mul])
  · exact ((le_max_left _ _).trans hDisp).trans_eq (by ring)

end

end CoreLean.WalkLocal
