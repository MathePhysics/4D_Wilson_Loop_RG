module

public import CoreLean.RetainedDivergenceFixedDerivative

@[expose] public section

/-! The order-two bound for the transposed cubic part of the linearising map. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete
  ConcretePairing SmallFieldBlocks BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A

/-- The derivative of the actual quadratic term at a fine field. -/
def retainedDivergenceQuadraticDerivative (ΩD : Set Torus) (V : Cfg) (A : Forms) :
    Forms →L[ℂ] Rows[ΩD] := (2 : ℂ) • retainedConstraintQuadraticL ΩD V A

/-- Derivative of the diagonal of a symmetric continuous bilinear map. -/
theorem retainedDivergence_quadraticDerivative_spec_for
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : Forms →L[ℂ] Forms →L[ℂ] E) (hSym : ∀ A B, Q A B = Q B A) (A : Forms) :
    HasFDerivAt (fun X => Q X X) ((2 : ℂ) • Q A) A := by
  refine (Q.hasFDerivAt_of_bilinear (hasFDerivAt_id A) (hasFDerivAt_id A)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro W
  change Q A W + Q W A = (2 : ℂ) • Q A W
  rw [hSym W A]
  exact (two_smul ℂ _).symm
theorem retainedDivergenceQuadraticDerivative_spec (ΩD : Set Torus) (V : Cfg)
    (hSym : ∀ X Y : Forms, retainedConstraintQuadratic ΩD V X Y = retainedConstraintQuadratic ΩD V Y X)
    (A : Forms) : HasFDerivAt (fun X => retainedConstraintQuadratic ΩD V X X)
      (retainedDivergenceQuadraticDerivative ΩD V A) A :=
  retainedDivergence_quadraticDerivative_spec_for (retainedConstraintQuadraticL ΩD V) hSym A
/-- Remove the diagonal quadratic derivative from the implicit linearising derivative. -/
theorem retainedDivergence_cubic_derivative_equation_for
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : Forms → E) (Q : Forms →L[ℂ] Forms →L[ℂ] E)
    (H : E →ₗ[ℂ] Forms) (D : Forms → E) (A : Forms)
    (hSym : ∀ X Y, Q X Y = Q Y X) (hD : AnalyticAt ℂ D A)
    (hC : AnalyticAt ℂ C (A - H (D A)))
    (hEq : ∀ W, fderiv ℂ D A W + fderiv ℂ C (A - H (D A)) (H (fderiv ℂ D A W)) =
      fderiv ℂ C (A - H (D A)) W) :
    let T := A - H (D A)
    let d := fderiv ℂ D A
    let d₃ := fderiv ℂ (fun W => D W - Q W W) A
    let c := fderiv ℂ C T
    let c₃ := fderiv ℂ (fun W => C W - Q W W) T
    ∀ W, d₃ W = ((2 : ℂ) • Q (T - A)) W + c₃ W - c (H (d W)) := by
  intro T d d₃ c c₃ W
  let q (B : Forms) : Forms →L[ℂ] E := (2 : ℂ) • Q B
  have hd := (hD.differentiableAt.hasFDerivAt.sub
    (retainedDivergence_quadraticDerivative_spec_for Q hSym A)).fderiv
  have hc := (hC.differentiableAt.hasFDerivAt.sub
    (retainedDivergence_quadraticDerivative_spec_for Q hSym T)).fderiv
  have hd' : d₃ W = d W - q A W := congrArg (fun L : Forms →L[ℂ] E => L W) hd
  have hc' : c₃ W = c W - q T W := congrArg (fun L : Forms →L[ℂ] E => L W) hc
  have hQ : q (T - A) W = q T W - q A W := by
    simp only [q,map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_sub]
  have hF : d W = c W - c (H (d W)) := eq_sub_of_add_eq (hEq W)
  change d₃ W = q (T - A) W + c₃ W - c (H (d W))
  rw [hd',hc',hQ]
  calc
    _ = (c W - c (H (d W))) - q A W := congrArg (fun z => z - q A W) hF
    _ = _ := by abel
/-- In the cubic derivative the bilinear term is at T−A. The only
remaining composition with d passes through the derivative of C. -/
theorem retainedDivergence_cubic_derivative_equation (ΩD : Set Torus) (V : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD]) (A : Forms)
    (hSym : ∀ X Y : Forms, retainedConstraintQuadratic ΩD V X Y = retainedConstraintQuadratic ΩD V Y X)
    (hD : AnalyticAt ℂ D A)
    (hC : AnalyticAt ℂ (retainedConstraintRemainder ΩD V) (A - H (D A)))
    (hEq : ∀ W, fderiv ℂ D A W + fderiv ℂ (retainedConstraintRemainder ΩD V) (A - H (D A))
      (H (fderiv ℂ D A W)) = fderiv ℂ (retainedConstraintRemainder ΩD V) (A - H (D A)) W) :
    let T := A - H (D A)
    let d := fderiv ℂ D A
    let d₃ := fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A
    let c := fderiv ℂ (retainedConstraintRemainder ΩD V) T
    let c₃ := fderiv ℂ (retainedConstraintCubic ΩD V) T
    ∀ W, d₃ W = retainedDivergenceQuadraticDerivative ΩD V (T - A) W + c₃ W - c (H (d W)) :=
  retainedDivergence_cubic_derivative_equation_for (retainedConstraintRemainder ΩD V)
    (retainedConstraintQuadraticL ΩD V) H D A hSym hD hC hEq
private theorem retainedDivergence_cubic_transpose_splitOn (R : Set (LBond S)) [Fintype R]
    (H : (R → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R → Mat))
    (hAdj : ∀ W ν, wpair (fun c : R => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W) (d d₃ c c₃ q : Forms →ₗ[ℂ] (R → Mat))
    (hEq : ∀ W, d₃ W = q W + c₃ W - c (H (d W)))
    (μ : (R → Mat)) :
    retainedConstraintTransposeOn R d₃ μ =
      retainedConstraintTransposeOn R q μ + retainedConstraintTransposeOn R c₃ μ -
      retainedConstraintTransposeOn R d (Ht
        (retainedConstraintTransposeOn R c μ)) := by
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let Q := wpair (N := N) (fun c : R => c.val.ac^4)
  let C := retainedConstraintTransposeOn (N := N) R
  let Z := C c μ
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  change B (C d₃ μ - (C q μ + C c₃ μ - C d (Ht Z))) A = 0
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,sub_eq_zero]
  have h : B (C d (Ht Z)) A = Q μ (c (H (d A))) := by
    calc
      _ = Q (Ht Z) (d A) := transpose_spec _ _ _ _ _ _
      _ = Q (d A) (Ht Z) := wpair_symm _ _ _
      _ = B Z (H (d A)) := (hAdj Z (d A)).trans (pairForm1_symm _ _ _)
      _ = _ := transpose_spec _ _ _ _ _ _
  rw [show B (C d₃ μ) A = Q μ (d₃ A) from transpose_spec _ _ _ _ _ _,
    show B (C q μ) A = Q μ (q A) from transpose_spec _ _ _ _ _ _,
    show B (C c₃ μ) A = Q μ (c₃ A) from transpose_spec _ _ _ _ _ _, h, hEq A,
    map_sub,map_add]

private theorem retainedDivergence_value_add_sub (A B C : Forms) :
    p[A + B - C] ≤ p[A] + p[B] + p[C] := by
  apply landauValueNorm_le
  intro i x
  let w := vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _
  change 1 * w * ‖A i x + B i x - C i x‖ ≤ _
  rw [one_mul]
  have hA := landauValue_sample_le (fun _ => 1) (-3) A i x
  have hB := landauValue_sample_le (fun _ => 1) (-3) B i x
  have hC := landauValue_sample_le (fun _ => 1) (-3) C i x
  change 1 * w * ‖A i x‖ ≤ _ at hA
  change 1 * w * ‖B i x‖ ≤ _ at hB
  change 1 * w * ‖C i x‖ ≤ _ at hC
  rw [one_mul] at hA hB hC
  have h : ‖A i x + B i x - C i x‖ ≤ ‖A i x‖ + ‖B i x‖ + ‖C i x‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  refine (mul_le_mul_of_nonneg_left h hw).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add hA hB) hC

/-- The physical cubic transpose estimate from the three terms of the
differentiated equation. -/
theorem retainedDivergence_cubic_transpose_le_of_adjointOn (R : Set (LBond S)) [Fintype R]
    (H : (R → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R → Mat))
    (hAdj : ∀ W ν, wpair (fun c : R => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W) (d d₃ c c₃ q : Forms →ₗ[ℂ] (R → Mat))
    (n : (R → Mat) → ℝ) (hEq : ∀ W, d₃ W = q W + c₃ W - c (H (d W)))
    {Cd Cc Cq Cc₃ BT : ℝ} (hCd : 0 ≤ Cd) (hBT : 0 ≤ BT)
    (hD : ∀ μ, p[retainedConstraintTransposeOn R d μ] ≤ Cd * n μ)
    (hC : ∀ μ, p[retainedConstraintTransposeOn R c μ] ≤ Cc * n μ)
    (hQ : ∀ μ, p[retainedConstraintTransposeOn R q μ] ≤ Cq * n μ)
    (hC₃ : ∀ μ, p[retainedConstraintTransposeOn R c₃ μ] ≤ Cc₃ * n μ)
    (hHt : ∀ W, n (Ht W) ≤ BT * p[W])
    (μ : (R → Mat)) :
    p[retainedConstraintTransposeOn R d₃ μ] ≤ (Cq + Cc₃ + Cd * BT * Cc) * n μ := by
  rw [retainedDivergence_cubic_transpose_splitOn R H Ht hAdj d d₃ c c₃ q hEq μ]
  let W := Ht (retainedConstraintTransposeOn R c μ)
  have hW : p[retainedConstraintTransposeOn R d W] ≤ Cd * (BT * (Cc * n μ)) :=
    (hD W).trans (mul_le_mul_of_nonneg_left ((hHt _).trans (mul_le_mul_of_nonneg_left (hC μ) hBT)) hCd)
  exact ((retainedDivergence_value_add_sub _ _ _).trans
    (add_le_add (add_le_add (hQ μ) (hC₃ μ)) hW)).trans_eq (by ring)

/-- The physical cubic transpose estimate from the three terms of the
differentiated equation. -/
theorem retainedDivergence_cubic_transpose_le_of_adjoint (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W) (d d₃ c c₃ q : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d₃ W = q W + c₃ W - c (H (d W)))
    {Cd Cc Cq Cc₃ BT : ℝ} (hCd : 0 ≤ Cd) (hBT : 0 ≤ BT)
    (hD : ∀ μ, p[retainedConstraintTranspose ΩD d μ] ≤ Cd * retainedLayerOrderThreeNorm ΩD μ)
    (hC : ∀ μ, p[retainedConstraintTranspose ΩD c μ] ≤ Cc * retainedLayerOrderThreeNorm ΩD μ)
    (hQ : ∀ μ, p[retainedConstraintTranspose ΩD q μ] ≤ Cq * retainedLayerOrderThreeNorm ΩD μ)
    (hC₃ : ∀ μ, p[retainedConstraintTranspose ΩD c₃ μ] ≤ Cc₃ * retainedLayerOrderThreeNorm ΩD μ)
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (Ht W) ≤ BT * p[W])
    (μ : Rows[ΩD]) :
    p[retainedConstraintTranspose ΩD d₃ μ] ≤ (Cq + Cc₃ + Cd * BT * Cc) * retainedLayerOrderThreeNorm ΩD μ :=
  retainedDivergence_cubic_transpose_le_of_adjointOn (retainedLayerBonds S ΩD) H Ht hAdj d d₃ c c₃ q
    (retainedLayerOrderThreeNorm ΩD) hEq hCd hBT hD hC hQ hC₃ hHt μ
theorem retainedDivergence_cubic_transpose_le (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (d d₃ c c₃ q : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d₃ W = q W + c₃ W - c (retainedLinearisingHpi hG ΩD V J (d W)))
    {Cd Cc Cq Cc₃ BT : ℝ} (hCd : 0 ≤ Cd) (hBT : 0 ≤ BT)
    (hD : ∀ μ, p[retainedConstraintTranspose ΩD d μ] ≤ Cd * retainedLayerOrderThreeNorm ΩD μ)
    (hC : ∀ μ, p[retainedConstraintTranspose ΩD c μ] ≤ Cc * retainedLayerOrderThreeNorm ΩD μ)
    (hQ : ∀ μ, p[retainedConstraintTranspose ΩD q μ] ≤ Cq * retainedLayerOrderThreeNorm ΩD μ)
    (hC₃ : ∀ μ, p[retainedConstraintTranspose ΩD c₃ μ] ≤ Cc₃ * retainedLayerOrderThreeNorm ΩD μ)
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J W) ≤ BT * p[W])
    (μ : Rows[ΩD]) :
    p[retainedConstraintTranspose ΩD d₃ μ] ≤ (Cq + Cc₃ + Cd * BT * Cc) * retainedLayerOrderThreeNorm ΩD μ :=
  retainedDivergence_cubic_transpose_le_of_adjoint ΩD (retainedLinearisingHpi hG ΩD V J)
    (retainedLinearisingHpiTranspose hG ΩD V J) (retainedDivergence_Ht_pair hG ΩD V J)
    d d₃ c c₃ q hEq hCd hBT hD hC hQ hC₃ hHt μ


end

end CoreLean.WalkLocal
