module

public import CoreLean.RetainedTripleGradientDerivative

@[expose] public section

/-! The first and second trace derivatives for the actual relative constraint. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete ConcretePairing
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "p[" w "," A "]" => landauValueNorm w (-3) A
local notation "u[" w "," A "]" => landauValueNorm w (-1) A
local notation "t[" A "]" => ((S.L : ℝ) * u[fun _ => 1,A])
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

private theorem triple_quadraticDerivative_transpose (ΩD : Set Torus) {V : Cfg}
    {δ ε C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hCQ : 0 ≤ C_Q) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ConstraintRemainderRowBounds V ε C₂ C₃ C_Q C_K) (w : Bp S → ℝ)
    (hw : RetainedAverageWeight S δ w) (A : Forms) (μ : Rows[ΩD]) :
    p[w,retainedConstraintTranspose ΩD (retainedDivergenceQuadraticDerivative ΩD V A).toLinearMap μ] ≤
      16 * (N : ℝ) * (2 * C_Q * (retainedAverageWeightLoss S δ)^2 * u[w,A]) *
        retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ := by
  have hM := retainedTripleLayerOrderThreeNorm_nonneg ΩD (fun _ => 1) μ
  have hμ := (retainedTripleLayerOrderThreeNorm_le ΩD (fun _ => 1) (fun _ => zero_le_one) μ hM).1 le_rfl
  have h := retained_triple_quadratic_transpose_on_form ΩD hδ hCQ hRM hChart w hw A μ hM hμ
  exact h

/-- Apply the weighted layer inversion to the actual first and second
derivatives. The cubic bound uses its second-order cancellation. -/
theorem retained_triple_actual_weighted_transposes (ΩD : Set Torus) (V : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun b : retainedLayerBonds S ΩD => b.val.ac^4) ν (Ht W) = pair1 (aC S) (H ν) W)
    (D : Forms → Rows[ΩD]) (A B : Forms) (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedConstraintRemainder ΩD V (X - H (D X)))
    {δ ε η C₂ C₃ C_Q C_K BT : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε)
    (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hBT : 0 ≤ BT)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hChart : ConstraintRemainderRowBounds V ε C₂ C₃ C_Q C_K)
    (hSym : ∀ X Y : Forms, retainedConstraintQuadratic ΩD V X Y = retainedConstraintQuadratic ΩD V Y X)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (h1 : RetainedAverageWeight S δ (fun _ => 1))
    (hHt : ∀ X, retainedTripleLayerOrderThreeNorm ΩD w (Ht X) ≤ BT * p[w,X])
    (hHt₀ : ∀ X, retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) (Ht X) ≤ BT * p[fun _ => 1,X]) :
    let T := A - H (D A)
    let d := fderiv ℂ D A
    let X := B - H (d B)
    let E := retainedAverageWeightLoss S δ
    let C := 16 * (N : ℝ) * (E * (C_K * t[T]))
    let K := 16 * (N : ℝ) * (2 * C_K * E^2 * u[w,X])
    let Q := 16 * (N : ℝ) * (2 * C_Q * E^2 * u[w,B])
    let K₃ := (16 * (N : ℝ) * ((8 / η) * C_K * E^2 * t[T] * u[w,X])) +
      16 * (N : ℝ) * (2 * C_Q * E^2 * u[w,B - X])
    t[T] ≤ η / 8 → BT * C ≤ 1/2 →
    ∀ μ : Rows[ΩD],
      p[w,retainedConstraintTranspose ΩD d.toLinearMap μ] ≤ 2 * C * retainedTripleLayerOrderThreeNorm ΩD w μ ∧
      p[w,retainedConstraintTranspose ΩD (fderiv ℂ (fderiv ℂ D) A B).toLinearMap μ] ≤
        4 * K * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ ∧
      p[w,retainedConstraintTranspose ΩD
        (fderiv ℂ (fderiv ℂ (fun Y => D Y - retainedConstraintQuadratic ΩD V Y Y)) A B).toLinearMap μ] ≤
        (2 * (K₃ + Q * BT * C + (2 * C) * BT * K)) * retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ := by
  intro T d X E C K Q K₃ hT hInv μ
  let R := retainedConstraintRemainder ΩD V
  let R₃ := retainedConstraintCubic ΩD V
  let c := fderiv ℂ R T
  let d₂ := fderiv ℂ (fderiv ℂ D) A B
  let k := fderiv ℂ (fderiv ℂ R) T X
  let k₃ := fderiv ℂ (fderiv ℂ R₃) T X
  let q := retainedDivergenceQuadraticDerivative ΩD V
  let n₀ := retainedTripleLayerOrderThreeNorm (N := N) ΩD (fun _ => 1)
  let n := retainedTripleLayerOrderThreeNorm (N := N) ΩD w
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have hU (Y : Forms) : 0 ≤ u[w,Y] := retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) Y
  have ht := constraintSize_nonneg T
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity [hU X]
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity [hU B]
  have hK₃ : 0 ≤ K₃ := by dsimp only [K₃]; positivity [hU X,hU (B-X)]
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM,Nat.cast_nonneg (α := ℝ) S.L]
  have hTη : t[T] ≤ η / 2 := hT.trans (by linarith only [hη])
  have hTε : t[T] ≤ ε := (hTη.trans (half_le_self hη.le)).trans hηε
  have hR : AnalyticAt ℂ R T := analyticAt_pi_iff.2 fun b =>
    hChart.analytic b.val T _ ht hTε (constraintSize_le_on_support hRM₂ T b.val)
  have hd := retainedDivergence_linearising_derivative_equation ΩD V H D A hD hR hEq
  have hd₂ := retained_triple_linearising_second_equation ΩD V H D A B hD hR hEq
  have hrow (v : Bp S → ℝ) (hv : RetainedAverageWeight S δ v) (ν : Rows[ΩD]) :
      p[v,retainedConstraintTranspose ΩD c.toLinearMap ν] ≤ C * retainedTripleLayerOrderThreeNorm ΩD v ν := by
    have hM := retainedTripleLayerOrderThreeNorm_nonneg ΩD v ν
    have hν := (retainedTripleLayerOrderThreeNorm_le ΩD v (fun y => (hv.1 y).le) ν hM).1 le_rfl
    exact (retained_triple_remainder_transposes ΩD hδ hη hηε hCK hRM hChart v hv T hTη ν hM hν).1
  have hk (ν : Rows[ΩD]) :=
    retained_triple_remainder_second_transposes ΩD hδ hη hηε hCK hRM hChart w hw T X hT ν
      (retainedTripleLayerOrderThreeNorm_nonneg ΩD (fun _ => 1) ν)
      ((retainedTripleLayerOrderThreeNorm_le ΩD (fun _ => 1) (fun _ => zero_le_one) ν
        (retainedTripleLayerOrderThreeNorm_nonneg ΩD (fun _ => 1) ν)).1 le_rfl)
  have hkq : k - q B = k₃ - q (B-X) := by
    have he := retainedTriple_cubic_correction_second ΩD V R hR hSym X
    change k₃ = k - q X at he
    have hq : q (B-X) = q B - q X := by
      change (2 : ℂ) • retainedConstraintQuadraticL ΩD V (B-X) =
        (2 : ℂ) • retainedConstraintQuadraticL ΩD V B - (2 : ℂ) • retainedConstraintQuadraticL ΩD V X
      rw [map_sub,smul_sub]
    rw [he,hq]
    abel
  have hkq' (ν : Rows[ΩD]) :
      p[w,retainedConstraintTranspose ΩD (k.toLinearMap - (q B).toLinearMap) ν] ≤ K₃ * n₀ ν := by
    change p[w,retainedConstraintTranspose ΩD (k - q B).toLinearMap ν] ≤ _
    rw [hkq]
    change p[w,retainedConstraintTranspose ΩD (k₃.toLinearMap - (q (B-X)).toLinearMap) ν] ≤ _
    rw [retainedTripleConstraintTranspose_sub]
    exact ((retainedTripleValueNorm_sub_le w (fun y => (hw.1 y).le) (-3) _ _).trans
      (add_le_add (hk ν).2 (triple_quadraticDerivative_transpose ΩD hδ hCQ hRM hChart w hw (B-X) ν))).trans_eq
      (by dsimp only [K₃,n₀]; ring)
  refine ⟨retained_triple_linearising_transpose_le ΩD H Ht hAdj d.toLinearMap c.toLinearMap hd
    w hw.1 hC hBT hInv (hrow w hw) hHt μ,?_,?_⟩
  · exact retained_triple_linearising_second_transpose_le ΩD H Ht hAdj d.toLinearMap c.toLinearMap
      d₂.toLinearMap k.toLinearMap hd hd₂ w hw.1 hC hBT hK hInv (hrow _ h1) hHt₀ (hrow w hw) hHt
      (fun ν => (hk ν).1) μ
  · have he := retainedTriple_cubic_correction_second ΩD V D hD hSym B
    rw [he]
    exact retained_triple_linearising_cubic_second_transpose_le ΩD H Ht hAdj d.toLinearMap c.toLinearMap
      d₂.toLinearMap k.toLinearMap (q B).toLinearMap hd hd₂ w hw.1 hC hBT hK hQ hK₃ hInv
      (hrow _ h1) hHt₀ (hrow w hw) hHt (fun ν => (hk ν).1)
      (triple_quadraticDerivative_transpose ΩD hδ hCQ hRM hChart w hw B) hkq' μ

end

end CoreLean.WalkLocal
