module

public import CoreLean.RetainedTripleSetRemainderTranspose
public import CoreLean.RetainedTripleGradientDerivative
public import CoreLean.RetainedTripleLinearisingTranspose
public import CoreLean.RetainedDivergenceFixedCubicTranspose

@[expose] public section

/-! Inversion of the transposed linearising equation on the selected rows. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete ConcretePairing
  SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "p[" w "," A "]" => landauValueNorm w (-3) A
local notation "u[" w "," A "]" => landauValueNorm w (-1) A
local notation "t[" A "]" => ((S.L : ℝ)*u[fun _ => 1,A])
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)
local notation "rowNorm[" Z "]" => retainedTripleLayerOrderThreeNormOn (retainedTripleSetRows Z)

/-- The scaled coordinate norm is the same order-minus-three norm as
the supremum over the rows physically read by the triple. -/
theorem retainedTripleSetLayerOrderThreeNorm_eq (Z : Set Torus) (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (μ : Rows[Z]) :
    retainedTripleSetLayerOrderThreeNorm Z w μ = rowNorm[Z] w μ := by
  have h (M : ℝ) (hM : 0 ≤ M) :
      retainedTripleSetLayerOrderThreeNorm Z w μ ≤ M ↔ rowNorm[Z] w μ ≤ M :=
    (retainedTripleSetLayerOrderThreeNorm_le Z w μ hM).trans
      (retainedTripleLayerOrderThreeNormOn_le (retainedTripleSetRows Z) w hw μ hM).symm
  exact le_antisymm
    ((h _ (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) w μ)).2 le_rfl)
    ((h _ (retainedTripleSetLayerOrderThreeNorm_nonneg Z w hw μ)).1 le_rfl)

def retainedTripleSetQuadraticL (Z : Set Torus) (V : Cfg) : Forms →L[ℂ] Forms →L[ℂ] Rows[Z] :=
  ((C2 S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V).compr₂
    (LinearMap.pi fun c : retainedTripleSetRows Z => LinearMap.proj c.val)).toContinuousBilinearMap

def retainedTripleSetQuadraticDerivative (Z : Set Torus) (V : Cfg) (A : Forms) :
    Forms →L[ℂ] Rows[Z] :=
  (2 : ℂ) • retainedTripleSetQuadraticL Z V A

theorem retainedTripleSetQuadratic_symm (Z : Set Torus) (V : Cfg)
    {ε C₂ C₃ C_Q C_K : ℝ}
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (A B : Forms) : retainedTripleSetQuadratic Z V A B = retainedTripleSetQuadratic Z V B A := by
  funext b
  exact RemainderLink.C2_symm S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V b.val
    (hChart b).analytic_zero.contDiffAt A B



private theorem tripleSet_quadraticDerivative_transpose (Z : Set Torus) {V : Cfg}
    {δ ε C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hCQ : 0 ≤ C_Q) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K) (w : Bp S → ℝ)
    (hw : RetainedAverageWeight S δ w) (A : Forms) (μ : Rows[Z]) :
    p[w,retainedTripleSetConstraintTranspose Z (retainedTripleSetQuadraticDerivative Z V A).toLinearMap μ] ≤
      16 * (N : ℝ) * (2 * C_Q * (retainedAverageWeightLoss S δ)^2 * u[w,A]) *
        rowNorm[Z] (fun _ => 1) μ := by
  have hM := retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) (fun _ => 1) μ
  have hμ := (retainedTripleLayerOrderThreeNormOn_le (retainedTripleSetRows Z) (fun _ => 1) (fun _ => zero_le_one) μ hM).1 le_rfl
  have h := retainedTripleSet_quadratic_transpose_on_form Z hδ hCQ hRM hChart w hw A μ hM hμ
  exact h

/-- The cubic correction's first transpose, with the explicit quadratic
displacement, cubic remainder and implicit derivative terms. -/
theorem retainedTripleSet_cubic_first_transpose (Z : Set Torus) (V : Cfg)
    (H : Rows[Z] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[Z])
    (hAdj : ∀ W ν, wpair (fun b : retainedTripleSetRows Z => b.val.ac^4) ν (Ht W) = pair1 (aC S) (H ν) W)
    (D : Forms → Rows[Z]) (A : Forms) (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedTripleSetRemainder Z V (X - H (D X)))
    {δ ε η C₂ C₃ C_Q C_K BT : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε)
    (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hBT : 0 ≤ BT)
    (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (h1 : RetainedAverageWeight S δ (fun _ => 1))
    (hHt : ∀ X, rowNorm[Z] (fun _ => 1) (Ht X) ≤ BT * p[fun _ => 1,X]) :
    let T := A - H (D A)
    let d₃ := fderiv ℂ (fun X => D X - retainedTripleSetQuadratic Z V X X) A
    let E := retainedAverageWeightLoss S δ
    let C := 16 * (N : ℝ) * (E * (C_K * t[T]))
    let Kq := 16 * (N : ℝ) * (2 * C_Q * E^2 * u[fun _ => 1,T-A])
    let K₃ := 16 * (N : ℝ) * (E * (2 * C_K * t[T]^2 / η))
    t[T] ≤ η / 2 → BT * C ≤ 1/2 → ∀ μ,
      p[fun _ => 1,retainedTripleSetConstraintTranspose Z d₃.toLinearMap μ] ≤
        (Kq + K₃ + (2 * C) * BT * C) * rowNorm[Z] (fun _ => 1) μ := by
  intro T d₃ E C Kq K₃ hT hInv μ
  let R := retainedTripleSetRemainder Z V
  let Q := retainedTripleSetQuadraticL Z V
  let c := fderiv ℂ R T
  let c₃ := fderiv ℂ (retainedTripleSetCubicRemainder Z V) T
  let q := retainedTripleSetQuadraticDerivative Z V (T-A)
  let d := fderiv ℂ D A
  let n₀ : Rows[Z] → ℝ := rowNorm[Z] (fun _ => 1)
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have ht := constraintSize_nonneg T
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM,Nat.cast_nonneg (α := ℝ) S.L]
  have hTε : t[T] ≤ ε := (hT.trans (half_le_self hη.le)).trans hηε
  have hR : AnalyticAt ℂ R T := analyticAt_pi_iff.2 fun b =>
    (hChart b).analytic T _ ht hTε (constraintSize_le_on_support hRM₂ T b.val)
  have hd := retainedDivergence_linearising_derivative_equation_for R H D A hD hR hEq
  have hSym (X Y : Forms) : Q X Y = Q Y X := retainedTripleSetQuadratic_symm Z V hChart X Y
  have hd₃ : ∀ W, d₃ W = q W + c₃ W - c (H (d W)) :=
    retainedDivergence_cubic_derivative_equation_for R Q H D A hSym hD hR hd
  have hRows (ν : Rows[Z]) :=
    retainedTripleSet_remainder_transposes Z hδ hη hηε hCK hRM hChart (fun _ => 1) h1 T hT ν
      (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) (fun _ => 1) ν)
      ((retainedTripleLayerOrderThreeNormOn_le (retainedTripleSetRows Z) (fun _ => 1) (fun _ => zero_le_one) ν
        (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) (fun _ => 1) ν)).1 le_rfl)
  have hdT (ν : Rows[Z]) :
      p[fun _ => 1,retainedTripleSetConstraintTranspose Z d.toLinearMap ν] ≤ (2 * C)*n₀ ν :=
    retained_triple_linearising_transpose_leOn (retainedTripleSetRows Z) H Ht hAdj d.toLinearMap c.toLinearMap hd
      (fun _ => 1) (fun _ => zero_lt_one) hC hBT hInv (fun τ => (hRows τ).1) hHt ν
  exact retainedDivergence_cubic_transpose_le_of_adjointOn (retainedTripleSetRows Z) H Ht hAdj
    d.toLinearMap d₃.toLinearMap c.toLinearMap c₃.toLinearMap q.toLinearMap n₀ hd₃
    (mul_nonneg (by norm_num) hC) hBT hdT (fun ν => (hRows ν).1)
    (tripleSet_quadraticDerivative_transpose Z hδ hCQ hRM hChart (fun _ => 1) h1 (T-A))
    (fun ν => (hRows ν).2) hHt μ

/-- Apply the weighted layer inversion to the actual first and second
derivatives. The cubic bound uses its second-order cancellation. -/
theorem retainedTripleSet_actual_weighted_transposes (Z : Set Torus) (V : Cfg)
    (H : Rows[Z] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[Z])
    (hAdj : ∀ W ν, wpair (fun b : retainedTripleSetRows Z => b.val.ac^4) ν (Ht W) = pair1 (aC S) (H ν) W)
    (D : Forms → Rows[Z]) (A B : Forms) (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedTripleSetRemainder Z V (X - H (D X)))
    {δ ε η C₂ C₃ C_Q C_K BT : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε)
    (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hBT : 0 ≤ BT)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (hSym : ∀ X Y : Forms, retainedTripleSetQuadratic Z V X Y = retainedTripleSetQuadratic Z V Y X)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (h1 : RetainedAverageWeight S δ (fun _ => 1))
    (hHt : ∀ X, rowNorm[Z] w (Ht X) ≤ BT * p[w,X])
    (hHt₀ : ∀ X, rowNorm[Z] (fun _ => 1) (Ht X) ≤ BT * p[fun _ => 1,X]) :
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
    ∀ μ : Rows[Z],
      p[w,retainedTripleSetConstraintTranspose Z d.toLinearMap μ] ≤ 2 * C * rowNorm[Z] w μ ∧
      p[w,retainedTripleSetConstraintTranspose Z (fderiv ℂ (fderiv ℂ D) A B).toLinearMap μ] ≤
        4 * K * rowNorm[Z] (fun _ => 1) μ ∧
      p[w,retainedTripleSetConstraintTranspose Z
        (fderiv ℂ (fderiv ℂ (fun Y => D Y - retainedTripleSetQuadratic Z V Y Y)) A B).toLinearMap μ] ≤
        (2 * (K₃ + Q * BT * C + (2 * C) * BT * K)) * rowNorm[Z] (fun _ => 1) μ := by
  intro T d X E C K Q K₃ hT hInv μ
  let R := retainedTripleSetRemainder Z V
  let R₃ := retainedTripleSetCubicRemainder Z V
  let c := fderiv ℂ R T
  let d₂ := fderiv ℂ (fderiv ℂ D) A B
  let k := fderiv ℂ (fderiv ℂ R) T X
  let k₃ := fderiv ℂ (fderiv ℂ R₃) T X
  let q := retainedTripleSetQuadraticDerivative Z V
  let n₀ : Rows[Z] → ℝ := rowNorm[Z] (fun _ => 1)
  let n : Rows[Z] → ℝ := rowNorm[Z] w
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
    (hChart b).analytic T _ ht hTε (constraintSize_le_on_support hRM₂ T b.val)
  have hd := retainedDivergence_linearising_derivative_equation_for R H D A hD hR hEq
  have hd₂ := retained_triple_linearising_second_equation_for R H D A B hD hR hEq
  have hrow (v : Bp S → ℝ) (hv : RetainedAverageWeight S δ v) (ν : Rows[Z]) :
      p[v,retainedTripleSetConstraintTranspose Z c.toLinearMap ν] ≤ C * rowNorm[Z] v ν := by
    have hM := retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) v ν
    have hν := (retainedTripleLayerOrderThreeNormOn_le (retainedTripleSetRows Z) v (fun y => (hv.1 y).le) ν hM).1 le_rfl
    exact (retainedTripleSet_remainder_transposes Z hδ hη hηε hCK hRM hChart v hv T hTη ν hM hν).1
  have hk (ν : Rows[Z]) :=
    retainedTripleSet_remainder_second_transposes Z hδ hη hηε hCK hRM hChart w hw T X hT ν
      (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) (fun _ => 1) ν)
      ((retainedTripleLayerOrderThreeNormOn_le (retainedTripleSetRows Z) (fun _ => 1) (fun _ => zero_le_one) ν
        (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) (fun _ => 1) ν)).1 le_rfl)
  have hkq : k - q B = k₃ - q (B-X) := by
    have he := retainedTriple_cubic_correction_second_for (retainedTripleSetQuadraticL Z V) R hR hSym X
    change k₃ = k - q X at he
    have hq : q (B-X) = q B - q X := by
      change (2 : ℂ) • retainedTripleSetQuadraticL Z V (B-X) =
        (2 : ℂ) • retainedTripleSetQuadraticL Z V B - (2 : ℂ) • retainedTripleSetQuadraticL Z V X
      rw [map_sub,smul_sub]
    rw [he,hq]
    abel
  have hkq' (ν : Rows[Z]) :
      p[w,retainedTripleSetConstraintTranspose Z (k.toLinearMap - (q B).toLinearMap) ν] ≤ K₃ * n₀ ν := by
    change p[w,retainedTripleSetConstraintTranspose Z (k - q B).toLinearMap ν] ≤ _
    rw [hkq]
    change p[w,retainedTripleSetConstraintTranspose Z (k₃.toLinearMap - (q (B-X)).toLinearMap) ν] ≤ _
    rw [retainedTripleConstraintTransposeOn_sub]
    exact ((retainedTripleValueNorm_sub_le w (fun y => (hw.1 y).le) (-3) _ _).trans
      (add_le_add (hk ν).2 (tripleSet_quadraticDerivative_transpose Z hδ hCQ hRM hChart w hw (B-X) ν))).trans_eq
      (by dsimp only [K₃,n₀]; ring)
  refine ⟨retained_triple_linearising_transpose_leOn (retainedTripleSetRows Z) H Ht hAdj d.toLinearMap c.toLinearMap hd
    w hw.1 hC hBT hInv (hrow w hw) hHt μ,?_,?_⟩
  · exact retained_triple_linearising_second_transpose_leOn (retainedTripleSetRows Z) H Ht hAdj d.toLinearMap c.toLinearMap
      d₂.toLinearMap k.toLinearMap hd hd₂ w hw.1 hC hBT hK hInv (hrow _ h1) hHt₀ (hrow w hw) hHt
      (fun ν => (hk ν).1) μ
  · have he := retainedTriple_cubic_correction_second_for (retainedTripleSetQuadraticL Z V) D hD hSym B
    change fderiv ℂ (fderiv ℂ (fun Y => D Y - retainedTripleSetQuadratic Z V Y Y)) A B =
      d₂ - q B at he
    rw [he]
    exact retained_triple_linearising_cubic_second_transpose_leOn (retainedTripleSetRows Z) H Ht hAdj d.toLinearMap c.toLinearMap
      d₂.toLinearMap k.toLinearMap (q B).toLinearMap hd hd₂ w hw.1 hC hBT hK hQ hK₃ hInv
      (hrow _ h1) hHt₀ (hrow w hw) hHt (fun ν => (hk ν).1)
      (tripleSet_quadraticDerivative_transpose Z hδ hCQ hRM hChart w hw B) hkq' μ

end

end CoreLean.WalkLocal
