module

public import CoreLean.RetainedDivergenceFixedAdjointInput

@[expose] public section

/-! Instantiate the two transpose estimates with the actual relative averages. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The physical derivatives of D and D₃ use the three proved remainder
transpose bounds, with no change of the retained layer pairing. -/
theorem retainedDivergence_actual_linearising_transposes_of_adjoint (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W) (V : Cfg) (D : Forms → Rows[ΩD]) (A : Forms)
    {δ r r₃ C₂ C₃ C_Q C_Q' BT : ℝ} (hr₃ : 0 < r₃) (hCQ : 0 ≤ C_Q) (hCQ' : 0 ≤ C_Q') (hBT : 0 ≤ BT)
    (hR : RetainedConstraintRemainderAt ΩD V δ r r₃ C₂ C₃ C_Q C_Q')
    (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedConstraintRemainder ΩD V
      (X - H (D X)))
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (Ht W) ≤ BT * p[W]) :
    let T := A - H (D A)
    let C := 16 * (N : ℝ) * C_Q' * S.L * V[T]
    let Cq := 32 * (N : ℝ) * C_Q * S.L * V[T - A]
    let Cc := (2 * (S.L : ℝ) / r₃) * (16 * N * C_Q' * S.L) * V[T]^2
    (S.L : ℝ) * V[T] < r → (S.L : ℝ) * V[T] ≤ r₃ / 2 → BT * C ≤ 1 / 2 →
    ∀ μ : Rows[ΩD],
    p[retainedConstraintTranspose ΩD (fderiv ℂ D A).toLinearMap μ] ≤
      2 * C * retainedLayerOrderThreeNorm ΩD μ ∧
    p[retainedConstraintTranspose ΩD
      (fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A).toLinearMap μ] ≤
      (Cq + Cc + (2 * C) * BT * C) * retainedLayerOrderThreeNorm ΩD μ := by
  intro T C Cq Cc hr hSmall hInv μ
  let d := fderiv ℂ D A
  let d₃ := fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A
  let c := fderiv ℂ (retainedConstraintRemainder ΩD V) T
  let c₃ := fderiv ℂ (retainedConstraintCubic ΩD V) T
  let q := retainedDivergenceQuadraticDerivative ΩD V (T - A)
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hv := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) T
    positivity
  have hAn := hR.analytic T hr
  have hDiff := retainedDivergence_linearising_derivative_equation ΩD V H D A hD hAn hEq
  have hCbound (z : Rows[ΩD]) : p[retainedConstraintTranspose ΩD c.toLinearMap z] ≤
      C * retainedLayerOrderThreeNorm ΩD z :=
    hR.derivative_transpose_bound T z _ hSmall (norm_nonneg _)
      ((retainedLayerOrderThreeNorm_le ΩD z (norm_nonneg _)).1 le_rfl)
  have hDₜ (z : Rows[ΩD]) : p[retainedConstraintTranspose ΩD d.toLinearMap z] ≤
      2 * C * retainedLayerOrderThreeNorm ΩD z :=
    retainedDivergence_linearising_transpose_le_of_adjoint ΩD H Ht hAdj d.toLinearMap c.toLinearMap
      hDiff hC hBT hInv hCbound hHt z
  have hDbound := retainedDivergence_cubic_derivative_equation ΩD V H D A hR.quadratic_symmetric hD hAn hDiff
  have hC₃bound (z : Rows[ΩD]) : p[retainedConstraintTranspose ΩD c₃.toLinearMap z] ≤
      Cc * retainedLayerOrderThreeNorm ΩD z :=
    hR.third_transpose_bound T z _ hSmall (norm_nonneg _)
      ((retainedLayerOrderThreeNorm_le ΩD z (norm_nonneg _)).1 le_rfl)
  have hQbound (z : Rows[ΩD]) : p[retainedConstraintTranspose ΩD q.toLinearMap z] ≤
      Cq * retainedLayerOrderThreeNorm ΩD z := by
    have h := hR.second_transpose_bound (T - A) z _ (norm_nonneg _)
      ((retainedLayerOrderThreeNorm_le ΩD z (norm_nonneg _)).1 le_rfl)
    have hQ : q.toLinearMap = (2 : ℂ) • LinearMap.pi (fun e : retainedLayerBonds S ΩD =>
        (LinearMap.proj e.val).comp (C2 S (fun _ => True) LogU V (T - A))) := by
      apply LinearMap.ext
      intro W
      funext e
      rfl
    rw [hQ]
    exact h
  exact ⟨hDₜ μ,retainedDivergence_cubic_transpose_le_of_adjoint ΩD H Ht hAdj d.toLinearMap d₃.toLinearMap
    c.toLinearMap c₃.toLinearMap q.toLinearMap hDbound (by positivity) hBT hDₜ hCbound hQbound hC₃bound hHt μ⟩

/-- On the small physical ball the first transpose is linear in the
field size and the cubic transpose is quadratic in that size. -/
theorem retainedDivergence_actual_linearising_transposes_of_size_of_adjoint (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hAdj : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W) (V : Cfg) (D : Forms → Rows[ΩD]) (A : Forms)
    {δ r r₃ C₂ C₃ C_Q C_Q' BT n Cν : ℝ}
    (hr₃ : 0 < r₃) (hCQ : 0 ≤ C_Q) (hCQ' : 0 ≤ C_Q') (hBT : 0 ≤ BT)
    (hR : RetainedConstraintRemainderAt ΩD V δ r r₃ C₂ C₃ C_Q C_Q') (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedConstraintRemainder ΩD V
      (X - H (D X)))
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (Ht W) ≤ BT * p[W]) :
    let T := A - H (D A)
    let K₁ := 16 * (N : ℝ) * C_Q' * S.L
    let Kq := 32 * (N : ℝ) * C_Q * S.L
    let K₃ := (2 * (S.L : ℝ) / r₃) * K₁
    (S.L : ℝ) * V[T] < r → (S.L : ℝ) * V[T] ≤ r₃ / 2 → BT * (K₁ * V[T]) ≤ 1 / 2 →
    V[T] ≤ 3 * n → V[T - A] ≤ Cν * n^2 →
    ∀ μ : Rows[ΩD],
      p[retainedConstraintTranspose ΩD (fderiv ℂ D A).toLinearMap μ] ≤
        (6 * K₁) * n * retainedLayerOrderThreeNorm ΩD μ ∧
      p[retainedConstraintTranspose ΩD
        (fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A).toLinearMap μ] ≤
        (Kq * Cν + 9 * K₃ + 18 * BT * K₁^2) * n^2 * retainedLayerOrderThreeNorm ΩD μ := by
  intro T K₁ Kq K₃ hr hSmall hInv hT hTA μ
  have hT₀ : 0 ≤ V[T] := retainedLinearisingValue_nonneg _ (fun _ => zero_le_one) T
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hKq : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  have h := retainedDivergence_actual_linearising_transposes_of_adjoint ΩD H Ht hAdj V D A
    hr₃ hCQ hCQ' hBT hR hD hEq hHt hr hSmall hInv μ
  have hμ : 0 ≤ retainedLayerOrderThreeNorm ΩD μ := norm_nonneg _
  have h1 : K₁ * V[T] ≤ K₁ * (3 * n) := mul_le_mul_of_nonneg_left hT hK₁
  have h2 : 0 ≤ K₁ * V[T] := mul_nonneg hK₁ hT₀
  refine ⟨?_,?_⟩
  · exact (h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hμ)).trans_eq (by ring)
  · have hEq : (2 * (S.L : ℝ) / r₃) * K₁ * V[T]^2 = K₃ * V[T]^2 := rfl
    have hBound : Kq * V[T - A] + K₃ * V[T]^2 + (2 * (K₁ * V[T])) * BT * (K₁ * V[T]) ≤
        Kq * (Cν * n^2) + K₃ * (3 * n)^2 + (2 * (K₁ * (3 * n))) * BT * (K₁ * (3 * n)) := by
      have hProd : (2 * (K₁ * V[T])) * BT * (K₁ * V[T]) ≤
          (2 * (K₁ * (3 * n))) * BT * (K₁ * (3 * n)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hBT)
          h1 h2 (by positivity [h2.trans h1])
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTA hKq)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀ hT 2) hK₃)) hProd
    exact (h.2.trans (mul_le_mul_of_nonneg_right hBound hμ)).trans_eq (by ring)

theorem retainedDivergence_actual_linearising_transposes (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (D : Forms → Rows[ΩD]) (A : Forms)
    {δ r r₃ C₂ C₃ C_Q C_Q' BT : ℝ} (hr₃ : 0 < r₃) (hCQ : 0 ≤ C_Q) (hCQ' : 0 ≤ C_Q') (hBT : 0 ≤ BT)
    (hR : RetainedConstraintRemainderAt ΩD V δ r r₃ C₂ C₃ C_Q C_Q')
    (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedConstraintRemainder ΩD V
      (X - retainedLinearisingHpi hG ΩD V J (D X)))
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J W) ≤ BT * p[W]) :
    let T := A - retainedLinearisingHpi hG ΩD V J (D A)
    let C := 16 * (N : ℝ) * C_Q' * S.L * V[T]
    let Cq := 32 * (N : ℝ) * C_Q * S.L * V[T - A]
    let Cc := (2 * (S.L : ℝ) / r₃) * (16 * N * C_Q' * S.L) * V[T]^2
    (S.L : ℝ) * V[T] < r → (S.L : ℝ) * V[T] ≤ r₃ / 2 → BT * C ≤ 1 / 2 →
    ∀ μ : Rows[ΩD],
    p[retainedConstraintTranspose ΩD (fderiv ℂ D A).toLinearMap μ] ≤
      2 * C * retainedLayerOrderThreeNorm ΩD μ ∧
    p[retainedConstraintTranspose ΩD
      (fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A).toLinearMap μ] ≤
      (Cq + Cc + (2 * C) * BT * C) * retainedLayerOrderThreeNorm ΩD μ :=
  retainedDivergence_actual_linearising_transposes_of_adjoint ΩD (retainedLinearisingHpi hG ΩD V J)
    (retainedLinearisingHpiTranspose hG ΩD V J) (retainedDivergence_Ht_pair hG ΩD V J)
    V D A hr₃ hCQ hCQ' hBT hR hD hEq hHt

theorem retainedDivergence_actual_linearising_transposes_of_size (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (D : Forms → Rows[ΩD]) (A : Forms)
    {δ r r₃ C₂ C₃ C_Q C_Q' BT n Cν : ℝ}
    (hr₃ : 0 < r₃) (hCQ : 0 ≤ C_Q) (hCQ' : 0 ≤ C_Q') (hBT : 0 ≤ BT)
    (hR : RetainedConstraintRemainderAt ΩD V δ r r₃ C₂ C₃ C_Q C_Q') (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X => retainedConstraintRemainder ΩD V
      (X - retainedLinearisingHpi hG ΩD V J (D X)))
    (hHt : ∀ W, retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J W) ≤ BT * p[W]) :
    let T := A - retainedLinearisingHpi hG ΩD V J (D A)
    let K₁ := 16 * (N : ℝ) * C_Q' * S.L
    let Kq := 32 * (N : ℝ) * C_Q * S.L
    let K₃ := (2 * (S.L : ℝ) / r₃) * K₁
    (S.L : ℝ) * V[T] < r → (S.L : ℝ) * V[T] ≤ r₃ / 2 → BT * (K₁ * V[T]) ≤ 1 / 2 →
    V[T] ≤ 3 * n → V[T - A] ≤ Cν * n^2 →
    ∀ μ : Rows[ΩD],
      p[retainedConstraintTranspose ΩD (fderiv ℂ D A).toLinearMap μ] ≤
        (6 * K₁) * n * retainedLayerOrderThreeNorm ΩD μ ∧
      p[retainedConstraintTranspose ΩD
        (fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A).toLinearMap μ] ≤
        (Kq * Cν + 9 * K₃ + 18 * BT * K₁^2) * n^2 * retainedLayerOrderThreeNorm ΩD μ :=
  retainedDivergence_actual_linearising_transposes_of_size_of_adjoint ΩD (retainedLinearisingHpi hG ΩD V J)
    (retainedLinearisingHpiTranspose hG ΩD V J) (retainedDivergence_Ht_pair hG ΩD V J)
    V D A hr₃ hCQ hCQ' hBT hR hD hEq hHt


end

end CoreLean.WalkLocal
