module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The derivative of a composite of many families of linear maps

For families `τ_i(p) : C_i → C_{i+1}` of continuous linear maps with `‖τ_i(p)‖ ≤ r` and
`‖τ_i'(p) u‖ ≤ r b_i`, the composites `T_j = τ_{j-1} ⋯ τ_0` satisfy `‖T_j(p)‖ ≤ r^j` and
`‖T_j'(p) u‖ ≤ r^j Σ_{i<j} b_i`.  The norms are those of the normed spaces `C_i`, so the statement
applies to the same operators in several norms.

## Main statements

* `differentiableAt_and_norm_fderiv_seq_comp_le`.
-/

@[expose] public section

open Finset

variable {𝕜 𝕜' P : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup P] [NormedSpace 𝕜 P] {C : ℕ → Type*}
  [∀ i, NormedAddCommGroup (C i)] [∀ i, NormedSpace 𝕜' (C i)] [∀ i, NormedSpace 𝕜 (C i)]
  [∀ i, IsScalarTower 𝕜 𝕜' (C i)] {τ : ∀ i, P → C i →L[𝕜'] C (i + 1)}
  {T : ∀ i, P → C 0 →L[𝕜'] C i} {r : ℝ} {b : ℕ → ℝ} {p : P}

/-- **The bounds of a composite of many families of linear maps**: if `‖τ_i(p)‖ ≤ r` and
`‖τ_i'(p) u‖ ≤ r b_i` for `i < j`, then `T_j = τ_{j-1} ⋯ τ_0` is differentiable,
`‖T_j(p)‖ ≤ r^j` and `‖T_j'(p) u‖ ≤ r^j Σ_{i<j} b_i`. -/
theorem differentiableAt_and_norm_fderiv_seq_comp_le (h0 : T 0 = fun _ ↦ .id 𝕜' (C 0))
    (hT : ∀ i, T (i + 1) = fun q ↦ τ i q ∘L T i q) (u : P) :
    ∀ {j : ℕ}, (∀ i < j, ‖τ i p‖ ≤ r) → (∀ i < j, DifferentiableAt 𝕜 (τ i) p) →
      (∀ i < j, ‖fderiv 𝕜 (τ i) p u‖ ≤ r * b i) →
      DifferentiableAt 𝕜 (T j) p ∧ ‖T j p‖ ≤ r ^ j ∧
        ‖fderiv 𝕜 (T j) p u‖ ≤ r ^ j * ∑ i ∈ range j, b i
  | 0, _, _, _ => by
    rw [h0]
    simpa using ContinuousLinearMap.norm_id_le
  | j + 1, h1, h2, h3 => by
    have hj := j.lt_succ_self
    obtain ⟨hd, hn, hb⟩ := differentiableAt_and_norm_fderiv_seq_comp_le h0 hT u
      (fun i hi ↦ h1 i (hi.trans hj)) (fun i hi ↦ h2 i (hi.trans hj)) fun i hi ↦ h3 i (hi.trans hj)
    have hr : 0 ≤ r := (norm_nonneg _).trans (h1 j hj)
    rw [hT]
    refine ⟨(h2 j hj).clm_comp_restrictScalars hd, ?_,
      (norm_fderiv_clm_comp_restrictScalars_apply_le (h2 j hj) hd u).trans ?_⟩
    · rw [pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (h1 j hj) hn (norm_nonneg _) hr)
    · calc
        _ ≤ r * (r ^ j * ∑ i ∈ range j, b i) + r * b j * r ^ j :=
          add_le_add (mul_le_mul (h1 j hj) hb (norm_nonneg _) hr)
            (mul_le_mul (h3 j hj) hn (norm_nonneg _) ((norm_nonneg _).trans (h3 j hj)))
        _ = r ^ (j + 1) * ∑ i ∈ range (j + 1), b i := by rw [sum_range_succ]; ring
