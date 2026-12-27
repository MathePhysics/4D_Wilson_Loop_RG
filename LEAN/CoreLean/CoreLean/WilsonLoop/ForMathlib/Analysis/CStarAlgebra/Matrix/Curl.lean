module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.HilbertSchmidt
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.Curl
public import Mathlib.Tactic.Positivity.Finset

/-!
# The `L²` operator norm of the curl matrix and of the factor of a form of the curl

For a vector `v : n → 𝕜`, the Gram matrix `d̂ᴴ d̂ = 2 (|v|² - v vᴴ)` of the curl matrix
`d̂ = Matrix.curlMatrix v` has `L²` operator norm at most `2 · card n · (card n + 1) · |v|²`, and
the factor `Matrix.curlFactor r a v` of a form `r` of the curl differs from `a` by at most
`card n · (card n + 1) · ‖r - a · ½ d̂ᴴ d̂‖ / |v|²`.  This is the last step of the proof of
Supplement `S-prop:bare-polarisation` (Step 5): a bound `O(|ξ|²)` on `Ψ_0 - c ln(1/|ξ|²) d̂^* d̂`
bounds `R_0 = Ψ̃_0 - c ln(1/|ξ|²)`, since `|v(ξ)|² ≥ (4/π²) |ξ|²`.

## Main statements

* `Matrix.l2_opNorm_conjTranspose_curlMatrix_mul_curlMatrix_le`:
  `‖d̂ᴴ d̂‖ ≤ 2 · card n · (card n + 1) · Σ_μ ‖v_μ‖²`.
* `Matrix.l2_opNorm_curlFactor_sub_smul_one_le`:
  `‖curlFactor r a v - a‖ · Σ_μ ‖v_μ‖² ≤ card n · (card n + 1) · ‖r - a · ½ d̂ᴴ d̂‖`.

## Implementation notes

The constants are not optimal (`‖d̂ᴴ d̂‖ = 2 |v|²`, `d̂ᴴ d̂` being `2 |v|²` times a projection);
they come from the entrywise bound `Matrix.l2_opNorm_le_of_apply_eq_ite_sum_sub`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

omit [DecidableEq n] in
/-- `vᴴ v = Σ_μ ‖v_μ‖²`, as an element of `𝕜`. -/
theorem star_dotProduct_self_eq_sum_norm_sq (v : n → 𝕜) :
    star v ⬝ᵥ v = ((∑ μ, ‖v μ‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum,
    RCLike.ofReal_pow]

/-- **The `L²` operator norm of the Gram matrix of the curl matrix**:
`‖d̂ᴴ d̂‖ ≤ 2 · card n · (card n + 1) · Σ_μ ‖v_μ‖²`, from `d̂ᴴ d̂ = 2 (|v|² - v vᴴ)`
(`conjTranspose_curlMatrix_mul_curlMatrix`) and the entrywise bound. -/
theorem l2_opNorm_conjTranspose_curlMatrix_mul_curlMatrix_le (v : n → 𝕜) :
    ‖(curlMatrix v)ᴴ * curlMatrix v‖ ≤
      Fintype.card n * (Fintype.card n + 1) * (2 * ∑ μ, ‖v μ‖ ^ 2) := by
  have hle (μ : n) : ‖v μ‖ ^ 2 ≤ ∑ ν, ‖v ν‖ ^ 2 :=
    Finset.single_le_sum (f := fun ν ↦ ‖v ν‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ μ)
  refine l2_opNorm_le_of_apply_eq_ite_sum_sub (X := fun _ μ ↦ 2 * (star (v μ) * v μ))
    (Y := fun a b ↦ 2 * (v a * star (v b))) (fun a b ↦ ?_) (fun a μ ↦ ?_) (fun a b ↦ ?_)
  · exact conjTranspose_curlMatrix_mul_curlMatrix_apply v a b
  · rw [norm_mul, norm_mul, norm_star, RCLike.norm_two, ← sq]
    exact mul_le_mul_of_nonneg_left (hle μ) zero_le_two
  · rw [norm_mul, norm_mul, norm_star, RCLike.norm_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    nlinarith [hle a, hle b, sq_nonneg (‖v a‖ - ‖v b‖)]

/-- **The factor of a form of the curl is close to `a` when the form is close to `a` times the
Gram form**: for `|v|² ≠ 0`,
`‖curlFactor r a v - a‖ · Σ_μ ‖v_μ‖² ≤ card n · (card n + 1) · ‖r - a · ½ d̂ᴴ d̂‖`, from
`curlFactor r a v - a = (2 |v|⁴)⁻¹ d̂ (r - a · ½ d̂ᴴ d̂) d̂ᴴ` (`curlFactor_sub_smul_one`) and
`‖d̂‖² = ‖d̂ᴴ d̂‖` (Supplement `S-prop:bare-polarisation`, Step 5). -/
theorem l2_opNorm_curlFactor_sub_smul_one_le (r : Matrix n n 𝕜) (a : 𝕜) {v : n → 𝕜}
    (hv : star v ⬝ᵥ v ≠ 0) :
    ‖curlFactor r a v - a • 1‖ * ∑ μ, ‖v μ‖ ^ 2 ≤
      Fintype.card n * (Fintype.card n + 1) *
        ‖r - a • ((2⁻¹ : 𝕜) • ((curlMatrix v)ᴴ * curlMatrix v))‖ := by
  set S := ∑ μ, ‖v μ‖ ^ 2
  set X := r - a • ((2⁻¹ : 𝕜) • ((curlMatrix v)ᴴ * curlMatrix v))
  have hs : star v ⬝ᵥ v = (S : 𝕜) := star_dotProduct_self_eq_sum_norm_sq v
  have hS : 0 < S := by
    refine lt_of_le_of_ne (by positivity) fun h ↦ hv ?_
    rw [hs, ← h, RCLike.ofReal_zero]
  -- `‖d̂ X d̂ᴴ‖ ≤ ‖d̂‖² ‖X‖ = ‖d̂ᴴ d̂‖ ‖X‖`
  have hd : ‖curlMatrix v * X * (curlMatrix v)ᴴ‖ ≤
      Fintype.card n * (Fintype.card n + 1) * (2 * S) * ‖X‖ := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    calc ‖curlMatrix v * X‖ * ‖curlMatrix v‖ ≤ ‖curlMatrix v‖ * ‖X‖ * ‖curlMatrix v‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖(curlMatrix v)ᴴ * curlMatrix v‖ * ‖X‖ := by
          rw [l2_opNorm_conjTranspose_mul_self]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (l2_opNorm_conjTranspose_curlMatrix_mul_curlMatrix_le v) (norm_nonneg _)
  rw [curlFactor_sub_smul_one r a hv, norm_smul, hs, norm_inv, norm_mul, RCLike.norm_two,
    norm_pow, RCLike.norm_ofReal, abs_of_pos hS]
  calc (2 * S ^ 2)⁻¹ * ‖curlMatrix v * X * (curlMatrix v)ᴴ‖ * S
      ≤ (2 * S ^ 2)⁻¹ * (Fintype.card n * (Fintype.card n + 1) * (2 * S) * ‖X‖) * S := by
        gcongr
    _ = Fintype.card n * (Fintype.card n + 1) * ‖X‖ := by
        field_simp

end Matrix
