module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Basic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Mul

@[expose] public section

/-!
# The ordered product with fixed factors interleaved

For elements `T_0, …, T_n` of a normed algebra `A`, the map
`(a_1, …, a_n) ↦ T_0 a_1 T_1 a_2 ⋯ a_n T_n` is continuous multilinear
(`ContinuousMultilinearMap.mkPiAlgebraFinInterleave`), of norm at most `Π_j ‖T_j‖`.  For `T = 1`
it is Mathlib's `ContinuousMultilinearMap.mkPiAlgebraFin`.

In [WL] it is the ordered product along an arc of a loop in which the transports `T_j` of the
arcs between the insertions alternate with the insertions `a_j`; its bound by the product of the
norms is the remark after `lem:word-norm`, and the words of the loops are its normalised traces.

## Main definitions

* `ContinuousMultilinearMap.mkPiAlgebraFinInterleave`: `(a_j)_j ↦ T_0 a_1 T_1 ⋯ a_n T_n`.

## Main statements

* `ContinuousMultilinearMap.mkPiAlgebraFinInterleave_apply`:
  the value `T_0 Π_j (a_j T_{j+1})`.
* `ContinuousMultilinearMap.norm_mkPiAlgebraFinInterleave_le`: the norm is at most `Π_j ‖T_j‖`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(c) and the remark after
  `lem:word-norm`.
-/

open Finset

namespace ContinuousMultilinearMap

variable (𝕜 : Type*) {A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  {n : ℕ}

/-- **The ordered product with the fixed factors `T_0, …, T_n` interleaved**:
`(a_1, …, a_n) ↦ T_0 a_1 T_1 a_2 ⋯ a_n T_n`, a continuous multilinear map. -/
noncomputable def mkPiAlgebraFinInterleave (T : Fin (n + 1) → A) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ A) A :=
  ((ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 (n + 1) A).curryLeft (T 0)).compContinuousLinearMap
    fun j ↦ (ContinuousLinearMap.mul 𝕜 A).flip (T j.succ)

variable {𝕜}

/-- The interleaved product is `T_0 Π_j (a_j T_{j+1})`, the product in the order of the
indices. -/
theorem mkPiAlgebraFinInterleave_apply (T : Fin (n + 1) → A) (a : Fin n → A) :
    mkPiAlgebraFinInterleave 𝕜 T a = T 0 * (List.ofFn fun j ↦ a j * T j.succ).prod := by
  simp [mkPiAlgebraFinInterleave, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

/-- Without variables the interleaved product is `T_0`. -/
@[simp]
theorem mkPiAlgebraFinInterleave_apply_zero (T : Fin 1 → A) (a : Fin 0 → A) :
    mkPiAlgebraFinInterleave 𝕜 T a = T 0 := by
  simp [mkPiAlgebraFinInterleave_apply]

/-- **The interleaved product has norm at most `Π_j ‖T_j‖`.** -/
theorem norm_mkPiAlgebraFinInterleave_le (T : Fin (n + 1) → A) :
    ‖mkPiAlgebraFinInterleave 𝕜 T‖ ≤ ∏ j, ‖T j‖ := by
  rw [Fin.prod_univ_succ]
  refine (norm_compContinuousLinearMap_le _ _).trans <|
    mul_le_mul ?_ (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
      ContinuousLinearMap.opNorm_mul_flip_apply_le 𝕜 _) (prod_nonneg fun _ _ ↦ norm_nonneg _)
      (norm_nonneg _)
  exact (norm_curryLeft_apply_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) norm_mkPiAlgebraFin_succ_le)

end ContinuousMultilinearMap
