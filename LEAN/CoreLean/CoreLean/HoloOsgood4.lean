module

public import CoreLean.HoloOsgood3

@[expose] public section

/-! # Holomorphic maps of several variables are analytic, IV: the monomials as multilinear maps

For `α ∈ ℕⁿ` with `|α| = k`, the list `idxList α` of length `k` lists each index `i` with the multiplicity `α_i`, and the
continuous multilinear map `monoMap α` of `k` vectors of `ℂⁿ`, `(v_1, …, v_k) ↦ Π_m (v_m)_{j(m)}` with `j` the list,
has the diagonal `y ↦ Π_i y_i^{α_i}` (`monoMap_diag`) and the norm at most `1` (`norm_monoMap_le`).
* `idxList`, `idxList_length`, `monoMap`, `monoMap_diag`, `norm_monoMap_le`. -/

open Complex Set MeasureTheory Metric
open scoped Real

noncomputable section

namespace CoreLean
namespace HoloOsgood

/-- The indices `i` with the multiplicities `α_i`. -/
def idxList {n : ℕ} (α : Fin n → ℕ) : List (Fin n) := (List.finRange n).flatMap fun i => List.replicate (α i) i

lemma idxList_length {n : ℕ} (α : Fin n → ℕ) : (idxList α).length = ∑ i, α i := by
  simp only [idxList, List.length_flatMap, List.length_replicate]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- **The monomial `y^α` as a continuous multilinear map** of `k = |α|` vectors. -/
def monoMap {n : ℕ} (α : Fin n → ℕ) (k : ℕ) (hk : (idxList α).length = k) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin n → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
    fun m => ContinuousLinearMap.proj ((idxList α).get (Fin.cast hk.symm m))

lemma monoMap_diag {n : ℕ} (α : Fin n → ℕ) (k : ℕ) (hk : (idxList α).length = k) (y : Fin n → ℂ) :
    monoMap α k hk (fun _ => y) = ∏ i, y i ^ α i := by
  subst hk
  simp only [monoMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.proj_apply, Fin.cast_eq_self]
  have e : List.ofFn (fun m : Fin (idxList α).length => y ((idxList α).get m)) = (idxList α).map y := by
    rw [List.ofFn_comp', List.ofFn_get]
  have key : ∀ L : List (Fin n), ((L.flatMap fun i => List.replicate (α i) i).map y).prod =
      (L.map fun i => y i ^ α i).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate, List.prod_replicate,
        List.map_cons, List.prod_cons]
  rw [e, idxList, key, ← List.ofFn_eq_map, List.prod_ofFn]

lemma norm_monoMap_le {n : ℕ} (α : Fin n → ℕ) (k : ℕ) (hk : (idxList α).length = k) : ‖monoMap α k hk‖ ≤ 1 := by
  unfold monoMap
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ ≤ 1 :=
    (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le).trans (by simp)
  have h2 : ∏ m : Fin k, ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
      ((idxList α).get (Fin.cast hk.symm m))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul, ContinuousLinearMap.proj_apply]; exact norm_le_pi_norm v _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end HoloOsgood
end CoreLean
