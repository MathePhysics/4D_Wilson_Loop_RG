module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# `lem:logarithm-walks`: products of rescaled operators

`foldr_smul`: the product of the operators `c_ι A_ι` along a list is the product of the numbers `c_ι` times the
product of the operators `A_ι`; `prod_map_pow`: `∏_ι r^{d_ι} = r^{Σ_ι d_ι}`. The terms of the families of the
proof of `lem:logarithm-walks` at the parameter `s` are such products, with `c_ι = (s/s₀)^{d_ι}`.
-/

namespace CoreLean
namespace LGScale

theorem foldr_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} (c : ι → ℂ)
    (A : ι → E →L[ℂ] E) (l : List ι) :
    l.foldr (fun i T => (c i • A i).comp T) (ContinuousLinearMap.id ℂ E) =
      (l.map c).prod • l.foldr (fun i T => (A i).comp T) (ContinuousLinearMap.id ℂ E) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      List.map_cons, List.prod_cons, List.foldr_cons]

theorem prod_map_pow {M : Type*} [CommMonoid M] {ι : Type*} (r : M) (d : ι → ℕ) (l : List ι) :
    (l.map fun i => r ^ d i).prod = r ^ (l.map d).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

theorem one_le_sum_of_ne_nil {ι : Type*} (d : ι → ℕ) (hd : ∀ i, 1 ≤ d i) {l : List ι} (hl : l ≠ []) :
    1 ≤ (l.map d).sum := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.map_cons, List.sum_cons]
  exact le_add_right (hd a)

end LGScale
end CoreLean
