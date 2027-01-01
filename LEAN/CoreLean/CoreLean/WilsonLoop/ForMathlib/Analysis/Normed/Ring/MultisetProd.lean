module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Norm bounds for multiset products

* `Multiset.norm_prod_map_le` multiplies the bounds on the individual factors, counting
  repetitions as in Supplement `prop:dressed-loops-two-runs`.
* `Multiset.mul_norm_prod_map_le` uses a bound with a multiplier at one occurrence of
  a factor, as in [WL] `eq:operation-root`.
-/

public section

namespace Multiset

variable {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]

/-- The norm of a product is bounded by the product of bounds on its factors, including
repetitions, as needed in Supplement `prop:dressed-loops-two-runs`. -/
theorem norm_prod_map_le (s : Multiset ι) {x : ι → R} {h : ι → ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ h i) :
    ‖(s.map x).prod‖ ≤ (s.map h).prod := by
  refine le_trans ?_ (prod_map_le_prod_map₀ (fun i ↦ ‖x i‖) h (fun _ _ ↦ norm_nonneg _) hx)
  rcases s with ⟨l⟩
  simpa using! (l.map x).norm_prod_le

end Multiset

/-- If the factors of a product are bounded by `w` and one of them still is after multiplication
by `t`, then `t` times the norm of the product is at most the product of the bounds. The factor is
taken at one occurrence only (the removal of the multiplier in [WL] `eq:operation-root`). -/
theorem Multiset.mul_norm_prod_map_le {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {s : Multiset ι} {x : ι → R} {w : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i ∈ s, ‖x i‖ ≤ w i)
    {i : ι} (hi : i ∈ s) (hxi : t * ‖x i‖ ≤ w i) :
    t * ‖(s.map x).prod‖ ≤ (s.map w).prod := by
  obtain ⟨s, rfl⟩ := exists_cons_of_mem hi
  simp only [map_cons, prod_cons]
  calc
    t * ‖x i * (s.map x).prod‖ ≤ t * (‖x i‖ * ‖(s.map x).prod‖) := by gcongr; exact norm_mul_le _ _
    _ = t * ‖x i‖ * ‖(s.map x).prod‖ := (mul_assoc _ _ _).symm
    _ ≤ w i * (s.map w).prod :=
      mul_le_mul hxi (s.norm_prod_map_le fun j hj ↦ hx j (mem_cons_of_mem hj)) (norm_nonneg _)
        ((norm_nonneg _).trans (hx i hi))
