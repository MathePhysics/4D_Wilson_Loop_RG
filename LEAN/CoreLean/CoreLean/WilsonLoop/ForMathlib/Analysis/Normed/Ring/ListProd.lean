module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic

/-!
# Norm bounds for ordered products in a seminormed ring
-/

@[expose] public section

namespace List

variable {R : Type*} [SeminormedRing R]

/-- A product of factors of norm at most `1` has norm at most `1`. -/
theorem norm_prod_le_one [NormOneClass R] {l : List R} (h : ∀ W ∈ l, ‖W‖ ≤ 1) :
    ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons W l ih =>
    simp only [mem_cons, forall_eq_or_imp] at h
    rw [prod_cons]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (ih h.2)).trans h.1)

/-- **Two products of factors of norm at most `1` along the same list differ by at most the sum of
the differences of the factors**, in every seminormed ring with `‖1‖ = 1`: the noncommutative form
of `Finset.norm_prod_sub_prod_le`.  Upstream's `CoreLean.DataExtensionArith.norm_list_prod_sub_le`
is the case of a list of pairs in a normed ring, and `CoreLean.DataExtensionArith.plaquette_four`
its case of four factors, the bound `4t` for the plaquettes. -/
theorem norm_prod_map_sub_prod_map_le [NormOneClass R] {β : Type*} (l : List β) {f g : β → R}
    (hf : ∀ b ∈ l, ‖f b‖ ≤ 1) (hg : ∀ b ∈ l, ‖g b‖ ≤ 1) :
    ‖(l.map f).prod - (l.map g).prod‖ ≤ (l.map fun b ↦ ‖f b - g b‖).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [mem_cons, forall_eq_or_imp] at hf hg
    have hG : ‖(l.map g).prod‖ ≤ 1 :=
      norm_prod_le_one fun W hW ↦ by obtain ⟨c, hc, rfl⟩ := mem_map.1 hW; exact hg.2 c hc
    rw [map_cons, map_cons, map_cons, prod_cons, prod_cons, sum_cons]
    calc ‖f b * (l.map f).prod - g b * (l.map g).prod‖
        = ‖(f b - g b) * (l.map g).prod + f b * ((l.map f).prod - (l.map g).prod)‖ := by
          congr 1
          noncomm_ring
      _ ≤ ‖f b - g b‖ * ‖(l.map g).prod‖ + ‖f b‖ * ‖(l.map f).prod - (l.map g).prod‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖f b - g b‖ + (l.map fun b ↦ ‖f b - g b‖).sum :=
          add_le_add (mul_le_of_le_one_right (norm_nonneg _) hG)
            ((mul_le_of_le_one_left (norm_nonneg _) hf.1).trans (ih hf.2 hg.2))

end List
