module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Bloch

/-!
# The sum of a function in an isotypic component

## Main statements

* `Representation.sum_eq_zero_of_mem_isotypic`: a function on a finite set with an action of an
  additive group, which transforms by a nontrivial character, has sum `0`.
-/

@[expose] public section

open Finset

namespace Representation

/-- **The sum of a function which transforms by a nontrivial character
vanishes.** -/
theorem sum_eq_zero_of_mem_isotypic {H X V : Type*} [AddCommGroup H]
    [AddAction H X] [Fintype X] [AddCommGroup V] [Module ℂ V] {χ : AddChar H ℂ} (hχ : χ ≠ 0)
    {f : X → V} (hf : f ∈ (translation ℂ V H X).isotypic χ) : ∑ x, f x = 0 := by
  obtain ⟨g, hg⟩ := AddChar.ne_zero_iff.1 hχ
  have h : ∑ x, f (g +ᵥ x) = χ g • ∑ x, f x := by
    rw [smul_sum]
    exact sum_congr rfl fun x _ ↦ congrFun (hf g) x
  rw [show ∑ x, f (g +ᵥ x) = ∑ x, f x from Equiv.sum_comp (AddAction.toPerm g) f] at h
  refine (smul_eq_zero.1 (show (χ g - 1) • ∑ x, f x = 0 by
    rw [sub_smul, one_smul, ← h, sub_self])).resolve_left (sub_ne_zero.2 hg)

end Representation
