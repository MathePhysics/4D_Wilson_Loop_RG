module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sums over a finite set which is mapped with bounded fibres

If `φ` maps `t` to `s` with at most `n` points over each point, a sum over `t` whose terms are
bounded by the values at `φ i` of a nonnegative function `g` is at most `n` times the sum of `g`
over `s`.  For constant terms this is Mathlib's `Finset.card_le_mul_card_image_of_maps_to`.

A Mathlib candidate, for `Mathlib/Algebra/Order/BigOperators/Group/Finset.lean`.
-/

public section

namespace Finset

variable {ι κ M : Type*} [DecidableEq κ] [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- **Sums over a set mapped with bounded fibres**: if `φ` maps `t` to `s` with at most `n` points
over each point, `0 ≤ g` on `s` and `f i ≤ g (φ i)` on `t`, then `∑ i ∈ t, f i ≤ n • ∑ x ∈ s, g x`.
In a semiring `n • a` is `n * a` (`nsmul_eq_mul`). -/
theorem sum_le_nsmul_sum_of_card_fiber_le {t : Finset ι} {s : Finset κ} {φ : ι → κ} {f : ι → M}
    {g : κ → M} {n : ℕ} (hg : ∀ x ∈ s, 0 ≤ g x) (hφ : ∀ i ∈ t, φ i ∈ s)
    (hn : ∀ x ∈ s, #{i ∈ t | φ i = x} ≤ n) (hfg : ∀ i ∈ t, f i ≤ g (φ i)) :
    ∑ i ∈ t, f i ≤ n • ∑ x ∈ s, g x := by
  rw [← sum_fiberwise_of_maps_to hφ, ← sum_nsmul]
  refine sum_le_sum fun x hx ↦ ?_
  have hfib : ∀ i ∈ t.filter (φ · = x), f i ≤ g x := fun i hi ↦ by
    obtain ⟨hit, rfl⟩ := mem_filter.1 hi
    exact hfg i hit
  exact (sum_le_card_nsmul _ _ _ hfib).trans (nsmul_le_nsmul_left (hg x hx) (hn x hx))

end Finset
