module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Logic.Equiv.Set

/-!
# Splitting a sum along an injection

`Function.Injective.hasSum_iff_sum_elim` reindexes the terms on the range of an injection
and extends the remaining terms by zero. The two parts need not be summable separately.

This is the split by production step in [WL] `eq:deviation-recursion`.
-/

@[expose] public section

/-- Split a family into its pullback along an injection and the indicator of the
complement of the range, preserving all sums ([WL] `eq:deviation-recursion`). -/
theorem Function.Injective.hasSum_iff_sum_elim {α β M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {e : α → β} (he : Function.Injective e) (f : β → M) {b : M} :
    HasSum f b ↔ HasSum (Sum.elim (f ∘ e) ((Set.range e)ᶜ.indicator f)) b := by
  classical
  let R := Set.range e
  -- First split off the range, then include its complement into β.
  let p := ((Equiv.ofInjective e he).sumCongr (Equiv.refl ↥Rᶜ)).trans (Equiv.Set.sumCompl R)
  have hj : Function.Injective (Sum.map (@id α) (Subtype.val : ↥Rᶜ → β)) :=
    Function.injective_id.sumMap Subtype.val_injective
  rw [← p.hasSum_iff, ← hj.hasSum_iff]
  · apply Iff.of_eq
    congr 1
    funext i
    cases i with
    | inl a => rfl
    | inr b => exact (Set.indicator_of_mem b.property f).symm
  · rintro (a | b) hi
    · exact (hi ⟨.inl a, rfl⟩).elim
    · exact Set.indicator_of_notMem (fun hb ↦ hi ⟨.inr ⟨b, hb⟩, rfl⟩) f
