module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable selection from a countable family of sets

`exists_measurable_index_of_iUnion` chooses an index of a set containing the point and takes
a prescribed value outside the union. The proof applies `measurable_find` to an enumeration.
Stating measurability in terms of fibres avoids choosing a measurable space on the index type.

In [FV] §4 (`sec:flux`, fv:276) the sets are indexed by the possible magnetic flux labels.
-/

@[expose] public section

open Set

/-- A countable family of measurable sets admits a choice of index with measurable fibres,
equal to `i₀` outside the union. The sets may overlap. -/
theorem exists_measurable_index_of_iUnion {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i)) (i₀ : ι) :
    ∃ f : X → ι, (∀ i, MeasurableSet (f ⁻¹' {i})) ∧
      (∀ x ∈ ⋃ i, s i, x ∈ s (f x)) ∧ ∀ x ∉ ⋃ i, s i, f x = i₀ := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let p (x : X) (k : ℕ) := x ∈ s (e k) ∨ x ∉ ⋃ i, s i ∧ e k = i₀
  have hp (x : X) : ∃ k, p x k := by
    by_cases hx : x ∈ ⋃ i, s i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨k, rfl⟩ := he i
      exact ⟨k, Or.inl hi⟩
    · obtain ⟨k, hk⟩ := he i₀
      exact ⟨k, Or.inr ⟨hx, hk⟩⟩
  have hm (k : ℕ) : MeasurableSet {x | p x k} :=
    (hs (e k)).union ((MeasurableSet.iUnion hs).compl.inter (MeasurableSet.const (e k = i₀)))
  refine ⟨fun x ↦ e (Nat.find (hp x)), fun i ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact measurable_find hp hm (Set.to_countable (e ⁻¹' {i})).measurableSet
  · exact (Nat.find_spec (hp x)).resolve_right fun h ↦ h.1 hx
  · exact ((Nat.find_spec (hp x)).resolve_left fun h ↦ hx (mem_iUnion.mpr ⟨_, h⟩)).2
