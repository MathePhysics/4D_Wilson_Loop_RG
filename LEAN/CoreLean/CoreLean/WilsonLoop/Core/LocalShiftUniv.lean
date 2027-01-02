module

public import CoreLean.WilsonLoop.Core.TwoLocalSequences

/-!
# The local shift whose new domain is the whole torus

## Main definitions and statements

* `SeqDom.IsLocalShift.univ`: the local shift of a sequence of domains whose domain at run B's
  index one is the whole torus, so that the extra shell is empty.
* `SeqDom.exists_isLocalShift_univ`: such a shift exists.

## References

Supplement `def:two-local-sequences`(i), `def:equal-data` (the global example).
-/

@[expose] public section

noncomputable section

namespace CoreLean.Lattices.SeqDom

open Set

/-- **The local shift with an empty extra shell** (Supplement `def:two-local-sequences`(i), the
global example of `def:equal-data`): run B has the whole torus at its index one, `Ω^B_1 = 𝕋`, and
`Ω^B_{n+1} = Ω^A_n` for `n ≥ 1`. The cells of B's new scale cover the torus, and the separation
condition is empty. -/
def IsLocalShift.univ (S : SeqDom) : S.IsLocalShift where
  E := Set.univ
  sub := subset_univ _
  cells := by
    refine ⟨_, Subset.rfl, (univ_subset_iff.mp fun z _ ↦ ?_).symm⟩
    have hM : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
    obtain ⟨y, hy, hz⟩ := cells_cover (mul_pos hM (sp_pos (k := S.k) S.Lpos 0)) z
    exact mem_iUnion₂.mpr ⟨y, hy, hz⟩
  sep _ h := by simp at h

@[simp] theorem IsLocalShift.univ_E (S : SeqDom) : (IsLocalShift.univ S).E = Set.univ := rfl

/-- The global example of Supplement `def:equal-data` has an empty extra shell. -/
theorem exists_isLocalShift_univ (S : SeqDom) : ∃ s : S.IsLocalShift, s.E = Set.univ :=
  ⟨_, IsLocalShift.univ_E S⟩

end CoreLean.Lattices.SeqDom
