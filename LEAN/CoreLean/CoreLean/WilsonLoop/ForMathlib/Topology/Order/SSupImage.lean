module

public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Suprema of images of finite sets

The supremum of the image of a set under a function: its subadditivity and homogeneity in the
function (for real functions), and its continuity in a parameter when the set is finite.

## Main statements

* `Set.setOf_exists_and_eq`, `Set.setOf_exists_mem_and_eq`: `{b | ∃ a, P a ∧ b = g a}` is the image
  `g '' {a | P a}`.
* `Real.sSup_image_le_add`: `sup_s g ≤ sup_s g₁ + sup_s g₂` if `g ≤ g₁ + g₂` on `s`, with `g₁`, `g₂`
  nonnegative and bounded above on `s`.
* `Real.sSup_image_const_mul`: `sup_s (c g) = c sup_s g` for `c ≥ 0`.
* `Set.Finite.continuous_sSup_image`: `x ↦ sup_{a ∈ s} g a x` is continuous if `s` is finite and
  each `g a` is continuous.
-/

@[expose] public section

/-- The set `{b | ∃ a, P a ∧ b = g a}` is the image of `{a | P a}` under `g`. -/
theorem Set.setOf_exists_and_eq {α β : Type*} (P : α → Prop) (g : α → β) :
    {b | ∃ a, P a ∧ b = g a} = g '' {a | P a} :=
  Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- The set `{b | ∃ a ∈ s, b = g a}` is the image of `s` under `g`. -/
theorem Set.setOf_exists_mem_and_eq {α β : Type*} (s : Set α) (g : α → β) :
    {b | ∃ a ∈ s, b = g a} = g '' s :=
  Set.setOf_exists_and_eq (· ∈ s) g

namespace Real

variable {α : Type*} {s : Set α}

/-- **The supremum of a function bounded by a sum is at most the sum of the suprema**, the two
summands being nonnegative and bounded above on the set. -/
theorem sSup_image_le_add {g g₁ g₂ : α → ℝ} (hb₁ : BddAbove (g₁ '' s)) (hb₂ : BddAbove (g₂ '' s))
    (h₁ : ∀ a ∈ s, 0 ≤ g₁ a) (h₂ : ∀ a ∈ s, 0 ≤ g₂ a) (h : ∀ a ∈ s, g a ≤ g₁ a + g₂ a) :
    sSup (g '' s) ≤ sSup (g₁ '' s) + sSup (g₂ '' s) := by
  refine Real.sSup_le (Set.forall_mem_image.2 fun a ha ↦ (h a ha).trans (add_le_add
    (le_csSup hb₁ (Set.mem_image_of_mem _ ha)) (le_csSup hb₂ (Set.mem_image_of_mem _ ha))))
    (add_nonneg ?_ ?_)
  · exact Real.sSup_nonneg (Set.forall_mem_image.2 h₁)
  · exact Real.sSup_nonneg (Set.forall_mem_image.2 h₂)

/-- **The supremum is homogeneous**: `sup_s (c g) = c sup_s g` for `c ≥ 0`. -/
theorem sSup_image_const_mul {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) :
    sSup ((fun a ↦ c * g a) '' s) = c * sSup (g '' s) := by
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc, ← Set.image_smul, Set.image_image]
  rfl

end Real

/-- **The supremum over a finite set of continuous functions is continuous.** -/
theorem Set.Finite.continuous_sSup_image {α X L : Type*} [TopologicalSpace X]
    [ConditionallyCompleteLinearOrder L] [TopologicalSpace L] [OrderTopology L] {s : Set α}
    (hs : s.Finite) {g : α → X → L} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous fun x ↦ sSup ((g · x) '' s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simpa using continuous_const
  simp_rw [← Finset.sup'_eq_csSup_image t hne]
  exact Continuous.finset_sup'_apply hne hg
