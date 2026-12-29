module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Two finite sets glued along a third

The finite set which equals `A` in `K` and `B` outside `K`, the `Finset` analogue of `Set.ite`
(`Finset.coe_glueOn`).

A Mathlib candidate, for `Mathlib/Data/Finset/`.

## Main definitions

* `Finset.glueOn K A B`: the elements of `A` in `K` and those of `B` outside `K`.
-/

@[expose] public section

namespace Finset

variable {ι : Type*} [DecidableEq ι] {K A B A' B' : Finset ι} {c : ι}

/-- **The set which equals `A` in `K` and `B` outside `K`**, `Set.ite` for finite sets. -/
def glueOn (K A B : Finset ι) : Finset ι := A ∩ K ∪ B \ K

theorem mem_glueOn : c ∈ glueOn K A B ↔ if c ∈ K then c ∈ A else c ∈ B := by
  by_cases hc : c ∈ K <;> simp [glueOn, hc]

@[simp, norm_cast]
theorem coe_glueOn : (glueOn K A B : Set ι) = (K : Set ι).ite A B := by
  simp [glueOn, Set.ite]

theorem mem_glueOn_of_mem (hc : c ∈ K) : c ∈ glueOn K A B ↔ c ∈ A := by simp [mem_glueOn, hc]

theorem mem_glueOn_of_notMem (hc : c ∉ K) : c ∈ glueOn K A B ↔ c ∈ B := by simp [mem_glueOn, hc]

/-- A set is the gluing of `A` and `B` if it equals `A` in `K` and `B` outside. -/
theorem eq_glueOn (h : ∀ c ∈ K, c ∈ A' ↔ c ∈ A) (h' : ∀ c ∉ K, c ∈ A' ↔ c ∈ B) :
    A' = glueOn K A B := by
  ext c
  by_cases hc : c ∈ K
  · rw [h c hc, mem_glueOn_of_mem hc]
  · rw [h' c hc, mem_glueOn_of_notMem hc]

theorem compl_glueOn [Fintype ι] : (glueOn K A B)ᶜ = glueOn K Aᶜ Bᶜ :=
  eq_glueOn (fun c hc ↦ by simp [mem_glueOn_of_mem hc]) fun c hc ↦ by simp [mem_glueOn_of_notMem hc]

theorem glueOn_union : glueOn K (A ∪ A') (B ∪ B') = glueOn K A B ∪ glueOn K A' B' :=
  .symm <| eq_glueOn (fun c hc ↦ by simp [mem_glueOn_of_mem hc])
    fun c hc ↦ by simp [mem_glueOn_of_notMem hc]

theorem glueOn_mono (hA : A ⊆ A') (hB : B ⊆ B') : glueOn K A B ⊆ glueOn K A' B' :=
  union_subset_union (inter_subset_inter hA Subset.rfl) (sdiff_subset_sdiff hB Subset.rfl)

/-- The two sets are exchanged with `K` and its complement (`Set.ite_compl`). -/
theorem glueOn_compl [Fintype ι] : glueOn Kᶜ B A = glueOn K A B :=
  coe_injective <| by simp [Set.ite_compl]

end Finset
