module

public import CoreLean.TacticBase
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! # `lem:remainder-local`(i), RL6c-1: the terms of the expansions regrouped by their unions

The proof of `lem:remainder-local`(i): "The sums over the cubes, the unions `Y₀` … are finite on the torus …; so
`Σ_Y𝐕_g(Y) = E_g − T₂E_g`". For every cube `□` the expansion of `eq:parameter-localisation` is a sum over the sets `σ`
of cells disjoint from the centre `Y_c(□)`; the term of `σ` is assigned to the union `Y = Y_c(□) ∪ σ`, and the map
`σ ↦ Y_c(□) ∪ σ` is injective on these sets (`regroup`). -/

open Finset

namespace CoreLean
namespace RemainderLocal

variable {α κ M : Type*} [DecidableEq α] [Fintype α] [AddCommMonoid M]

/-- **The terms of the expansions regrouped by their unions**: for a finite family of cubes `□ ∈ K` with centres
`Y_c(□)` and terms `t(□, σ)` for the sets `σ` of cells disjoint from the centre,
`Σ_□Σ_{σ ∩ Y_c(□) = ∅}t(□, σ) = Σ_YΣ_{□ : Y_c(□) ⊆ Y}t(□, Y \ Y_c(□))`. -/
theorem regroup (K : Finset κ) (Yc : κ → Finset α) (t : κ → Finset α → M) :
    ∑ k ∈ K, ∑ σ ∈ (univ : Finset (Finset α)).filter (fun σ => Disjoint σ (Yc k)), t k σ =
      ∑ Y : Finset α, ∑ k ∈ K.filter (fun k => Yc k ⊆ Y), t k (Y \ Yc k) := by
  calc ∑ k ∈ K, ∑ σ ∈ (univ : Finset (Finset α)).filter (fun σ => Disjoint σ (Yc k)), t k σ
      = ∑ k ∈ K, ∑ Y ∈ (univ : Finset (Finset α)).filter (fun Y => Yc k ⊆ Y), t k (Y \ Yc k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_bij' (fun σ _ => Yc k ∪ σ) (fun Y _ => Y \ Yc k) ?_ ?_ ?_ ?_ ?_
        · intro σ _
          simp only [mem_filter, mem_univ, true_and]
          exact subset_union_left
        · intro Y _
          simp only [mem_filter, mem_univ, true_and]
          exact disjoint_sdiff_self_left
        · intro σ hσ
          simp only [mem_filter, mem_univ, true_and] at hσ
          rw [union_sdiff_left]
          exact sdiff_eq_self_of_disjoint hσ
        · intro Y hY
          simp only [mem_filter, mem_univ, true_and] at hY
          exact union_sdiff_of_subset hY
        · intro σ hσ
          simp only [mem_filter, mem_univ, true_and] at hσ
          rw [union_sdiff_left, sdiff_eq_self_of_disjoint hσ]
    _ = ∑ Y : Finset α, ∑ k ∈ K.filter (fun k => Yc k ⊆ Y), t k (Y \ Yc k) := by
        refine Finset.sum_comm' fun k Y => ?_
        simp only [mem_filter, mem_univ, true_and, and_true]


/-- **The regrouping inside a finite universe `𝒰` of cells**: for centres `Y_c(□) ⊆ 𝒰`,
`Σ_□Σ_{σ ⊆ 𝒰, σ ∩ Y_c(□) = ∅}t(□, σ) = Σ_{Y ⊆ 𝒰}Σ_{□ : Y_c(□) ⊆ Y}t(□, Y \ Y_c(□))`. -/
theorem regroupU {β : Type*} [DecidableEq β] (𝒰 : Finset β) (K : Finset κ) (Yc : κ → Finset β)
    (hYc : ∀ k ∈ K, Yc k ⊆ 𝒰) (t : κ → Finset β → M) :
    ∑ k ∈ K, ∑ σ ∈ 𝒰.powerset.filter (fun σ => Disjoint σ (Yc k)), t k σ =
      ∑ Y ∈ 𝒰.powerset, ∑ k ∈ K.filter (fun k => Yc k ⊆ Y), t k (Y \ Yc k) := by
  calc ∑ k ∈ K, ∑ σ ∈ 𝒰.powerset.filter (fun σ => Disjoint σ (Yc k)), t k σ
      = ∑ k ∈ K, ∑ Y ∈ 𝒰.powerset.filter (fun Y => Yc k ⊆ Y), t k (Y \ Yc k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        refine Finset.sum_bij' (fun σ _ => Yc k ∪ σ) (fun Y _ => Y \ Yc k) ?_ ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [mem_filter, mem_powerset] at hσ ⊢
          exact ⟨union_subset (hYc k hk) hσ.1, subset_union_left⟩
        · intro Y hY
          simp only [mem_filter, mem_powerset] at hY ⊢
          exact ⟨sdiff_subset.trans hY.1, disjoint_sdiff_self_left⟩
        · intro σ hσ
          simp only [mem_filter, mem_powerset] at hσ
          rw [union_sdiff_left]
          exact sdiff_eq_self_of_disjoint hσ.2
        · intro Y hY
          simp only [mem_filter, mem_powerset] at hY
          exact union_sdiff_of_subset hY.2
        · intro σ hσ
          simp only [mem_filter, mem_powerset] at hσ
          rw [union_sdiff_left, sdiff_eq_self_of_disjoint hσ.2]
    _ = ∑ Y ∈ 𝒰.powerset, ∑ k ∈ K.filter (fun k => Yc k ⊆ Y), t k (Y \ Yc k) := by
        refine Finset.sum_comm' fun k Y => ?_
        simp only [mem_filter, mem_powerset]
        tauto

end RemainderLocal
end CoreLean
