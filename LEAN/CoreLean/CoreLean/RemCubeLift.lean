module

public import CoreLean.RemRegroup

@[expose] public section

/-! # The terms of the expansion of a cube as functions of the sets of cells

`eq:parameter-localisation` sums over the sets `σ'` of cells of the parameters `σ₀` of a cube (`Finset σ₀`), and the
regrouping (`regroupU`) over the sets `σ` of cells of a universe `𝒰` disjoint from the centre `Y_c`. With
`σ₀ ⊆ 𝒰 \ Y_c`, the term of `σ ⊆ 𝒰` is the term of its lift `σ' = {c ∈ σ₀ | c ∈ σ}` if `σ ⊆ σ₀` and `0` otherwise,
and the two sums agree (`sum_liftF`: `σ ↦ σ'` is a bijection from the sets `σ ⊆ σ₀` onto `Finset σ₀`, with the inverse
`σ' ↦ σ'.map val`).
* `liftF`, `liftT`, `sum_liftF`. -/

open Finset

namespace CoreLean
namespace RemainderLocal

variable {β M : Type*} [DecidableEq β] [AddCommMonoid M]

/-- The lift `σ' = {c ∈ σ₀ | c ∈ σ}` of a set of cells to the cells of the parameters. -/
def liftF (σ₀ σ : Finset β) : Finset σ₀ := σ₀.attach.filter (fun c => c.val ∈ σ)

/-- **The term of `σ`**: the term of the lift `σ'` if `σ ⊆ σ₀` and `σ'` satisfies `P`, and `0` otherwise. -/
def liftT (σ₀ : Finset β) (P : Finset σ₀ → Prop) [DecidablePred P] (h : Finset σ₀ → M) (σ : Finset β) : M :=
  if σ ⊆ σ₀ ∧ P (liftF σ₀ σ) then h (liftF σ₀ σ) else 0

lemma map_liftF {σ₀ σ : Finset β} (hσ : σ ⊆ σ₀) : (liftF σ₀ σ).map (Function.Embedding.subtype _) = σ := by
  ext x
  simp only [liftF, mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hx; exact ⟨⟨x, hσ hx⟩, hx, rfl⟩

lemma liftF_map (σ₀ : Finset β) (σ' : Finset σ₀) : liftF σ₀ (σ'.map (Function.Embedding.subtype _)) = σ' := by
  ext c
  simp only [liftF, mem_filter, mem_attach, true_and, mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨c', hc', he⟩; rwa [Subtype.ext he] at hc'
  · intro hc; exact ⟨c, hc, rfl⟩

/-- **The sums agree**: `Σ_{σ ⊆ 𝒰, σ ∩ Y_c = ∅}liftT(σ) = Σ_{σ' : P σ'}h(σ')` for `σ₀ ⊆ 𝒰` disjoint from `Y_c`. -/
theorem sum_liftF (𝒰 Yc σ₀ : Finset β) (h𝒰 : σ₀ ⊆ 𝒰) (hdis : Disjoint σ₀ Yc) (P : Finset σ₀ → Prop)
    [DecidablePred P] (h : Finset σ₀ → M) :
    ∑ σ ∈ 𝒰.powerset.filter (fun σ => Disjoint σ Yc), liftT σ₀ P h σ = ∑ σ' ∈ univ.filter P, h σ' := by
  unfold liftT
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun σ _ => liftF σ₀ σ) (fun σ' _ => σ'.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter] at hσ
    simp only [mem_filter, mem_univ, true_and]
    exact hσ.2.2
  · intro σ' hσ'
    simp only [mem_filter, mem_univ, true_and] at hσ'
    have hsub : σ'.map (Function.Embedding.subtype _) ⊆ σ₀ := by
      intro x hx
      simp only [mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact c.2
    simp only [mem_filter, mem_powerset]
    exact ⟨⟨hsub.trans h𝒰, disjoint_of_subset_left hsub hdis⟩, hsub, by rwa [liftF_map]⟩
  · intro σ hσ
    simp only [mem_filter] at hσ
    exact map_liftF hσ.2.1
  · intro σ' _
    exact liftF_map σ₀ σ'
  · intro σ _
    rfl

end RemainderLocal
end CoreLean
