module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# Products over a product of finite sets indexed by `Fin (k + 1)`

`Fin.prod_piFinset_snoc`, `Fin.sum_piFinset_snoc`: the product (sum) over a product of `k + 1`
finite sets is the iterated one, over the first `k` coordinates and over the last.

A Mathlib candidate, for `Mathlib/Algebra/BigOperators/Fin.lean`.
-/

@[expose] public section

open Finset

/-- **The product over a product of `k + 1` finite sets, by the last coordinate.** -/
@[to_additive /-- **The sum over a product of `k + 1` finite sets, by the last coordinate.** -/]
theorem Fin.prod_piFinset_snoc {k : ℕ} {α : Fin (k + 1) → Type*} {M : Type*} [CommMonoid M]
    (S : ∀ i, Finset (α i)) (g : (∀ i, α i) → M) :
    ∏ σ ∈ Fintype.piFinset S, g σ =
      ∏ σ ∈ Fintype.piFinset fun i : Fin k ↦ S i.castSucc, ∏ τ ∈ S (Fin.last k),
        g (Fin.snoc σ τ) := by
  rw [← prod_product']
  refine (prod_nbij' (fun x ↦ Fin.snoc x.1 x.2) (fun σ ↦ (Fin.init σ, σ (Fin.last k)))
    ?_ ?_ ?_ ?_ ?_).symm <;> simp +contextual [Fin.forall_fin_succ', Fin.init]
