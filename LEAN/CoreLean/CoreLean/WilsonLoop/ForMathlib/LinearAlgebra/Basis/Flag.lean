module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension of the flag of a basis

`Module.Basis.finrank_flag` computes the dimension of each submodule in the flag of a
finite ordered basis, including the zero submodule and the whole space.
-/

public section

namespace Module.Basis

variable {R M : Type*} [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  {n : ℕ}

/-- The first `k` vectors of a basis span a submodule of dimension `k`. -/
@[simp]
theorem finrank_flag (b : Basis (Fin n) R M) (k : Fin (n + 1)) :
    finrank R (b.flag k) = k := by
  have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  have hr : {i : Fin n | i.castSucc < k} = Set.range (Fin.castLE hk) :=
    (Fin.range_castLE hk).symm
  rw [flag, hr, ← Set.range_comp, finrank_span_eq_card
    (b.linearIndependent.comp _ (Fin.castLE_injective hk)), Fintype.card_fin]

end Module.Basis
