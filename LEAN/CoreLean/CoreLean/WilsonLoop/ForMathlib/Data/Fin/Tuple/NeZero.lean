module

public import Mathlib.Algebra.NeZero
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Nonvanishing entries of `Fin.cons`

If `a` and every entry of `m : Fin n → M` are nonzero, so is every entry of `Fin.cons a m`.  This
lets a family of sides `n : Fin d → ℕ` with `[∀ i, NeZero (n i)]`, such as the sides of a periodic
lattice, be extended by one more side `k` with `[NeZero k]` in the instance system.

## Main statements

* `Fin.neZero_cons`: the instance `NeZero (Fin.cons a m i)`.
-/

@[expose] public section

namespace Fin

/-- The entries of `Fin.cons a m` are nonzero if `a` and the entries of `m` are. -/
instance neZero_cons {n : ℕ} {M : Type*} [Zero M] {a : M} {m : Fin n → M} [NeZero a]
    [∀ i, NeZero (m i)] (i : Fin (n + 1)) : NeZero ((Fin.cons a m : Fin (n + 1) → M) i) := by
  cases i using Fin.cases
  · rw [cons_zero]
    infer_instance
  · rw [cons_succ]
    infer_instance

end Fin
