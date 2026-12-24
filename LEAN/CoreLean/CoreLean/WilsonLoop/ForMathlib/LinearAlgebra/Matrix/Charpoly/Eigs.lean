module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

/-!
# The number of eigenvalues of a matrix over an algebraically closed field

Over an algebraically closed field `K`, an `n × n` matrix has `n` eigenvalues counted with
multiplicity: the roots of its characteristic polynomial, whose product is the determinant and
whose sum is the trace (`Matrix.det_eq_prod_roots_charpoly`, `Matrix.trace_eq_sum_roots_charpoly`).
A bound at each eigenvalue therefore bounds the sum over the eigenvalues by `n` times it: the
form in which [WL] sums the bounds on the eigenvalue angles in the proof of `lem:near-one`.

## Main statements

* `Matrix.card_roots_charpoly_of_splits`: `A.charpoly.roots` has `n` elements if the
  characteristic polynomial splits; `Matrix.card_roots_charpoly`: it always does over an
  algebraically closed field.
* `Matrix.sum_map_roots_charpoly_le`: `∑_j f(z_j) ≤ n c` if `f(z_j) ≤ c` at each eigenvalue.

A Mathlib candidate, for `Mathlib/LinearAlgebra/Matrix/Charpoly/Eigs.lean`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), proof of `lem:near-one`.
-/

namespace Matrix

variable {n R K : Type*} [Fintype n] [DecidableEq n]

/-- **An `n × n` matrix whose characteristic polynomial splits has `n` eigenvalues**, counted with
multiplicity: the roots of its characteristic polynomial, over an integral domain (compare
`Matrix.det_eq_prod_roots_charpoly_of_splits`). -/
theorem card_roots_charpoly_of_splits [CommRing R] [IsDomain R] {A : Matrix n n R}
    (hA : A.charpoly.Splits) : A.charpoly.roots.card = Fintype.card n := by
  rw [← hA.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]

variable [Field K] [IsAlgClosed K]

/-- **An `n × n` matrix over an algebraically closed field has `n` eigenvalues**, counted with
multiplicity: the roots of its characteristic polynomial. -/
theorem card_roots_charpoly (A : Matrix n n K) : A.charpoly.roots.card = Fintype.card n :=
  card_roots_charpoly_of_splits (IsAlgClosed.splits _)

/-- A bound on a function at the eigenvalues of an `n × n` matrix over an algebraically closed
field bounds its sum over the eigenvalues, counted with multiplicity, by `n` times the bound. -/
theorem sum_map_roots_charpoly_le {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (A : Matrix n n K) {f : K → M} {c : M}
    (hf : ∀ z ∈ A.charpoly.roots, f z ≤ c) :
    (A.charpoly.roots.map f).sum ≤ Fintype.card n • c := by
  rw [← card_roots_charpoly A, ← Multiset.card_map f]
  exact Multiset.sum_le_card_nsmul _ _ fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact hf z hz

end Matrix
