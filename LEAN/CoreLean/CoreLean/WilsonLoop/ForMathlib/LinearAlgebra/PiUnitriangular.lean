module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Order.Group.Finset
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Data.Fintype.Order

/-!
# Unitriangular maps of functions on a graded index set

Let `s : ι → ℕ` be a grading of an index set `ι`.  An endomorphism `f` of the functions `ι → M`
is *strictly lower triangular* for `s` if the value `(f v) i` depends only on the values of `v` at
the indices of grade less than `s i`; in the linear form used here, `(f v) i = 0` whenever `v`
vanishes below the grade `s i`.  Such an endomorphism is nilpotent when the grading is bounded,
so that `1 + f` is invertible.

The application is to a linear map `Q : V → (ι → M)` with a *unitriangular lift*: maps
`E i : M → V` such that `Q (E i' x)` is `x` at `i'` and vanishes at every other index of grade at
most `s i'` (it may be anything at the indices of larger grade).  Then `Q ∘ Σ_i E i` is the
identity plus a strictly lower triangular map, hence invertible, and `Q` is onto.

## Main statements

* `Module.End.pow_eq_zero_of_strictLowerTriangular`,
  `Module.End.isNilpotent_of_strictLowerTriangular`: a strictly lower triangular endomorphism for a
  bounded grading is nilpotent.
* `LinearMap.surjective_of_unitriangular`: a linear map with a unitriangular lift is onto.

## Implementation notes

A Mathlib candidate, for `Mathlib/LinearAlgebra/Pi.lean`; the nilpotence of strictly lower
triangular endomorphisms could go next to the nilpotent endomorphisms of
`Mathlib/RingTheory/Nilpotent/Basic.lean`.
-/

@[expose] public section

namespace Module.End

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **A strictly lower triangular endomorphism for a grading bounded by `n` has `f ^ n = 0`**:
if `(f v) i = 0` whenever `v` vanishes at the indices of grade less than `s i`, then `(f ^ r) v`
vanishes at the indices of grade less than `r`. -/
theorem pow_eq_zero_of_strictLowerTriangular (f : Module.End R (ι → M)) (s : ι → ℕ) {n : ℕ}
    (hn : ∀ i, s i < n) (hf : ∀ v i, (∀ i', s i' < s i → v i' = 0) → f v i = 0) : f ^ n = 0 := by
  have key : ∀ r v i, s i < r → (f ^ r) v i = 0 := by
    intro r
    induction r with
    | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro v i hi
      rw [pow_succ', mul_apply_eq_comp]
      exact hf _ i fun i' hi' ↦ ih v i' (by omega)
  ext v i : 2
  exact key n v i (hn i)

/-- **A strictly lower triangular endomorphism for a grading of a finite index set is
nilpotent** (`pow_eq_zero_of_strictLowerTriangular`). -/
theorem isNilpotent_of_strictLowerTriangular [Finite ι] (f : Module.End R (ι → M)) (s : ι → ℕ)
    (hf : ∀ v i, (∀ i', s i' < s i → v i' = 0) → f v i = 0) : IsNilpotent f := by
  obtain ⟨n, hn⟩ := Finite.bddAbove_range s
  exact ⟨n + 1, pow_eq_zero_of_strictLowerTriangular f s
    (fun i ↦ Nat.lt_succ_of_le (hn (Set.mem_range_self i))) hf⟩

end Module.End

namespace LinearMap

variable {R M ι : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- **A linear map with a unitriangular lift is onto**: if `Q : V → (ι → M)`, `ι` finite and
graded by `s`, has maps `E i : M → V` with `(Q (E i' x)) i = Pi.single i' x i` whenever
`s i ≤ s i'`, then `Q` is onto.  The composite `Q ∘ Σ_i E i` is the identity plus a strictly
lower triangular map (`Module.End.isNilpotent_of_strictLowerTriangular`), hence invertible
(`IsNilpotent.isUnit_one_add`). -/
theorem surjective_of_unitriangular [Finite ι] [DecidableEq ι] {V : Type*} [AddCommGroup V]
    [Module R V] (Q : V →ₗ[R] ι → M) (E : ι → M →ₗ[R] V) (s : ι → ℕ)
    (hE : ∀ i i' x, s i ≤ s i' → Q (E i' x) i = (Pi.single i' x : ι → M) i) :
    Function.Surjective Q := by
  have := Fintype.ofFinite ι
  set E' : (ι → M) →ₗ[R] V := ∑ i, E i ∘ₗ LinearMap.proj i
  have hE' (v : ι → M) : E' v = ∑ i, E i (v i) := by simp [E']
  set f : Module.End R (ι → M) := Q ∘ₗ E' - 1
  have hf : ∀ v i, (∀ i', s i' < s i → v i' = 0) → f v i = 0 := by
    intro v i hv
    have e : ∀ i', Q (E i' (v i')) i = (Pi.single i' (v i') : ι → M) i := fun i' ↦ by
      rcases lt_or_ge (s i') (s i) with h | h
      · rw [hv i' h, map_zero, map_zero, Pi.single_zero]
      · exact hE i i' _ h
    rw [LinearMap.sub_apply, comp_apply, hE', map_sum, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_congr rfl fun i' _ ↦ e i', ← Finset.sum_apply, Finset.univ_sum_single,
      one_apply_eq_self, sub_self]
  have hu : IsUnit (Q ∘ₗ E') := by
    simpa [f] using (Module.End.isNilpotent_of_strictLowerTriangular f s hf).isUnit_one_add
  intro w
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 hu).2 w
  exact ⟨E' v, hv⟩

end LinearMap
