module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# A bilinear map of finite products as the double sum of its entries

For a bilinear map `B : (Π i, M i) →ₗ[R] (Π j, N j) →ₗ[R] P`, the entries are the bilinear maps
`(X, Y) ↦ B (δ_i X) (δ_j Y)` of `M i × N j`, `δ_i X = Pi.single i X`, and for finite index types
`B u v = Σ_{i, j} B (δ_i u(i)) (δ_j v(j))`. If `B u` vanishes as soon as `u` vanishes on a finite
set `s`, and `B w v` as soon as `v` vanishes on a finite set `t`, the double sum runs over
`s × t`, for index types of any size.

In BALABAN_CORE.tex, lem:remainder-local(iii), the operator `𝒬(Y; A)` on the functions on the
bonds is written through its entries `𝒬(Y; A)(b, b')`, `⟨A, 𝒬 A⟩ = Σ_{b, b'} 𝒬(b, b')(A(b), A(b'))`,
and the entries vanish unless `b, b' ∈ Y`.

A Mathlib candidate, for `Mathlib/LinearAlgebra/Pi.lean`, next to `LinearMap.sum_single_apply`.

## Main statements

* `LinearMap.apply_apply_eq_sum_sum_single`: `B u v = Σ_{i, j} B (δ_i u(i)) (δ_j v(j))`.
* `LinearMap.apply_apply_eq_sum_sum_single_of_eq_zero`: the same sum over `s × t`.
* `ContinuousLinearMap.apply_apply_eq_sum_sum_single`,
  `ContinuousLinearMap.apply_apply_eq_sum_sum_single_of_eq_zero`: the continuous versions.
-/

@[expose] public section

open Finset

variable {R : Type*} [CommSemiring R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {M : ι → Type*} {N : κ → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)] {P : Type*} [AddCommMonoid P] [Module R P]

/-- A function on a product is its part on a finite set `s`, `Σ_{i ∈ s} δ_i u(i)`, plus a function
which vanishes on `s`. -/
private theorem sum_single_add_piecewise (s : Finset ι) (u : Π i, M i) :
    ∑ i ∈ s, Pi.single i (u i) + s.piecewise (0 : Π i, M i) u = u := by
  ext k
  by_cases hk : k ∈ s <;> simp [hk]

namespace LinearMap

/-- **A bilinear map of finite products is the double sum of its entries**:
`B u v = Σ_{i, j} B (δ_i u(i)) (δ_j v(j))`. -/
theorem apply_apply_eq_sum_sum_single [Fintype ι] [Fintype κ]
    (B : (Π i, M i) →ₗ[R] (Π j, N j) →ₗ[R] P) (u : Π i, M i) (v : Π j, N j) :
    B u v = ∑ i, ∑ j, B (Pi.single i (u i)) (Pi.single j (v j)) := by
  conv_lhs => rw [← univ_sum_single u, ← univ_sum_single v]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- **A bilinear map of products which vanishes off finite sets `s` and `t` is the double sum of its
entries over `s × t`**: if `B u = 0` for every `u` which vanishes on `s`, and `B w v = 0` for every
`v` which vanishes on `t`, then `B u v = Σ_{i ∈ s, j ∈ t} B (δ_i u(i)) (δ_j v(j))`. -/
theorem apply_apply_eq_sum_sum_single_of_eq_zero (B : (Π i, M i) →ₗ[R] (Π j, N j) →ₗ[R] P)
    {s : Finset ι} {t : Finset κ} (hl : ∀ u : Π i, M i, (∀ i ∈ s, u i = 0) → B u = 0)
    (hr : ∀ (w : Π i, M i) (v : Π j, N j), (∀ j ∈ t, v j = 0) → B w v = 0) (u : Π i, M i)
    (v : Π j, N j) :
    B u v = ∑ i ∈ s, ∑ j ∈ t, B (Pi.single i (u i)) (Pi.single j (v j)) := by
  have hs : ∀ i ∈ s, s.piecewise (0 : Π i, M i) u i = 0 := fun i hi ↦ by simp [hi]
  have ht : ∀ j ∈ t, t.piecewise (0 : Π j, N j) v j = 0 := fun j hj ↦ by simp [hj]
  conv_lhs => rw [← sum_single_add_piecewise s u, ← sum_single_add_piecewise t v]
  simp only [map_add, hl _ hs, hr _ _ ht, add_zero, map_sum, LinearMap.sum_apply,
    Finset.sum_const_zero]
  exact Finset.sum_comm

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NormedField 𝕜] {E : ι → Type*} [∀ i, AddCommMonoid (E i)]
  [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)] {E' : κ → Type*} [∀ j, AddCommGroup (E' j)]
  [∀ j, Module 𝕜 (E' j)] [∀ j, TopologicalSpace (E' j)] {F : Type*} [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]

/-- **A continuous bilinear map of finite products is the double sum of its entries**. -/
theorem apply_apply_eq_sum_sum_single [Fintype ι] [Fintype κ]
    (B : (Π i, E i) →L[𝕜] (Π j, E' j) →L[𝕜] F) (u : Π i, E i) (v : Π j, E' j) :
    B u v = ∑ i, ∑ j, B (Pi.single i (u i)) (Pi.single j (v j)) :=
  B.toLinearMap₁₂.apply_apply_eq_sum_sum_single u v

/-- **A continuous bilinear map of products which vanishes off finite sets `s` and `t` is the double
sum of its entries over `s × t`**. -/
theorem apply_apply_eq_sum_sum_single_of_eq_zero (B : (Π i, E i) →L[𝕜] (Π j, E' j) →L[𝕜] F)
    {s : Finset ι} {t : Finset κ} (hl : ∀ u : Π i, E i, (∀ i ∈ s, u i = 0) → B u = 0)
    (hr : ∀ (w : Π i, E i) (v : Π j, E' j), (∀ j ∈ t, v j = 0) → B w v = 0) (u : Π i, E i)
    (v : Π j, E' j) :
    B u v = ∑ i ∈ s, ∑ j ∈ t, B (Pi.single i (u i)) (Pi.single j (v j)) :=
  B.toLinearMap₁₂.apply_apply_eq_sum_sum_single_of_eq_zero
    (fun u hu ↦ LinearMap.ext fun v ↦ by simp [hl u hu]) hr u v

end ContinuousLinearMap
