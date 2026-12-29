module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Multilinear maps of tensor products are determined by their values on pure tensors

A multilinear map `f` whose variables are tensors `t i ∈ ⨂_b M i b` is determined by its values
at the tuples of pure tensors `(⨂ₜ_b m i b)_i`: the slot-by-slot version of Mathlib's
`PiTensorProduct.ext` for linear maps.  This is the uniqueness in a definition "by
multilinearity" from the pure tensors, as in [WL] `sec:dressed-loops`(c), where the word of a
family with arbitrary insertions is defined from the word of elementary tensors.  A Mathlib
candidate, for `Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean`.

## Main statements

* `PiTensorProduct.multilinearMap_ext`: two multilinear maps of tensor products that agree on the
  tuples of pure tensors are equal.
-/

@[expose] public section

open Finset

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R] {ι : Type*} [Finite ι] {β : ι → Type*}
  {M : ∀ i, β i → Type*} [∀ i b, AddCommMonoid (M i b)] [∀ i b, Module R (M i b)] {F : Type*}
  [AddCommMonoid F] [Module R F]

/-- **Multilinear maps of tensor products agreeing on the pure tensors are equal**: if
`f (⨂ₜ_b m i b)_i = g (⨂ₜ_b m i b)_i` for all `m`, then `f = g`.  The slots are freed one at a
time by `PiTensorProduct.ext`. -/
theorem multilinearMap_ext {f g : (Π i, ⨂[R] b, M i b) →ₘₗ[R] F}
    (h : ∀ m : ∀ i b, M i b, (f fun i ↦ tprod R (m i)) = g fun i ↦ tprod R (m i)) : f = g := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∀ (t : ∀ i, ⨂[R] b, M i b) (m : ∀ i b, M i b),
      (∀ i ∉ s, t i = tprod R (m i)) → f t = g t from
    MultilinearMap.ext fun t ↦ H univ t 0 (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t m ht
    obtain rfl : t = fun i ↦ tprod R (m i) := funext fun i ↦ ht i (notMem_empty i)
    exact h m
  | insert k s hk ih =>
    intro t m ht
    have key : f.toLinearMap t k = g.toLinearMap t k := ext <| MultilinearMap.ext fun m' ↦ by
      simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.toLinearMap_apply]
      refine ih _ (Function.update m k m') fun i hi ↦ ?_
      by_cases hik : i = k
      · subst hik
        simp
      · simp [hik, ht i (by simp [hik, hi])]
    simpa [MultilinearMap.toLinearMap_apply, Function.update_eq_self] using
      LinearMap.congr_fun key (t k)

end PiTensorProduct
