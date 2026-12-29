module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# The norms of a function extended by zero

## Main statements

* `Function.Injective.sum_norm_pow_extend_zero`: the extension by zero along an injective map keeps
  the sum of the powers of the norms.
-/

@[expose] public section

/-- **The sum of the powers of the norms of a function extended by zero** along an injective map
is that of the function.  For the norm of `PiLp` and an embedding, Mathlib has the extension as an
isometry, `LinearIsometry.piLpExtendByZero`. -/
theorem Function.Injective.sum_norm_pow_extend_zero {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddGroup E] {f : κ → ι} (hf : f.Injective) (δ : κ → E) {n : ℕ} (hn : n ≠ 0) :
    ∑ i, ‖Function.extend f δ 0 i‖ ^ n = ∑ k, ‖δ k‖ ^ n :=
  (Fintype.sum_of_injective f hf _ _
    (fun i hi ↦ by
      rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, norm_zero, zero_pow hn])
    fun k ↦ by rw [hf.extend_apply]).symm
