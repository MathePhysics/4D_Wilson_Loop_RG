module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A lower bound for the dimension of a kernel

By rank–nullity, the kernel of a linear map `f : V → W` of finite-dimensional spaces has dimension
at least `dim V - dim W`: any `k` with `k + dim W ≤ dim V` is at most `dim ker f`
(`LinearMap.le_finrank_ker_of_add_le`).

## Main statements

* `LinearMap.le_finrank_ker_of_add_le`.
-/

@[expose] public section

namespace LinearMap

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **The kernel of a map has at least the dimension of the source less that of the target.** -/
theorem le_finrank_ker_of_add_le (f : V →ₗ[K] W) {k : ℕ}
    (h : k + Module.finrank K W ≤ Module.finrank K V) : k ≤ Module.finrank K (ker f) := by
  have := f.finrank_range_add_finrank_ker
  have := Submodule.finrank_le (range f)
  omega

end LinearMap
