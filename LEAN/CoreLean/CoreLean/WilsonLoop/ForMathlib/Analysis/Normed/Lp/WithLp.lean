module

public import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# The maps of `WithLp` as conjugates

A linear map `f` of `V` acts on `WithLp p V` as `LinearMap.withLpMap p f`, which is the conjugate
of `f` by the linear equivalence `WithLp.linearEquiv p K V : WithLp p V ≃ V`
(`WithLp.linearEquiv_symm_conj`).  Operators on `ℓᵖ` spaces defined either way agree.  A Mathlib
candidate, for `Mathlib/Analysis/Normed/Lp/WithLp.lean`.

## Main statements

* `WithLp.linearEquiv_symm_conj`: `(linearEquiv p K V).symm.conj f = f.withLpMap p`.
-/

@[expose] public section

open scoped ENNReal

namespace WithLp

/-- **The conjugate of a linear map by `WithLp.linearEquiv` is its map of `WithLp`**
(`LinearMap.withLpMap`). -/
@[simp]
theorem linearEquiv_symm_conj {K V : Type*} [CommSemiring K] [AddCommGroup V] [Module K V]
    (p : ℝ≥0∞) (f : V →ₗ[K] V) :
    (WithLp.linearEquiv p K V).symm.conj f = (f.withLpMap p : Module.End K (WithLp p V)) :=
  rfl

end WithLp
