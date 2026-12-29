module

public import Mathlib.Topology.Instances.Matrix
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.Annihilates

/-!
# The matrices which annihilate a vector form a closed set

`Matrix.Annihilates r v` (`r *ᵥ v = 0` and `star v ᵥ* r = 0`) is a closed condition on `r`: both
sides are continuous in `r`.  So it passes to the limits of matrices, as the transversality of the
coset sums of Supplement `S-prop:bare-polarisation` (Step 4) passes to the symbol `Ψ_0`, their
limit along the tori.

## Main statements

* `Matrix.isClosed_setOf_annihilates`: `{r | r.Annihilates v}` is closed.
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n] [TopologicalSpace R] [NonUnitalNonAssocSemiring R] [Star R]
  [IsTopologicalSemiring R] [T2Space R]

/-- **The matrices which annihilate `v` on both sides form a closed set.** -/
theorem isClosed_setOf_annihilates (v : n → R) :
    IsClosed {r : Matrix n n R | r.Annihilates v} := by
  simp only [annihilates_iff, Set.ofPred_and]
  exact (isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const).inter
    (isClosed_eq (continuous_const.matrix_vecMul continuous_id) continuous_const)

end Matrix
