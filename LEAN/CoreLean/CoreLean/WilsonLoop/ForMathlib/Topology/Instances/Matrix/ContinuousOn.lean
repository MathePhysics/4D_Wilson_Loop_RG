module

public import Mathlib.Topology.Instances.Matrix

/-!
# Continuity on a set of matrix-vector products

The `ContinuousOn` companion of `Continuous.matrix_mulVec`.  Stating continuity on a set through
the restriction keeps the topology of the matrices as the instance found at the use: composing
with `continuous_fst.matrix_mulVec continuous_snd` instead makes Lean unify the product topology
with, for instance, the topology of the `L²` operator norm (`Matrix.Norms.L2Operator`), which is
defeq to the product topology only through a replaced uniformity, a costly check.
-/

@[expose] public section

open Matrix

variable {X R m n : Type*} [TopologicalSpace X] [TopologicalSpace R] [Fintype n]
  [NonUnitalNonAssocSemiring R] [ContinuousAdd R] [ContinuousMul R]

/-- **A matrix-vector product of functions continuous on a set is continuous on it.** -/
theorem ContinuousOn.matrix_mulVec {A : X → Matrix m n R} {B : X → n → R} {s : Set X}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun x ↦ A x *ᵥ B x) s :=
  continuousOn_iff_continuous_domRestrict.2 <|
    (continuousOn_iff_continuous_domRestrict.1 hA).matrix_mulVec
      (continuousOn_iff_continuous_domRestrict.1 hB)
