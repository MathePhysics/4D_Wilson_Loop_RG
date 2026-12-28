module

public import Mathlib.LinearAlgebra.Trace

/-!
# Operators on one component of a product, and their trace

For an index `i` and an endomorphism `T` of `M`, `single i ∘ T ∘ proj i` is the endomorphism of
`ι → M` which acts by `T` on the component `i` and by `0` on the others.  Two such operators on
the same component compose on that component
(`LinearMap.single_comp_comp_proj_mul_single_comp_comp_proj`), and the trace of one is the trace
of `T` (`LinearMap.trace_single_comp_comp_proj`).  The fibre traces of the vertex symbols of the
one-loop bubbles (`oneLoopBubbleNumerator`) are of this form when the fibre has one component.

## Main statements

* `LinearMap.single_comp_comp_proj_mul_single_comp_comp_proj`:
  `(single i ∘ T ∘ proj i) (single i ∘ S ∘ proj i) = single i ∘ T S ∘ proj i`.
* `LinearMap.trace_single_comp_comp_proj`: `Tr (single i ∘ T ∘ proj i) = Tr T`.

## Implementation notes

A Mathlib candidate, for `Mathlib/LinearAlgebra/Trace.lean`, next to `LinearMap.trace_comp_comm`.
-/

@[expose] public section

namespace LinearMap

variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]

/-- Two operators on the same component `i` of `ι → M` compose on that component. -/
theorem single_comp_comp_proj_mul_single_comp_comp_proj (i : ι) (T S : Module.End R M) :
    (single R (fun _ ↦ M) i ∘ₗ T ∘ₗ proj i) * (single R (fun _ ↦ M) i ∘ₗ S ∘ₗ proj i) =
      single R (fun _ ↦ M) i ∘ₗ (T * S) ∘ₗ proj (φ := fun _ ↦ M) i := by
  ext
  simp

variable [Finite ι] [Module.Free R M] [Module.Finite R M]

/-- **The trace of an operator on one component** of `ι → M` is its trace on `M`. -/
theorem trace_single_comp_comp_proj (i : ι) (T : Module.End R M) :
    trace R (ι → M) (single R (fun _ ↦ M) i ∘ₗ T ∘ₗ proj i) = trace R M T := by
  rw [trace_comp_comm', comp_assoc, proj_comp_single_same, comp_id]

end LinearMap
