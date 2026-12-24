module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.TraceCompression

@[expose] public section

/-!
# The norm of the trace of the compression of an endomorphism

Over an algebraically closed normed field, the trace of the compression of an endomorphism `f` of a
finite-dimensional normed space to a subspace `V` which `f` maps into itself is at most `dim V`
times the norm of `f` on `V`: it is the trace of the restriction of `f` to `V`
(`LinearMap.traceCompression_eq_trace_restrict`), the sum of its eigenvalues, each of which is at
most that norm (`LinearMap.norm_trace_le_of_norm_comp_le`).

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:determinant-polymers`)
bounds so the traces on `𝔤^c` of the diagonal entries of an operator on the data.

## Main statements

* `LinearMap.norm_traceCompression_le`: for `f` mapping `V` into `V` with `‖f x‖ ≤ K ‖x‖` on `V`,
  `‖traceCompression h f‖ ≤ dim V * K`.
-/

open Module

namespace LinearMap

/-- **The trace of the compression of an endomorphism which maps `V` into `V` is at most
`dim V` times its norm on `V`** (Core, the proof of `lem:determinant-polymers`: "the trace of a
linear map of `𝔤^c` is the sum of its eigenvalues, each of which is at most its norm"), over an
algebraically closed normed field: if `‖f x‖ ≤ K ‖x‖` for `x ∈ V`, then
`‖traceCompression h f‖ ≤ dim V * K` (`LinearMap.norm_trace_le_of_norm_comp_le`). -/
theorem norm_traceCompression_le {𝕜 F : Type*} [NormedField 𝕜] [IsAlgClosed 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {V W : Submodule 𝕜 F}
    (h : IsCompl V W) {f : F →ₗ[𝕜] F} (hf : ∀ x ∈ V, f x ∈ V) {K : ℝ}
    (hK : ∀ x ∈ V, ‖f x‖ ≤ K * ‖x‖) : ‖traceCompression h f‖ ≤ finrank 𝕜 V * K := by
  rw [traceCompression_eq_trace_restrict h hf]
  exact norm_trace_le_of_norm_comp_le _ V.injective_subtype fun x ↦ hK x x.2

end LinearMap
