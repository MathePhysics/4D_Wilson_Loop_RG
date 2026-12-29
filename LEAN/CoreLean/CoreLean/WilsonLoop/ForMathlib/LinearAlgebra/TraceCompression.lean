module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The trace of the compression of an endomorphism to a subspace

For complementary subspaces `V` and `W` of a vector space `E` and an endomorphism `f` of `E`,
`LinearMap.traceCompression h f`, `h : IsCompl V W`, is the trace of the compression
`π ∘ f ∘ ι : V → V` of `f` to `V`, with the inclusion `ι` of `V` and the projection `π` onto `V`
along `W`.  It is the trace of `P ∘ f` on `E` for the projection `P = ι ∘ π`
(`LinearMap.traceCompression_eq_trace_projection_comp`), it depends only on the values of `f` on
`V` (`LinearMap.traceCompression_congr`), and when `f` maps `V` into `V` it is the trace of the
restriction of `f` to `V`, whatever the complement (`LinearMap.traceCompression_eq_trace_restrict`).
It is linear in `f`, so that it can be applied to the terms of a series of endomorphisms.

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:determinant-polymers`) takes the trace
on `𝔤^c` of the diagonal entries `Z ↦ (𝒦(Z 1_b))(b)` of operators on the data with values in
`𝔤^c`: linear maps of the matrices which map `𝔤^c` to itself.

## Main definitions

* `LinearMap.traceCompression h`: the trace of the compression to `V` along `W`, a linear form on
  `E →ₗ E`.

## Main statements

* `LinearMap.traceCompression_congr`: it reads `f` on `V` only.
* `LinearMap.traceCompression_eq_trace_restrict`: for `f` mapping `V` into `V`, the trace of the
  restriction.
* `LinearMap.traceCompression_eq_trace_projection_comp`: the trace of `P ∘ f` on `E`;
  `LinearMap.trace_restrict_range_eq_trace_comp`: for an idempotent `P` whose range `f`
  preserves, `Tr(f|_{ran P}) = Tr(P ∘ f)`.
* `LinearMap.hasSum_traceCompression`: the trace of the compression of a series of endomorphisms
  which converges at every vector is the sum of the traces of the compressions of its terms.
-/

@[expose] public section

open Module

namespace LinearMap

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {V W : Submodule K E}

/-- **The trace of the compression of an endomorphism to `V` along `W`**: the trace of
`π ∘ f ∘ ι : V → V`, `ι` the inclusion of `V` and `π` the projection onto `V` along `W`.  For `f`
mapping `V` into `V` it is the trace of the restriction (`traceCompression_eq_trace_restrict`). -/
noncomputable def traceCompression (h : IsCompl V W) : (E →ₗ[K] E) →ₗ[K] K where
  toFun f := trace K V (V.projectionOnto W h ∘ₗ f ∘ₗ V.subtype)
  map_add' f g := by
    simp only [add_comp, comp_add, map_add]
  map_smul' c f := by
    simp only [smul_comp, comp_smul, map_smul, RingHom.id_apply]

theorem traceCompression_apply (h : IsCompl V W) (f : E →ₗ[K] E) :
    traceCompression h f = trace K V (V.projectionOnto W h ∘ₗ f ∘ₗ V.subtype) :=
  rfl

/-- **The trace of the compression reads the endomorphism on `V` only.** -/
theorem traceCompression_congr (h : IsCompl V W) {f g : E →ₗ[K] E} (hfg : ∀ x ∈ V, f x = g x) :
    traceCompression h f = traceCompression h g := by
  simp only [traceCompression_apply]
  congr 2
  ext x
  simp [hfg x x.2]

/-- **For an endomorphism which maps `V` into `V`, the trace of the compression is the trace of
the restriction**, whatever the complement. -/
theorem traceCompression_eq_trace_restrict (h : IsCompl V W) {f : E →ₗ[K] E}
    (hf : ∀ x ∈ V, f x ∈ V) : traceCompression h f = trace K V (f.restrict hf) := by
  rw [traceCompression_apply]
  congr 1
  ext x
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨f x, hf x x.2⟩)

/-- **The trace of the compression is the trace of `P ∘ f`** on `E`, `P` the projection onto `V`
along `W`. -/
theorem traceCompression_eq_trace_projection_comp [FiniteDimensional K E] (h : IsCompl V W)
    (f : E →ₗ[K] E) : traceCompression h f = trace K E (V.projection W h ∘ₗ f) := by
  rw [traceCompression_apply, Submodule.projection, comp_assoc, ← comp_assoc f]
  exact trace_comp_comm' V.subtype (V.projectionOnto W h ∘ₗ f)

/-- **The trace of the restriction of an endomorphism to the range of an idempotent** `P` which
it preserves is `Tr(P ∘ f)` (the compression to the range along the kernel). -/
theorem trace_restrict_range_eq_trace_comp [FiniteDimensional K E] {P f : E →ₗ[K] E}
    (hP : IsIdempotentElem P) (hf : ∀ x ∈ range P, f x ∈ range P) :
    trace K (range P) (f.restrict hf) = trace K E (P ∘ₗ f) := by
  obtain ⟨h, hPh⟩ := isIdempotentElem_iff_eq_projection_range_ker.1 hP
  rw [← traceCompression_eq_trace_restrict h, traceCompression_eq_trace_projection_comp]
  congr 2
  exact hPh.symm

/-- The trace of the compression, in a basis of `V`: `Σ_i b.repr (π (f (b i))) i`. -/
theorem traceCompression_eq_sum_repr {ι : Type*} [Fintype ι] (h : IsCompl V W) (b : Basis ι K V)
    (f : E →ₗ[K] E) :
    traceCompression h f = ∑ i, b.repr (V.projectionOnto W h (f (b i))) i := by
  classical
  rw [traceCompression_apply, trace_eq_matrix_trace K b, Matrix.trace]
  simp [toMatrix_apply]

/-- **The trace of the compression of a series of endomorphisms**: if `Σ_i f_i x = g x` for every
`x`, then `Σ_i traceCompression h f_i = traceCompression h g`. -/
theorem hasSum_traceCompression {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {V W : Submodule 𝕜 F}
    (h : IsCompl V W) {ι : Type*} {f : ι → F →ₗ[𝕜] F} {g : F →ₗ[𝕜] F}
    (hfg : ∀ x, HasSum (fun i ↦ f i x) (g x)) :
    HasSum (fun i ↦ traceCompression h (f i)) (traceCompression h g) := by
  let b := Module.finBasis 𝕜 V
  simp_rw [traceCompression_eq_sum_repr h b]
  refine hasSum_sum fun j _ ↦ ?_
  exact (hfg (b j)).mapL (toContinuousLinearMap (b.coord j ∘ₗ V.projectionOnto W h))

end LinearMap
