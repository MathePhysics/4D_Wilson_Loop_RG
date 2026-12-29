module

public import CoreLean.WilsonLoop.GaugeGroup.LieL2

/-!
# The transposes of the compressions

The scalar product of the `𝔤`-valued `ℓ²` functions is the sum over the points of the real trace
form `⟨X, Y⟩ = Re tr X^* Y` (`traceForm`, `LieSpace.inner_projL2`), which is defined on all of
`M_N(ℂ)`.  So if two real linear maps `T`, `T'` of matrix-valued functions are transposes of each
other for the sums of the trace forms on the `𝔤`-valued functions,
`Σ_k ⟨T f k, g k⟩ = Σ_i ⟨f i, T' g i⟩`, their compressions `proj ∘ T ∘ val`, `proj ∘ T' ∘ val` to
the `𝔤`-valued functions (`LieSpace.compressL2`) are adjoint.  The maps need not preserve the
`𝔤`-valued functions.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.adjoint_compressL2`: the compressions of transposes are adjoint.
* `LieSpace.adjoint_compressForm1L2`: the same for upstream's curried `1`-forms.

## References

* Core `def:group`(ii) (the scalar product of `𝔤`); Supplement `S-eq:linear-setting`.
-/

@[expose] public section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup.LieSpace

open scoped LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The compressions of transposes are adjoint** (Core `def:group`(ii)): if
`Σ_k ⟨T f k, g k⟩ = Σ_i ⟨f i, T' g i⟩` for the real trace form `⟨X, Y⟩ = Re tr X^* Y` and all
`𝔤`-valued functions `f`, `g`, then the adjoint of `proj ∘ T ∘ val` is `proj ∘ T' ∘ val`
(`inner_projL2`, `traceForm_comm`). -/
theorem adjoint_compressL2 {T : (ι → Mat) →ₗ[ℝ] (κ → Mat)} {T' : (κ → Mat) →ₗ[ℝ] (ι → Mat)}
    (h : ∀ f g, ∑ k, traceForm N (T (valL2 hG ι f) k) (valL2 hG κ g k) =
      ∑ i, traceForm N (valL2 hG ι f i) (T' (valL2 hG κ g) i)) :
    (compressL2 hG T).adjoint = compressL2 hG T' := by
  refine ((LinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  rw [compressL2_apply, compressL2_apply, real_inner_comm, inner_projL2, inner_projL2, ← h]
  exact Finset.sum_congr rfl fun k _ ↦ traceForm_comm _ _

/-- **The compressions of transposes of `1`-forms are adjoint** (`adjoint_compressL2`, read through
the currying of upstream's `Form1`). -/
theorem adjoint_compressForm1L2 {n n' : ℕ} [NeZero n] [NeZero n']
    {T : Form1 N n →ₗ[ℝ] Form1 N n'} {T' : Form1 N n' →ₗ[ℝ] Form1 N n}
    (h : ∀ f g, ∑ μ, ∑ x, traceForm N (T (valForm1L2 hG n f) μ x) (valForm1L2 hG n' g μ x) =
      ∑ μ, ∑ x, traceForm N (valForm1L2 hG n f μ x) (T' (valForm1L2 hG n' g) μ x)) :
    (compressForm1L2 hG T).adjoint = compressForm1L2 hG T' := by
  rw [compressForm1L2_eq_compressL2, compressForm1L2_eq_compressL2]
  refine adjoint_compressL2 fun f g ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h f g

end GaugeGroup.LieSpace

end CoreLean
