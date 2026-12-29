module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates

/-!
# Holomorphic extensions of the matrix elements of diagonal operators

Cauchy's estimates for a family of operators `f : X → (E →L[ℝ] E)` need holomorphic extensions
of its matrix elements `t ↦ ⟪u, f (x + t • v) w⟫` (`HasBoundedHolomorphicMatrixElements`).  This
file supplies them for diagonal operators on an `L²` product `PiLp 2 E` of real inner product
spaces: if along a line the blocks `⟪u, f(t) w⟫_{E i}` are the real parts of complex functions
`β_i(z, u, w)`, holomorphic in `z` and bounded by `M ‖u‖ ‖w‖` on a disc, the matrix elements of
`f` are the real parts of `Σ_i β_i(z, u_i, w_i)`, holomorphic and, by Cauchy–Schwarz over the
index set, bounded by `M ‖u‖ ‖w‖`.

## Main statements

* `HasBoundedHolomorphicMatrixElements.of_diagonal`: the matrix elements of a family of diagonal
  operators on `PiLp 2 E` whose blocks have bounded holomorphic extensions extend
  holomorphically, with the same bound.

## References

* Supplement `S-lem:top-taylor`(ii), proof: the operators at the complex pairs are holomorphic and
  bounded, and Cauchy's estimate bounds their coefficients.
-/

@[expose] public section

open Metric Filter
open scoped Topology InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {f : X → PiLp 2 E →L[ℝ] PiLp 2 E} {x : X} {ρ M : ℝ}

namespace HasBoundedHolomorphicMatrixElements

/-- **The matrix elements of diagonal operators with bounded holomorphic blocks extend
holomorphically**: let `f` be a family of operators on `PiLp 2 E`.  If along every line
`t ↦ x + t • v`, `‖v‖ ≤ 1`, there are functions `β_i : ℂ → E i → E i → ℂ`, complex
differentiable in `z` and bounded by `M ‖u‖ ‖w‖` on the disc of radius `ρ` about `0`, such that
at the real `t` near `0` the component `i` of `f (x + t • v) w` has the matrix elements
`⟪u, (f (x + t • v) w)_i⟫ = Re β_i(t, u, w_i)` (so that it depends on `w_i` only), then the
matrix elements of `f` extend holomorphically to the disc with the bound `M`: the extensions are
`Σ_i β_i(z, u_i, w_i)` (`of_re`). -/
theorem of_diagonal (hM : 0 ≤ M)
    (h : ∀ v : X, ‖v‖ ≤ 1 → ∃ β : (i : ι) → ℂ → E i → E i → ℂ,
      (∀ i u w, DifferentiableOn ℂ (fun z ↦ β i z u w) (ball 0 ρ)) ∧
      (∀ i, ∀ z ∈ ball (0 : ℂ) ρ, ∀ u w, ‖β i z u w‖ ≤ M * ‖u‖ * ‖w‖) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ w i u, ⟪u, (f (x + t • v) w).ofLp i⟫_ℝ = (β i t u (w.ofLp i)).re) :
    HasBoundedHolomorphicMatrixElements f x ρ M := by
  refine of_re fun v hv ↦ ?_
  obtain ⟨β, hβ, hβM, hf⟩ := h v hv
  refine ⟨fun z u w ↦ ∑ i, β i z (u.ofLp i) (w.ofLp i),
    fun u w ↦ DifferentiableOn.fun_sum fun i _ ↦ hβ i _ _, fun z hz u hu w hw ↦ ?_, ?_⟩
  · -- bounded by `M ‖u‖ ‖w‖` (Cauchy–Schwarz over `ι`)
    have hcs : ∑ i, ‖u.ofLp i‖ * ‖w.ofLp i‖ ≤ ‖u‖ * ‖w‖ := by
      rw [PiLp.norm_eq_of_L2 u, PiLp.norm_eq_of_L2 w]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    calc ‖∑ i, β i z (u.ofLp i) (w.ofLp i)‖
        ≤ ∑ i, M * (‖u.ofLp i‖ * ‖w.ofLp i‖) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (hβM i z hz _ _).trans_eq (mul_assoc _ _ _))
      _ = M * ∑ i, ‖u.ofLp i‖ * ‖w.ofLp i‖ := by rw [Finset.mul_sum]
      _ ≤ M * (1 * 1) := by
          gcongr
          exact hcs.trans (mul_le_mul hu hw (norm_nonneg _) zero_le_one)
      _ = M := by ring
  · filter_upwards [hf] with t ht u w
    rw [Complex.re_sum, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (ht w i _).symm

end HasBoundedHolomorphicMatrixElements
