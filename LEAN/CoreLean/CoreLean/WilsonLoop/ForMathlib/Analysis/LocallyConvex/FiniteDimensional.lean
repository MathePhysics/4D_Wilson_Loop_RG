module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

@[expose] public section

/-!
# Seminorms on finite-dimensional normed spaces

A seminorm bounded by a multiple of the norm is continuous.  On a finite-dimensional normed space
over a complete nontrivially normed field every seminorm is so bounded: writing `x = Σ_i x_i b_i` in
a basis, `p x ≤ Σ_i |x_i| p(b_i)`, and the coordinates are continuous linear maps.  The constant is
`C Σ_i p(b_i)` with `C` depending on the space only, so that a family of seminorms which is bounded
at each vector, eventually along a filter, is eventually bounded by one multiple of the norm.

## Main statements

* `Seminorm.continuous_of_le_mul_norm`: a seminorm with `p x ≤ C‖x‖` is continuous.
* `Seminorm.exists_le_sum_finBasis_mul_norm`: `p x ≤ C (Σ_i p(b_i)) ‖x‖` for every seminorm `p`.
* `Seminorm.exists_le_mul_norm_of_finiteDimensional`: `p x ≤ C‖x‖`.
* `Seminorm.continuous_of_finiteDimensional`: `p` is continuous.
* `Seminorm.exists_eventually_le_mul_norm`: a family of seminorms bounded at each vector eventually
  along a filter is eventually bounded by one multiple of the norm.
-/

open Filter

namespace Seminorm

/-- **A seminorm bounded by a multiple of the norm is continuous.** -/
theorem continuous_of_le_mul_norm {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : Seminorm 𝕜 E) {C : ℝ} (h : ∀ x, p x ≤ C * ‖x‖) : Continuous p := by
  refine continuous_of_le (q := C.toNNReal • normSeminorm 𝕜 E)
    (continuous_const.mul continuous_norm) fun x ↦ (h x).trans ?_
  change C * ‖x‖ ≤ C.toNNReal * ‖x‖
  gcongr
  exact Real.le_coe_toNNReal C

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **A bound for all the seminorms of a finite-dimensional space at once**: with the basis
`b = Module.finBasis 𝕜 E`, `p x ≤ C (Σ_i p(b_i)) ‖x‖` for every seminorm `p`, `C ≥ 0` depending on
the space only. -/
theorem exists_le_sum_finBasis_mul_norm :
    ∃ C, 0 ≤ C ∧ ∀ (p : Seminorm 𝕜 E) x, p x ≤ C * (∑ i, p (Module.finBasis 𝕜 E i)) * ‖x‖ := by
  set b := Module.finBasis 𝕜 E
  set e : E →L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) := b.equivFunL.toContinuousLinearMap
  refine ⟨‖e‖, norm_nonneg e, fun p x ↦ ?_⟩
  have hx : ∀ i, ‖b.equivFun x i‖ ≤ ‖e‖ * ‖x‖ := fun i ↦
    (norm_le_pi_norm (e x) i).trans (e.le_opNorm x)
  calc p x = p (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
    _ ≤ ∑ i, p (b.equivFun x i • b i) :=
      Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ i, ‖b.equivFun x i‖ * p (b i) := by simp only [map_smul_eq_mul]
    _ ≤ ∑ i, ‖e‖ * ‖x‖ * p (b i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx i) (apply_nonneg p _)
    _ = ‖e‖ * (∑ i, p (b i)) * ‖x‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **A seminorm on a finite-dimensional normed space is bounded by a multiple of the norm.** -/
theorem exists_le_mul_norm_of_finiteDimensional (p : Seminorm 𝕜 E) :
    ∃ C, ∀ x, p x ≤ C * ‖x‖ :=
  let ⟨_, _, hC⟩ := exists_le_sum_finBasis_mul_norm (𝕜 := 𝕜) (E := E)
  ⟨_, hC p⟩

/-- **A seminorm on a finite-dimensional normed space is continuous.** -/
theorem continuous_of_finiteDimensional (p : Seminorm 𝕜 E) : Continuous p :=
  let ⟨_, hC⟩ := p.exists_le_mul_norm_of_finiteDimensional
  p.continuous_of_le_mul_norm hC

/-- **A family of seminorms on a finite-dimensional space which is bounded at each vector,
eventually along a filter, is eventually bounded by one multiple of the norm.** -/
theorem exists_eventually_le_mul_norm {α : Type*} {l : Filter α} (p : α → Seminorm 𝕜 E)
    (h : ∀ x, ∃ C, ∀ᶠ a in l, p a x ≤ C) : ∃ C, ∀ᶠ a in l, ∀ x, p a x ≤ C * ‖x‖ := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_le_sum_finBasis_mul_norm (𝕜 := 𝕜) (E := E)
  choose C hC using fun i ↦ h (Module.finBasis 𝕜 E i)
  refine ⟨C₀ * ∑ i, C i, (eventually_all.2 hC).mono fun a ha x ↦ (hb (p a) x).trans ?_⟩
  gcongr with i
  exact ha i

end Seminorm
