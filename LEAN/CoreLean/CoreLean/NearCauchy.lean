module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-! # `prop:near-pairs`, NP5: the second derivative of the background field by Cauchy's estimate

Proof of `prop:near-pairs`, "The background field and its derivatives": "For `‖B‖_∞ < b`, Cauchy's estimate on the disc
of radius `b/‖δB₁‖_∞` for the derivative in the direction `δB₂`, bounded by the first two lines of
`eq:background-derivative`, … give for the second derivative `K₂ = D²𝓗(B)[δB₁, δB₂]` …"

The abstract form (`second_deriv_cauchy`): let `φ` be holomorphic at the points `B + tv`, `|t| ⩽ ρ`, of a complex line
in a complex normed space (the chart gives the holomorphy only at data in `𝔤^c`, and the line stays in `𝔤^c`), `L` a
continuous linear map, and `‖L(Dφ(B + tv)w)‖ ⩽ M` for `|t| = ρ`. Then `‖L(D²φ(B)[v, w])‖ ⩽ M/ρ`: the function
`t ↦ L(Dφ(B + tv)w)` is holomorphic on the closed disc of radius `ρ`, bounded by `M` on its boundary, and its derivative
at `0` is `L(D²φ(B)[v, w])` (chain rule), so that Cauchy's estimate (`norm_deriv_le_of_forall_mem_sphere_norm_le`)
applies.
* `second_deriv_cauchy`. -/

open Set Metric

noncomputable section

namespace CoreLean
namespace NearCauchy

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **Cauchy's estimate for the second derivative along a line.** -/
theorem second_deriv_cauchy [CompleteSpace F] (φ : E → F) (B v : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : ∀ t : ℂ, ‖t‖ ≤ ρ → AnalyticAt ℂ φ (B + t • v)) (L : F →L[ℂ] H) (w : E) {M : ℝ}
    (hM : ∀ t : ℂ, ‖t‖ = ρ → ‖L (fderiv ℂ φ (B + t • v) w)‖ ≤ M) :
    ‖L (fderiv ℂ (fderiv ℂ φ) B v w)‖ ≤ M / ρ := by
  -- the function on the disc
  let g : ℂ → H := fun t => L (fderiv ℂ φ (B + t • v) w)
  have hgd : ∀ t : ℂ, ‖t‖ ≤ ρ → DifferentiableAt ℂ g t := fun t ht => by
    have h1 : DifferentiableAt ℂ (fun t : ℂ => B + t • v) t := (differentiableAt_const _).add
      (differentiableAt_id.smul_const v)
    have h2 := (hφ t ht).fderiv.differentiableAt.comp t h1
    have h3 : DifferentiableAt ℂ (fun t : ℂ => fderiv ℂ φ (B + t • v) w) t :=
      (ContinuousLinearMap.apply ℂ F w).differentiableAt.comp t h2
    exact L.differentiableAt.comp t h3
  have hdc : DiffContOnCl ℂ g (ball 0 ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hρ.ne']
    intro t ht
    exact (hgd t (by simpa using ht)).differentiableWithinAt
  have hC : ∀ t ∈ sphere (0 : ℂ) ρ, ‖g t‖ ≤ M := fun t ht =>
    hM t (by rw [mem_sphere_zero_iff_norm] at ht; exact ht)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc hC
  -- the derivative of `g` at `0`
  have hderiv : deriv g 0 = L (fderiv ℂ (fderiv ℂ φ) B v w) := by
    have h0 := hφ 0 (by simp [hρ.le])
    rw [zero_smul, add_zero] at h0
    have h1 : HasDerivAt (fun t : ℂ => B + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add B
    have h2 : HasFDerivAt (fderiv ℂ φ) (fderiv ℂ (fderiv ℂ φ) B) (B + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]
      exact h0.fderiv.differentiableAt.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
    have h4 := ((ContinuousLinearMap.apply ℂ F w).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h3)
    have h5 := L.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h4
    exact h5.deriv
  rw [← hderiv]
  exact hcauchy

end NearCauchy
end CoreLean

end
