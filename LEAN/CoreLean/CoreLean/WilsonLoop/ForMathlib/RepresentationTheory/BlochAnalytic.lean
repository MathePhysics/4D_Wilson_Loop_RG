import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# Analytic families on the Bloch blocks

Let `ρ` be a real representation of a finite abelian group `H` on a finite-dimensional inner
product space `V`, and `ψ₀` a character of `H`.  The blocks `A_j = ι_j^* A ι_j` of the operators
on the real Bloch blocks `X_j` are compressions, so they depend analytically on the operator: the
blocks of an analytic family of linear maps are analytic (`analyticAt_blochBlockMap_apply`), and
the Gaussian integral `∫_{X_j} e^{-⟪x, A_j x⟫/2} dx` of the block of a family whose forms are
analytic on the block, positive definite there at the base point, is analytic
(`analyticAt_blochGaussianIntegral`; it is positive there, `blochGaussianIntegral_pos`).  None of
this needs the operators to commute with the translations: off the operators which commute with
`T_p = ker ψ₀` the blocks are compressions, not restrictions, and these statements still hold.

This is how the restrictions of the normalisations of the levels to the Bloch cosets
(Supplement `S-prop:one-loop-window`, Step 1) are shown to depend analytically on the
configuration.

## Main statements

* `Representation.analyticAt_blochBlockMap_apply`: the blocks of an analytic family of linear maps
  are analytic.
* `Representation.analyticAt_blochBlockMap_projCompress_apply`: for analytic families `A`, `D`
  which commute with `T_p`, the blocks of `(1 - Π_D) A (1 - Π_D)` are analytic where the block of
  `D` is injective.
* `Representation.analyticAt_blochGaussianIntegral`: the Gaussian integrals of the blocks are
  analytic.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window`
  (Step 1).
-/

open Filter LinearMap MeasureTheory Real
open scoped RealInnerProductSpace Topology

namespace Representation

variable {H V W E : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ψ₀ : AddChar H ℂ} {t₀ : E}

omit [FiniteDimensional ℝ V] in
/-- **The blocks of an analytic family of linear maps are analytic**: the block
`ι_{W_j}^* f ι_{V_j}` is a continuous linear function of `f`. -/
theorem analyticAt_blochBlockMap_apply {f : E → V →ₗ[ℝ] W}
    (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (v : ρ.blochBlock ψ₀ j) :
    AnalyticAt ℝ (fun t ↦ blochBlockMap ρ σ ψ₀ (f t) j v) t₀ :=
  ((σ.blochBlock ψ₀ j).subtype.adjoint.toContinuousLinearMap.analyticAt _).comp (hf _)

/-- **The blocks of `(1 - Π_D) A (1 - Π_D)` are analytic** (Supplement `S-sec:symbols`, "Cosets":
the block of the gauge invariant Hessian `h`): for families `D`, `A` analytic at `t₀` which commute
with `T_p = ker ψ₀` near `t₀`, `ρ` orthogonal and the block of `D t₀` on `j` injective, the block
on `j` of the compression of `A t` by the complement of the range of `D t` is analytic at `t₀`.
Near `t₀` it is the compression of the block of `A t` by the complement of the range of the block
of `D t` (`IsKerIntertwining.blochBlockMap_projCompress_orthogonal_range`), which is analytic
where the block of `D` is injective (`AnalyticAt.projCompress_orthogonal_range`). -/
theorem analyticAt_blochBlockMap_projCompress_apply (hρ : ρ.IsUnitary) {D : E → W →ₗ[ℝ] V}
    {A : E → V →ₗ[ℝ] V} (hD : ∀ w, AnalyticAt ℝ (fun t ↦ D t w) t₀)
    (hA : ∀ v, AnalyticAt ℝ (fun t ↦ A t v) t₀)
    (hint : ∀ᶠ t in 𝓝 t₀, σ.IsKerIntertwining ρ ψ₀ (D t) ∧ ρ.IsKerIntertwining ρ ψ₀ (A t))
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hinj : Function.Injective (blochBlockMap σ ρ ψ₀ (D t₀) j)) (v : ρ.blochBlock ψ₀ j) :
    AnalyticAt ℝ (fun t ↦ blochBlockMap ρ ρ ψ₀ ((A t).projCompress (range (D t))ᗮ) j v) t₀ := by
  refine (AnalyticAt.projCompress_orthogonal_range (analyticAt_blochBlockMap_apply hA j)
    (analyticAt_blochBlockMap_apply hD j) hinj v).congr ?_
  filter_upwards [hint] with t ht
  rw [ht.2.blochBlockMap_projCompress_orthogonal_range ht.1 hρ j]

variable [MeasurableSpace V] [BorelSpace V]

/-- **The Gaussian integral of a block is analytic in the operator**: for operators `A t` whose
forms `t ↦ ⟪v, A t v⟫` are analytic at `t₀` on the block, the form at `t₀` being positive definite
on the block, `t ↦ ∫_{X_j} e^{-⟪x, (A t)_j x⟫/2} dx` is analytic at `t₀`
(`analyticAt_integral_exp_neg_inner_div_two` on the block, whose forms are those of `A t`). -/
theorem analyticAt_blochGaussianIntegral {A : E → V →ₗ[ℝ] V}
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hA : ∀ v ∈ ρ.blochBlock ψ₀ j, AnalyticAt ℝ (fun t ↦ ⟪v, A t v⟫) t₀)
    (h : ∀ v ∈ ρ.blochBlock ψ₀ j, v ≠ 0 → 0 < ⟪v, A t₀ v⟫) :
    AnalyticAt ℝ (fun t ↦ ρ.blochGaussianIntegral ψ₀ (A t) j) t₀ :=
  analyticAt_integral_exp_neg_inner_div_two
    (fun x ↦ by simpa only [inner_blochBlockMap_apply_self] using hA x x.2)
    (fun x hx ↦ by
      rw [inner_blochBlockMap_apply_self]
      exact h _ x.2 (by simpa using hx)) volume

end Representation
