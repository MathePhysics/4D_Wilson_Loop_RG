module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PositiveOpen
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# Analytic families on the Bloch blocks

Let `ρ` be a real representation of a finite abelian group `H` on a finite-dimensional inner
product space `V`, and `ψ₀` a character of `H`.  The blocks `A_j = ι_j^* A ι_j` of the operators
on the real Bloch blocks `X_j` are compressions, so they depend analytically on the operator: the
blocks of an analytic family of linear maps are analytic (`analyticAt_blochBlockMap_apply`), and
the Gaussian integral `∫_{X_j} e^{-⟪x, A_j x⟫/2} dx` of the block of a family whose forms are
analytic on the block, positive definite there at the base point, is analytic
(`analyticAt_blochGaussianIntegral`; it is positive there, `blochGaussianIntegral_pos`).  Positive
definiteness of the form on a block persists along a family whose forms are continuous on the
block (`IsBlochPosDef.eventually_nhds`), in particular along a family whose blocks are continuous
(`IsBlochPosDef.eventually_nhds_of_blochBlockMap`).  None of
this needs the operators to commute with the translations: off the operators which commute with
`T_p = ker ψ₀` the blocks are compressions, not restrictions, and these statements still hold.

This is how the restrictions of the normalisations of the levels to the Bloch cosets
(Supplement `S-prop:one-loop-window`, Step 1) are shown to depend analytically on the
configuration.

## Main statements

* `Representation.analyticAt_blochBlockMap_apply_of_mem`: the blocks of a family of linear maps
  which is analytic on the block are analytic; `Representation.analyticAt_blochBlockMap_apply`: so
  are those of an analytic family.
* `Representation.analyticAt_blochBlockMap_projCompress_apply`: for analytic families `A`, `D`
  which commute with `T_p`, the blocks of `(1 - Π_D) A (1 - Π_D)` are analytic where the block of
  `D` is injective.
* `Representation.analyticAt_blochGaussianIntegral`: the Gaussian integrals of the blocks are
  analytic.
* `Representation.IsBlochPosDef.eventually_nhds`,
  `Representation.IsBlochPosDef.eventually_nhds_of_blochBlockMap`: **positive definiteness on a
  block is an open condition**, along a family whose forms, or whose blocks, are continuous.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window`
  (Step 1).
-/

@[expose] public section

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
/-- **The blocks of a family of linear maps which is analytic on the block are analytic**: the
block `ι_{W_j}^* f ι_{V_j}` sees `f` only on `V_j`, and is a continuous linear function of it. -/
theorem analyticAt_blochBlockMap_apply_of_mem {f : E → V →ₗ[ℝ] W}
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hf : ∀ v ∈ ρ.blochBlock ψ₀ j, AnalyticAt ℝ (fun t ↦ f t v) t₀) (v : ρ.blochBlock ψ₀ j) :
    AnalyticAt ℝ (fun t ↦ blochBlockMap ρ σ ψ₀ (f t) j v) t₀ :=
  ((σ.blochBlock ψ₀ j).subtype.adjoint.toContinuousLinearMap.analyticAt _).comp (hf v v.2)

omit [FiniteDimensional ℝ V] in
/-- **The blocks of an analytic family of linear maps are analytic**: the block
`ι_{W_j}^* f ι_{V_j}` is a continuous linear function of `f`. -/
theorem analyticAt_blochBlockMap_apply {f : E → V →ₗ[ℝ] W}
    (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (v : ρ.blochBlock ψ₀ j) :
    AnalyticAt ℝ (fun t ↦ blochBlockMap ρ σ ψ₀ (f t) j v) t₀ :=
  analyticAt_blochBlockMap_apply_of_mem (fun v _ ↦ hf v) v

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

/-! ### Positive definiteness on a block is an open condition -/

section Eventually

variable {X : Type*} [TopologicalSpace X] {A : X → V →ₗ[ℝ] V} {x₀ : X}
  {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}

/-- **Positive definiteness on a block is an open condition**: for a family of operators `A x`
whose forms `x ↦ ⟪v, A x v⟫` are continuous at `x₀` on the block `X_j`, if the form of `A x₀` is
positive definite on `X_j`, so is that of `A x` for `x` near `x₀`
(`Submodule.eventually_forall_inner_apply_pos`, the block being finite-dimensional).  Only the
forms on the block enter: the operators need not commute with `T_p`, nor be symmetric. -/
theorem IsBlochPosDef.eventually_nhds (h : ρ.IsBlochPosDef ψ₀ (A x₀) j)
    (hA : ∀ v ∈ ρ.blochBlock ψ₀ j, ContinuousAt (fun x ↦ ⟪v, A x v⟫) x₀) :
    ∀ᶠ x in 𝓝 x₀, ρ.IsBlochPosDef ψ₀ (A x) j :=
  (ρ.blochBlock ψ₀ j).eventually_forall_inner_apply_pos hA h

/-- **Positive definiteness on a block persists along a family whose blocks are continuous**: the
form of `A x` on the block is that of its block `A_j = ι_j^* A ι_j`
(`inner_blochBlockMap_apply_self`), continuous at `x₀` with the block
(`IsBlochPosDef.eventually_nhds`). -/
theorem IsBlochPosDef.eventually_nhds_of_blochBlockMap (h : ρ.IsBlochPosDef ψ₀ (A x₀) j)
    (hA : ∀ w, ContinuousAt (fun x ↦ blochBlockMap ρ ρ ψ₀ (A x) j w) x₀) :
    ∀ᶠ x in 𝓝 x₀, ρ.IsBlochPosDef ψ₀ (A x) j :=
  h.eventually_nhds fun v hv ↦ by
    simpa only [inner_blochBlockMap_apply_self] using
      (continuousAt_const (y := (⟨v, hv⟩ : ρ.blochBlock ψ₀ j))).inner (𝕜 := ℝ) (hA ⟨v, hv⟩)

end Eventually

variable [MeasurableSpace V] [BorelSpace V]

/-- **The Gaussian integral of a block is analytic in the operator**: for operators `A t` whose
forms `t ↦ ⟪v, A t v⟫` are analytic at `t₀` on the block, the form at `t₀` being positive definite
on the block, `t ↦ ∫_{X_j} e^{-⟪x, (A t)_j x⟫/2} dx` is analytic at `t₀`
(`analyticAt_integral_exp_neg_inner_div_two` on the block, whose forms are those of `A t`). -/
theorem analyticAt_blochGaussianIntegral {A : E → V →ₗ[ℝ] V}
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hA : ∀ v ∈ ρ.blochBlock ψ₀ j, AnalyticAt ℝ (fun t ↦ ⟪v, A t v⟫) t₀)
    (h : ρ.IsBlochPosDef ψ₀ (A t₀) j) :
    AnalyticAt ℝ (fun t ↦ ρ.blochGaussianIntegral ψ₀ (A t) j) t₀ :=
  analyticAt_integral_exp_neg_inner_div_two
    (fun x ↦ by simpa only [inner_blochBlockMap_apply_self] using hA x x.2)
    (fun _ hx ↦ by exact inner_blochBlockMap_apply_self_pos h hx) volume

end Representation
