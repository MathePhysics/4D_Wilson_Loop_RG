module

public import CoreLean.WilsonLoop.Lattice.Resample

/-!
# The resamplings of disjoint sets of bonds commute

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation` and
the remark after it) resamples the field in every treated component `X`, on the bonds with an end
in its box `Λ_X`, with a law `ν_X` which reads the field in `X` only; "the operations of different
components commute, since the measure `ν_X` depends on the field in `X` only".  This file proves
the abstract form: for disjoint sets `B₁`, `B₂` of bonds and kernels `κ₁`, `κ₂`, each of which
does not read the field on the other's set, the two resamplings commute.

## Main statements

* `GField.glue_comm`: gluing along disjoint sets of bonds commutes.
* `GField.lintegral_comp_resampleKernel`: the integral against the composite of two resampling
  kernels, as an iterated integral over the values on `B₂` and then on `B₁`.
* `GField.resampleKernel_comp_comm`: the resampling kernels of disjoint sets of bonds, with kernels
  which do not read the other's set, commute.
* `GField.resample_comm`: hence the resamplings of a measure commute.
* `GField.map_compProd_compProd_glue`: the joint law of a variable `x` of law `μ` and of the field
  `π x` resampled on `B₂` and then on `B₁` is `μ ⊗ₘ (ρ₁ ∘ₖ ρ₂)(π ·)`, `ρᵢ` the resampling
  kernels; with `resampleKernel_comp_comm`, the resamplings of the terms of an expansion commute
  (`ExpansionTerm.complexIntegral_resample_resample_comm`, `Core/TermResample.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} {B₁ B₂ : Finset (Fin 4 × Site m)}

/-- **Gluing along disjoint sets of bonds commutes.** -/
theorem glue_comm (hB : Disjoint B₁ B₂) (v₁ : B₁ → G.carrier) (v₂ : B₂ → G.carrier)
    (V : GField G m) : glue B₁ v₁ (glue B₂ v₂ V) = glue B₂ v₂ (glue B₁ v₁ V) := by
  funext μ x
  by_cases h₁ : (μ, x) ∈ B₁
  · rw [glue_of_mem h₁, glue_of_notMem (Finset.disjoint_left.1 hB h₁), glue_of_mem h₁]
  by_cases h₂ : (μ, x) ∈ B₂
  · rw [glue_of_notMem h₁, glue_of_mem h₂, glue_of_mem h₂]
  · rw [glue_of_notMem h₁, glue_of_notMem h₂, glue_of_notMem h₂, glue_of_notMem h₁]

variable (κ₁ : Kernel (GField G m) (B₁ → G.carrier)) (κ₂ : Kernel (GField G m) (B₂ → G.carrier))
  [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]

/-- **The integral against the composite of two resampling kernels**: resampling `W` on `B₂` with
`κ₂` and then on `B₁` with `κ₁` integrates `g` to
`∫⁻ ∫⁻ g(glue v₁ (glue v₂ W)) dκ₁(glue v₂ W)(v₁) dκ₂(W)(v₂)`. -/
theorem lintegral_comp_resampleKernel (W : GField G m) {g : GField G m → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ W', g W' ∂(resampleKernel B₁ κ₁ ∘ₖ resampleKernel B₂ κ₂) W =
      ∫⁻ v₂, ∫⁻ v₁, g (glue B₁ v₁ (glue B₂ v₂ W)) ∂κ₁ (glue B₂ v₂ W) ∂κ₂ W := by
  rw [Kernel.lintegral_comp _ _ _ hg, resampleKernel_apply,
    lintegral_map (hg.lintegral_kernel (κ := resampleKernel B₁ κ₁)) (measurable_glue_left W)]
  refine lintegral_congr fun v₂ ↦ ?_
  rw [resampleKernel_apply, lintegral_map hg (measurable_glue_left _)]

/-- **The resampling kernels of disjoint sets of bonds commute** (Core, the remark after
`def:r-operation`), if each kernel does not read the field on the other's set: resampling on `B₂`
and then on `B₁` is resampling on `B₁` and then on `B₂`. -/
theorem resampleKernel_comp_comm (hB : Disjoint B₁ B₂) (hκ₁ : ∀ v V, κ₁ (glue B₂ v V) = κ₁ V)
    (hκ₂ : ∀ v V, κ₂ (glue B₁ v V) = κ₂ V) :
    resampleKernel B₁ κ₁ ∘ₖ resampleKernel B₂ κ₂ =
      resampleKernel B₂ κ₂ ∘ₖ resampleKernel B₁ κ₁ := by
  refine Kernel.ext_fun fun W g hg ↦ ?_
  rw [lintegral_comp_resampleKernel _ _ _ hg, lintegral_comp_resampleKernel _ _ _ hg]
  simp only [hκ₁, hκ₂]
  rw [lintegral_lintegral_swap (f := fun v₂ v₁ ↦ g (glue B₁ v₁ (glue B₂ v₂ W)))
    (hg.comp ((measurable_glue B₁).comp (measurable_snd.prodMk ((measurable_glue B₂).comp
      (measurable_fst.prodMk measurable_const))))).aemeasurable]
  simp_rw [glue_comm hB]

/-- **The resamplings of a measure on disjoint sets of bonds commute** (Core, the remark after
`def:r-operation`: "the operations of different components commute"), if each kernel does not read
the field on the other's set. -/
theorem resample_comm (hB : Disjoint B₁ B₂) (hκ₁ : ∀ v V, κ₁ (glue B₂ v V) = κ₁ V)
    (hκ₂ : ∀ v V, κ₂ (glue B₁ v V) = κ₂ V) (τ : Measure (GField G m)) :
    resample B₁ κ₁ (resample B₂ κ₂ τ) = resample B₂ κ₂ (resample B₁ κ₁ τ) := by
  rw [resample_eq_comp, resample_eq_comp, resample_eq_comp, resample_eq_comp, Measure.comp_assoc,
    Measure.comp_assoc, resampleKernel_comp_comm κ₁ κ₂ hB hκ₁ hκ₂]

/-- **The joint law of a variable and of its field resampled twice**: for `x` of law `μ` and a
measurable map `π` to the fields, resampling `π x` on `B₂` with `κ₂` and then on `B₁` with `κ₁`
gives the pair `(x, W)` the law `μ ⊗ₘ (ρ₁ ∘ₖ ρ₂)(π ·)`, `ρᵢ` the resampling kernels.  This is the
law of the fields of an expansion term resampled twice (`ExpansionTerm.resample`). -/
theorem map_compProd_compProd_glue {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {π : α → GField G m} (hπ : Measurable π) :
    ((μ ⊗ₘ κ₂.comap π hπ) ⊗ₘ
        κ₁.comap (fun p ↦ glue B₂ p.2 (π p.1)) (measurable_glue_swap.comp (hπ.prodMap
          measurable_id))).map
      (fun q ↦ (q.1.1, glue B₁ q.2 (glue B₂ q.1.2 (π q.1.1)))) =
      μ ⊗ₘ (resampleKernel B₁ κ₁ ∘ₖ resampleKernel B₂ κ₂).comap π hπ := by
  have hΦ : Measurable fun q : (α × (B₂ → G.carrier)) × (B₁ → G.carrier) ↦
      (q.1.1, glue B₁ q.2 (glue B₂ q.1.2 (π q.1.1))) :=
    measurable_fst.fst.prodMk ((measurable_glue B₁).comp (measurable_snd.prodMk
      ((measurable_glue B₂).comp (measurable_fst.snd.prodMk (hπ.comp measurable_fst.fst)))))
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg hΦ]
  refine (Measure.lintegral_compProd (hg.comp hΦ)).trans ?_
  rw [Measure.lintegral_compProd (hg.comp hΦ).lintegral_kernel_prod_right',
    Measure.lintegral_compProd hg]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.comap_apply]
  exact (lintegral_comp_resampleKernel _ _ _ (hg.comp measurable_prodMk_left)).symm

end GField

end WilsonLoop

end CoreLean
