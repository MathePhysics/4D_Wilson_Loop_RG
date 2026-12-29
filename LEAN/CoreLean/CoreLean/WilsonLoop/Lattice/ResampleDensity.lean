module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityBind
public import CoreLean.WilsonLoop.Lattice.Resample

/-!
# The resampling of a gauge field and densities

The resampling `GField.resample B κ` of the field on a set `B` of bonds (Core, `def:box-weight`(iv),
`eq:r-prime`) is additive in the measure resampled, and it commutes with a density which does not
read the field on `B`.  These are the two properties which make the operations `𝐑_X` of the Core
(`def:r-operation`(iii), `eq:r-component`: `χ 𝐑̄'_X τ + (1 - χ) 𝐑'_X τ`) of different components
commute (`Core/RComponentComm.lean`).

## Main statements

* `GField.resample_zero`, `GField.resample_add`: the resampling is additive, for every family of
  measures.
* `GField.ae_resampleKernel_eq_of_glue`: the resampling kernel keeps a function which does not read
  the field on `B`.
* `GField.resample_withDensity`: `resample B κ (g τ) = g (resample B κ τ)` for a measurable density
  `g` which does not read the field on `B`, for every measure `τ` and every kernel `κ`
  (`Measure.comp_withDensity_of_ae_eq`).

## References

* Core, `def:box-weight`(iv), `eq:r-prime`, `def:r-operation`, `eq:r-component`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} {B : Finset (Fin 4 × Site m)}

section Family

variable (B) (κ : GField G m → Measure (B → G.carrier))

/-- The resampling of the zero measure is zero. -/
@[simp]
theorem resample_zero : resample B κ 0 = 0 := by
  by_cases hκ : Measurable κ
  · exact (resample_of_measurable hκ).trans (Measure.bind_zero_left _)
  · exact resample_of_not_measurable hκ

/-- **The resampling is additive** in the measure resampled. -/
theorem resample_add (μ ν : Measure (GField G m)) :
    resample B κ (μ + ν) = resample B κ μ + resample B κ ν := by
  by_cases hκ : Measurable κ
  · simp only [resample_of_measurable hκ, Measure.comp_add]
  · simp only [resample_of_not_measurable hκ, add_zero]

end Family

section Kernel

variable (κ : Kernel (GField G m) (B → G.carrier)) {g : GField G m → ℝ≥0∞}

/-- **The resampling kernel keeps a function which does not read the field on `B`**: the fields
drawn from `resampleKernel B κ V` are glued from `V`, so a measurable `g` with
`g(glue v V) = g(V)` takes the value `g(V)` at almost all of them, for every kernel `κ`. -/
theorem ae_resampleKernel_eq_of_glue (hg : Measurable g) (hgB : ∀ v V, g (glue B v V) = g V)
    (V : GField G m) : ∀ᵐ W ∂resampleKernel B κ V, g W = g V := by
  by_cases hκ : IsSFiniteKernel κ
  · rw [resampleKernel_apply, ae_map_iff (measurable_glue_left V).aemeasurable
      (measurableSet_eq_fun hg measurable_const)]
    exact .of_forall fun v ↦ hgB v V
  · simp [resampleKernel, Kernel.prod_of_not_isSFiniteKernel_right _ hκ]

/-- **The resampling on `B` commutes with a density which does not read the field on `B`** (Core,
`eq:r-component`): `κ(·; V) ⊗ (g τ) = g (κ(·; V) ⊗ τ)`, for every measure `τ`, every kernel `κ`
and a measurable `g ≥ 0` with `g(glue v V) = g(V)`.  The resampling does not move the field off
`B`, on which `g` reads it (`ae_resampleKernel_eq_of_glue`, `Measure.comp_withDensity_of_ae_eq`).
-/
theorem resample_withDensity (τ : Measure (GField G m)) (hg : Measurable g)
    (hgB : ∀ v V, g (glue B v V) = g V) :
    resample B κ (τ.withDensity g) = (resample B κ τ).withDensity g := by
  rw [resample_eq_comp, resample_eq_comp, Measure.comp_withDensity_of_ae_eq _ _ hg
    (ae_resampleKernel_eq_of_glue κ hg hgB)]

end Kernel

end GField

end WilsonLoop

end CoreLean
