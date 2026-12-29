module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Averaging
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityMap
public import CoreLean.WilsonLoop.ForMathlib.Probability.Kernel.SmulAverage

/-!
# Averaging the image of an invariant measure in a slice of a group action

Let a monoid `M` act measurably on `β`, and let `s : β → M` be any measurable map.  In the
applications `M` is a group and `s` a choice of gauge: `b ↦ s b • b` puts the points into a slice of
the action.  Let `γ` be a probability measure on `M` which is invariant under the right translations
by the values of `s`, and `μ` a measure on `β` which is invariant under the action.  Then the image
of `μ` under `b ↦ s b • b`, averaged over `γ` (`Measure.smulAverage`), is `μ` again:
`((μ.map (b ↦ s b • b)) ⊗ γ).map ((b, g) ↦ g • b) = μ`.
In words: a random point of the slice, moved by a random element of `M`, has the law `μ`.
If moreover `b ↦ f (s b • b)` is invariant under the action, the same holds for the measure with the
density `f` on the slice, and the average has the density `b ↦ f (s b • b)`.

The proof is Fubini's theorem:
`∫∫ f(g • s b • b) dγ(g) dμ(b) = ∫∫ f(g • b) dγ(g) dμ(b) = ∫∫ f(g • b) dμ(b) dγ(g) = ∫ f dμ`.

## Implementation notes

The invariance of `μ` is asked for `γ`-almost every element only, and that of `γ` for the
translations by the values of `s` only: in the application `γ` is carried by a subgroup, the gauge
transformations of a set of points, and is invariant under this subgroup only
(`RootedForest.smulAverage_piDiracOn_haarOn`, Balaban Core `lem:box-slice`).  Mathlib candidate,
with `Measure.smulAverage`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {M β : Type*} [MeasurableSpace M] [MeasurableSpace β]

section SMul

variable [SMul M β] [MeasurableSMul₂ M β] {μ : Measure β} [SFinite μ] {γ : Measure M}
  [IsProbabilityMeasure γ]

/-- **The average of an invariant measure is the measure**: if `γ`-almost every element of `M`
preserves `μ`, then `μ.smulAverage γ = μ`. -/
theorem smulAverage_eq_self (hμ : ∀ᵐ g ∂γ, μ.map (g • ·) = μ) : μ.smulAverage γ = μ :=
  ((measurePreserving_uncurry_of_ae_map_eq (T := fun (g : M) (b : β) ↦ g • b) measurable_smul
    hμ).comp measurePreserving_swap).map_eq

end SMul

variable [Monoid M] [MulAction M β] [MeasurableSMul₂ M β] [MeasurableMul M] {μ : Measure β}
  [SFinite μ] {γ : Measure M} [IsProbabilityMeasure γ] {s : β → M}

/-- **The average of the image of an invariant measure in a slice is the measure**: for any
measurable map `s : β → M`, a measure `μ` preserved by `γ`-almost every element, and `γ` invariant
under the right translations by the values of `s`, the image of `μ` under `b ↦ s b • b`, averaged
over `γ`, is `μ`. -/
theorem smulAverage_map_smul (hs : Measurable s) (hμ : ∀ᵐ g ∂γ, μ.map (g • ·) = μ)
    (hγ : ∀ᵐ b ∂μ, γ.map (· * s b) = γ) : (μ.map fun b ↦ s b • b).smulAverage γ = μ := by
  have hr : Measurable fun b ↦ s b • b := hs.smul measurable_id
  conv_rhs => rw [← smulAverage_eq_self hμ]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have hF : Measurable fun b ↦ ∫⁻ g, f (g • b) ∂γ :=
    (hf.comp measurable_snd_smul_fst).lintegral_prod_right'
  rw [lintegral_smulAverage _ _ hf, lintegral_smulAverage _ _ hf, lintegral_map hF hr]
  refine lintegral_congr_ae (hγ.mono fun b hb ↦ ?_)
  have hfb : Measurable fun g : M ↦ f (g • b) := hf.comp (measurable_id.smul_const b)
  calc ∫⁻ g, f (g • s b • b) ∂γ = ∫⁻ g, f ((g * s b) • b) ∂γ := by simp_rw [mul_smul]
    _ = ∫⁻ g, f (g • b) ∂γ.map (· * s b) := (lintegral_map hfb (measurable_mul_const _)).symm
    _ = ∫⁻ g, f (g • b) ∂γ := by rw [hb]

/-- **The average of a measure with a density on a slice**: if moreover `b ↦ f (s b • b)` is
invariant under `γ`-almost every element, `μ`-almost everywhere, the measure with the density `f`
with respect to the image of `μ` under `b ↦ s b • b`, averaged over `γ`, has the density
`b ↦ f (s b • b)` with respect to `μ`.  Here too `s` is any measurable map. -/
theorem smulAverage_withDensity_map_smul (hs : Measurable s) (hμ : ∀ᵐ g ∂γ, μ.map (g • ·) = μ)
    (hγ : ∀ᵐ b ∂μ, γ.map (· * s b) = γ) {f : β → ℝ≥0∞} (hf : Measurable f)
    (hsγ : ∀ᵐ g ∂γ, ∀ᵐ b ∂μ, f (s (g • b) • g • b) = f (s b • b)) :
    ((μ.map fun b ↦ s b • b).withDensity f).smulAverage γ =
      μ.withDensity fun b ↦ f (s b • b) := by
  have hr : Measurable fun b ↦ s b • b := hs.smul measurable_id
  rw [← map_withDensity_comp μ hr hf]
  refine smulAverage_map_smul hs ?_ ((withDensity_absolutelyContinuous μ _).ae_le hγ)
  filter_upwards [hμ, hsγ] with g hg hsg
  have h := map_withDensity_comp μ (measurable_const_smul g) (hf.comp hr)
  rw [hg] at h
  exact (congrArg _ (withDensity_congr_ae hsg).symm).trans h

end MeasureTheory.Measure
