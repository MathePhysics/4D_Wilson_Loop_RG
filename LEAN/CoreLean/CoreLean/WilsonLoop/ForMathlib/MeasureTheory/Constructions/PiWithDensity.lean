module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Densities with respect to a finite product of measures

A Mathlib candidate, for `Mathlib/MeasureTheory/Integral/Pi.lean`.  Mathlib has Fubini's theorem
for a product of functions of the single variables for the Bochner integral
(`MeasureTheory.integral_fintype_prod_eq_prod`), but not for the lower Lebesgue integral, and it has
the density of a product of two measures with densities (`MeasureTheory.prod_withDensity`), but not
of a finite product.

## Main statements

* `MeasureTheory.lintegral_fintype_prod_eq_prod`: `∫⁻ ∏ i, f i (x i) = ∏ i, ∫⁻ f i`.
* `MeasureTheory.Measure.pi_withDensity`: the product of the measures `f i · μ i` has the density
  `∏ i, f i (x i)` with respect to the product of the measures `μ i`.

## Implementation notes

Two special cases are in the repository: `HaarChartDensity/Charts.lean` has both statements for one
measure `μ` on one space and, for the second, one density (`lintegral_pi_prod`, `pi_withDensity`),
and the library `GaussianBlockSpin` has them for measures on `ℝ`
(`GaussianBlockSpin/ProductDensities.lean`).
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- **Tonelli's theorem for a product of functions of the single variables**, with the variables
indexed by a finite type. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  classical
  have key (s : Finset ι) (x : ∀ i, E i) :
      (∫⋯∫⁻_s, (fun x ↦ ∏ i ∈ s, f i (x i)) ∂μ) x = ∏ i ∈ s, ∫⁻ x, f i x ∂μ i := by
    induction s using Finset.induction_on generalizing x with
    | empty => simp
    | insert i s hi ih =>
      have hm : Measurable fun x : ∀ i, E i ↦ ∏ j ∈ s, f j (x j) :=
        Finset.measurable_fun_prod _ fun j _ ↦ (hf j).comp (measurable_pi_apply j)
      have hmul (x : ∀ i, E i) : (∫⋯∫⁻_s, (fun x ↦ f i (x i) * ∏ j ∈ s, f j (x j)) ∂μ) x =
          f i (x i) * ∏ j ∈ s, ∫⁻ x, f j x ∂μ j := by
        rw [← ih x, lmarginal, lmarginal]
        refine Eq.trans (lintegral_congr fun y ↦ ?_)
          (lintegral_const_mul (f i (x i)) (hm.comp measurable_updateFinset))
        simp [Function.updateFinset, hi]
      simp_rw [Finset.prod_insert hi]
      refine (lmarginal_insert _ (((hf i).comp (measurable_pi_apply i)).mul hm) hi x).trans
        (Eq.trans (lintegral_congr fun y ↦ ?_) (lintegral_mul_const _ (hf i)))
      exact (hmul _).trans (by rw [Function.update_self])
  by_cases h : Nonempty (∀ i, E i)
  · rw [lintegral_eq_lmarginal_univ h.some, key]
  · have : IsEmpty (∀ i, E i) := not_nonempty_iff.1 h
    obtain ⟨i, hi⟩ := isEmpty_pi.1 this
    rw [lintegral_of_isEmpty, Finset.prod_eq_zero (Finset.mem_univ i)
      (lintegral_of_isEmpty (μ i) (f i))]

/-- **The product of measures with densities** has the product of the densities with respect to the
product of the measures. -/
theorem Measure.pi_withDensity {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun x ↦ ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have h : (Set.univ.pi s).indicator (fun x ↦ ∏ i, f i (x i)) =
      fun x ↦ ∏ i, (s i).indicator (f i) (x i) := by
    classical
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), h, lintegral_fintype_prod_eq_prod fun i ↦ (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

end MeasureTheory
