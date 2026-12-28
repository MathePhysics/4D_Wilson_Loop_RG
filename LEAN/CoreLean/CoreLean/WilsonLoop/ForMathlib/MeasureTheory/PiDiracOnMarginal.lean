module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.MarginalLe

/-!
# Reindexing and marginals of products with Dirac masses on a set of coordinates

`Measure.piDiracOn T a μ` is the product of `μ` off `T` and of the Dirac masses at `a` on `T`.

## Main statements

* `Measure.measurePreserving_comp_piDiracOn`: precomposing with an equivalence `e` of the indices
  maps `piDiracOn T a μ` to `piDiracOn (e ⁻¹' T) a μ`.
* `Measure.lmarginal_piDiracOn`: the marginal over the coordinates of a finite set `s` is the
  integral against `piDiracOn` on the coordinates of `s`.
* `Measure.lintegral_piDiracOn_le_of_forall_le`: for a probability measure `μ`, an integral
  against `piDiracOn T a μ` is at most `c` if, at every point, its integral over the coordinates of
  `s` is.

## Implementation notes

Mathlib candidates, with `Measure.piDiracOn`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι ι' M : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace M] (T : Set ι) (a : M)
  (μ : Measure M)

/-- **Precomposing with an equivalence of the indices** maps `piDiracOn T a μ` to
`piDiracOn (e ⁻¹' T) a μ`. -/
theorem measurePreserving_comp_piDiracOn [SigmaFinite μ] (e : ι' ≃ ι) :
    MeasurePreserving (fun u : ι → M ↦ u ∘ e) (piDiracOn T a μ) (piDiracOn (e ⁻¹' T) a μ) := by
  classical
  have h := (measurePreserving_piCongrLeft (T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ) e).symm
  rw [← piDiracOn_eq_pi, ← piDiracOn_eq_pi_of (e ⁻¹' T) a μ
    (ν := fun i' ↦ T.piecewise (fun _ ↦ dirac a) (fun _ ↦ μ) (e i'))
    (fun _ hi ↦ T.piecewise_eq_of_mem _ _ hi) fun _ hi ↦ T.piecewise_eq_of_notMem _ _ hi] at h
  convert h using 1
  funext u i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

variable [DecidableEq ι]

omit [Fintype ι] in
/-- **The marginal of `piDiracOn T a μ` over the coordinates of a finite set `s`** is the integral
against `piDiracOn` on these coordinates, with the Dirac masses on those in `T`. -/
theorem lmarginal_piDiracOn [DecidablePred (· ∈ T)] (s : Finset ι) (f : (ι → M) → ℝ≥0∞)
    (x : ι → M) :
    (∫⋯∫⁻_s, f ∂T.piecewise (fun _ ↦ dirac a) fun _ ↦ μ) x =
      ∫⁻ y, f (Function.updateFinset x s y) ∂piDiracOn {i : s | i.1 ∈ T} a μ := by
  rw [lmarginal, piDiracOn_eq_pi_of {i : s | i.1 ∈ T} a μ
    (ν := fun i : s ↦ T.piecewise (fun _ ↦ dirac a) (fun _ ↦ μ) i.1)
    (fun _ hi ↦ T.piecewise_eq_of_mem _ _ hi) fun _ hi ↦ T.piecewise_eq_of_notMem _ _ hi]

/-- **An integral against `piDiracOn T a μ` is at most `c` if its integrals over the coordinates
of a finite set `s` are**, at every value of the other coordinates, for a probability measure
`μ` (`lintegral_le_of_lmarginal_le_const`). -/
theorem lintegral_piDiracOn_le_of_forall_le [IsProbabilityMeasure μ] (s : Finset ι)
    {f : (ι → M) → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞}
    (h : ∀ x, ∫⁻ y, f (Function.updateFinset x s y) ∂piDiracOn {i : s | i.1 ∈ T} a μ ≤ c) :
    ∫⁻ x, f x ∂piDiracOn T a μ ≤ c := by
  classical
  have : ∀ i, IsProbabilityMeasure (T.piecewise (fun _ ↦ dirac a) (fun _ ↦ μ) i) :=
    inferInstance
  rw [piDiracOn_eq_pi]
  exact lintegral_le_of_lmarginal_le_const s hf fun x ↦ (lmarginal_piDiracOn T a μ s f x).trans_le
    (h x)

end MeasureTheory.Measure
