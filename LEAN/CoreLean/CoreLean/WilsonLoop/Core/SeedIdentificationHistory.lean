module

public import CoreLean.WilsonLoop.Core.SeedIdentificationTerms
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# History sections for a product of components

Core, `def:history`, the paragraph after `lem:step-factors-component` and
`lem:operation-seeds`(iii)–(v). The history assertion for a term gives a
statement for almost every tuple. The product of the separately retained
spaces requires a statement at every tuple. The distinction persists when
all the sections have full measure.
-/

@[expose] public section

open MeasureTheory

namespace CoreLean.WilsonLoop

/-- A history exists for almost every tuple of component fields whose
exterior section of nonzero density and tests has positive measure
(Core, the argument after `lem:step-factors-component`). -/
theorem StepFrame.IsConstructed.ae_seedHistory
    {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {n w : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn}
    {Φ : StepFrame C G} (hc : Φ.IsConstructed w ϱ) (i : ϱ.density.Index) :
    let t := ϱ.density.term i
    let f := ϱ.form i
    ∀ᵐ φ ∂f.componentMeasure,
      (Measure.pi fun _ : t.haarBonds ↦ haar G)
        {v | f.totalWeight φ (GField.glue t.haarBonds v (f.rest φ)) ≠ 0 ∧
          t.weight (f.fibrePoint φ v) ≠ 0 ∧ t.testFunction Φ.c (f.fibrePoint φ v) ≠ 0} ≠ 0 →
      ∃ x ∈ t.history, (f.split x).2 = φ := by
  intro t f
  have ht := hc.isStepDensity.isDensity.term i
  filter_upwards [f.ae_ae_fibrePoint ht.ae_history] with φ hφ hp
  obtain ⟨v, hv, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp (ae_restrict_of_ae hφ)
  exact ⟨f.fibrePoint φ v, h hv.1 hv.2.1 hv.2.2, by rw [f.split_fibrePoint]⟩

/-- The complement of the diagonal has full sections on both sides.
It contains no rectangle with both sides of full measure. Thus separate
retention alone does not give the pointwise assertion of `lem:operation-seeds`. -/
theorem seedHistorySections {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [NullSingletonClass μ] :
    (∀ x : X, ∀ᵐ y ∂μ, x ≠ y) ∧ (∀ y : X, ∀ᵐ x ∂μ, x ≠ y) ∧
    ¬ ∃ S T : Set X, (∀ᵐ x ∂μ, x ∈ S) ∧ (∀ᵐ y ∂μ, y ∈ T) ∧
      ∀ x ∈ S, ∀ y ∈ T, x ≠ y := by
  refine ⟨fun x ↦ (μ.ae_ne x).mono fun _ h ↦ h.symm, μ.ae_ne, ?_⟩
  rintro ⟨S, T, hS, hT, hd⟩
  obtain ⟨x, hx, hx'⟩ := (hS.and hT).exists
  exact hd x hx x hx' rfl

end CoreLean.WilsonLoop
