module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn

/-!
# Integration over the free coordinates of a finite set

## Main statement

* `MeasureTheory.Measure.lintegral_piDiracOn_sdiff` removes the coordinates in a second
  finset from a product integral with Dirac masses there.

## Implementation notes

Reindex `Measure.lintegral_piDiracOn` by the finset difference so the integrand can use
`Function.extend` on the original index type. No inclusion between the finsets is needed.

## References

* Core, `def:box-weight`(ii), `prop:box-denominator`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- Integrating with coordinates in `t` fixed at `a` amounts to integrating over `s \ t`
and extending the argument by `a` (Core, `def:box-weight`(ii)). -/
theorem lintegral_piDiracOn_sdiff {ι M : Type*} [DecidableEq ι] [MeasurableSpace M]
    [MeasurableSingletonClass M] (s t : Finset ι) (a : M) (μ : Measure M) [SigmaFinite μ]
    (f : (s → M) → ℝ≥0∞) :
    ∫⁻ x, f x ∂piDiracOn {i | i.1 ∈ t} a μ =
      ∫⁻ w, f (fun i ↦ Function.extend Subtype.val w (fun _ ↦ a) i.1)
        ∂Measure.pi fun _ : ↥(s \ t) ↦ μ := by
  classical
  let T : Set s := {j | j.1 ∈ t}
  let e : {i : s // i ∉ T} ≃ ↥(s \ t) :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ s) (· ∉ t)).trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_sdiff.symm)
  have he := (measurePreserving_piCongrLeft (fun _ : ↥(s \ t) ↦ μ) e).symm
  rw [lintegral_piDiracOn, ← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun w ↦ congrArg f ?_
  funext i
  by_cases hi : i.1 ∈ t
  · simp [Function.extend, hi]
  · have h : i.1 ∈ s \ t := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
    rw [Function.extend_val_apply (p := fun j : s ↦ j ∉ T) hi,
      Function.extend_val_apply (p := (· ∈ s \ t)) h]
    rfl

end MeasureTheory.Measure
