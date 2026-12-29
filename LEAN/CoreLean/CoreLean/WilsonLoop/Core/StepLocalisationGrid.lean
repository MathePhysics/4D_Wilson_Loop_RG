module

public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Core.LocalisationGrid
public import CoreLean.WilsonLoop.Core.StepRegions

/-!
# The grid of the old sequence of a step

## Main definitions

Truncate the new sequence of a step at order `n` and use the walk block size `L^w` on the
resulting old sequence to construct `localisationGrid`. In [WL] `sec:localisation-expansion`
the label before the step has full domains, and the old sequence is full.

## Main statements

* `NoLargeFields.isFull_oldSeq` gives the full layer at the old order.
* `localisationGrid_eq` removes the intermediate exponent used for admissibility.
* `localisationGrid_separation` recovers the separation product `27 M`.

## References

* Core `def:step-setting`, `def:parameter-operators`, `lem:background-admissible`.
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.Label

open RetainedUnit

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {hk : n < C.k}
  (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
  {m w : ℕ} (hm : m ≤ C.eM) (hw : w ≤ m)

namespace NoLargeFields

variable {ℓ} (h : ℓ.NoLargeFields)

include h in
/-- The old sequence is full up to the order of the label, independently of the
choice of the new region and the intermediate reblocking. -/
theorem isFull_oldSeq : (oldSeq ((ℓ.step σ hLR).toDomainSeq.reblock m hm).toSeqDom n).IsFull n := by
  apply DomainSeq.isFull_oldSeq_of_forall_Ω_eq_univ
  intro i hi
  change (ℓ.step σ hLR).Ω i = _
  rw [step_Ω_of_ne σ hLR (by omega), h.Ω_eq_univ hi]

end NoLargeFields

/-- The comparison with `π_n` of the grid of the old sequence at the walk block size.
The parameter cubes have side `M a_n`, independently of `w`. -/
def localisationGrid : StepLocalisationGrid C.toScales C.eM hk.le (C.pi n hk.le) :=
  StepLocalisationGrid.ofDomainSeq ((ℓ.step σ hLR).toDomainSeq.reblock m hm) hk.le hw
    (CubeSystem.le_of_le_k hk.le le_rfl)

/-- The grid of [WL] `sec:localisation-expansion` is independent of the intermediate
block exponent. In particular one can take `m = C.eM` in the chart. -/
theorem localisationGrid_eq {m' : ℕ} (hm' : m' ≤ C.eM) (hw' : w ≤ m') :
    ℓ.localisationGrid σ hLR hm hw = ℓ.localisationGrid σ hLR hm' hw' :=
  (StepLocalisationGrid.ofDomainSeq_reblock _ hk.le _ hm hw).trans
    (StepLocalisationGrid.ofDomainSeq_reblock _ hk.le _ hm' hw').symm

/-- The product of the separation and block size for the walks is `27 M`,
including when the intermediate block size is smaller than `M`. -/
theorem localisationGrid_separation :
    (ℓ.localisationGrid σ hLR hm hw).T.R * C.L ^ w = 27 * C.M :=
  (StepLocalisationGrid.ofDomainSeq_separation ((ℓ.step σ hLR).toDomainSeq.reblock m hm)
    hk.le hw _).trans (DomainSeq.reblock_mul_pow C.toScales hm 27)

end CoreLean.WilsonLoop.Label
