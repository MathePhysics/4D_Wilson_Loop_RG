module

public import CoreLean.RetainedComparisonCritical
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv

/-!
# Regular and critical configurations of two sequences on one torus — `prop:comparison`(i)

Two sequences of domains `S`, `T` with the same blocking factor `L`, the same number `k` of steps
and the same torus (`m_𝕋`) have the same fine lattice (upstream's
`retained_comparison_lattice_size`); they may differ in the block size `M`, the separation `R` and
the domains.  Core `prop:comparison`(i) compares their variational problems: if the domains of `T`
lie in those of `S`, a critical configuration of `S` is critical for `T` (the kernel of the
averages of `T` lies in that of `S`), and a regular configuration of `S` is regular for `T` with
the same constant.  Upstream proves both on supports (`retained_comparison_restrict_critical`,
`retained_comparison_restrict_regular`); this file states them for the torus problems.

## Main statements

* `CoreLean.RetainedVariational.CriticalField.of_Ω_subset`: a critical configuration of `S` is
  critical for `T`.
* `CoreLean.RetainedGauge.RegularField.of_Ω_subset`: a regular configuration of `S` is
  regular for `T`, with the same constant.

## Implementation notes

The configurations of `T` are those of `S` transported along the equality of the fine lattices,
as in upstream's statements.  When the numbers `L`, `k`, `m_𝕋` of the two sequences agree by
definition (the torus sequences of a `DomainSeq`, the minimal sequence of a torus) the transport
is the identity.

## References

* Core `prop:comparison`(i), `def:regular-fields`, `def:minimal`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace RetainedVariational

open Lattices SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S T : SeqDom}

/-- **A critical configuration of a sequence is critical for every sequence on the same torus with
smaller domains** (Core `prop:comparison`(i), the criticality; upstream's
`retained_comparison_restrict_critical` on the support of all the fine sites), when both have
`2L ≤ RM`. -/
theorem CriticalField.of_Ω_subset (hG : G.LieInput) (hL : S.L = T.L) (hk : S.k = T.k)
    (hm : S.mT = T.mT) (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (hΩ : ∀ j (x : Site (SequenceAverages.N0 S)),
      T.ef (retained_comparison_lattice_size S T hL hk hm ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j)
    {U : Config N (SequenceAverages.N0 S)} (hU : CriticalField S hG U) :
    CriticalField T hG (retained_comparison_lattice_size S T hL hk hm ▸ U) := by
  have hcolS : SupportCollar S univ := fun _ _ _ _ ↦ mem_univ _
  have hcolT : SupportCollar T univ := fun _ _ _ _ ↦ mem_univ _
  exact (retained_support_critical_iff (S := T) hG _ hcolT hRMT _).2
    (retained_comparison_restrict_critical S T hG hL hk hm _ _ _ hcolS hcolT hRMS hRMT hΩ
      ((retained_support_critical_iff (S := S) hG _ hcolS hRMS _).1 hU))

end RetainedVariational

namespace RetainedGauge

open Lattices SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S T : SeqDom}

/-- **A regular configuration of a sequence is regular, with the same constant, for every sequence
on the same torus with smaller domains** (Core `prop:comparison`(i), the regularity; upstream's
`retained_comparison_restrict_regular` on the support of all the fine sites). -/
theorem RegularField.of_Ω_subset (hG : G.LieInput) (hL : S.L = T.L) (hk : S.k = T.k)
    (hm : S.mT = T.mT)
    (hΩ : ∀ j (x : Site (SequenceAverages.N0 S)),
      T.ef (retained_comparison_lattice_size S T hL hk hm ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j)
    {α : ℝ} (hα : 0 ≤ α) {U : Config N (SequenceAverages.N0 S)} (hU : RegularField S hG U α) :
    RegularField T hG (retained_comparison_lattice_size S T hL hk hm ▸ U) α := by
  have hB := ((supportedRegularField_restrictSupport_univ_iff (S := S) hG hα _).2 hU).2
  rw [supportedConfigValue_restrictSupport_univ] at hB
  exact (supportedRegularField_restrictSupport_univ_iff (S := T) hG hα _).1
    (retained_comparison_restrict_regular S T hG hL hk hm univ univ _ α hB
      (fun i x _ ↦ hU.1 i x) hΩ fun _ _ ↦ mem_univ _)

end RetainedGauge

end CoreLean
