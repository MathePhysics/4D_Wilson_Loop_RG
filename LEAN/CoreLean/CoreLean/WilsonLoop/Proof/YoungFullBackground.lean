module

public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers
public import CoreLean.WilsonLoop.Proof.StoppedLayers

/-!
# The background of a young term on the whole torus

Supplement `prop:two-run-stopping` compares the actions of the two backgrounds on the
whole torus. Core `def:density`(i) specifies a minimum on the enlarged support `W⁺`
of each label. Outside that support the field used in the action continues the minimum
by the layer-zero datum. For a young term with birth threshold greater than one there
are no bonds on which this continuation is needed.

## Main statements

* `StoppingTerms.ComponentHistory.IsYoung.supportPlus_eq_univ` identifies `W⁺` with the torus.
* `CoreTerm.IsDensityTerm.isMinimal_restrict_univ_backgroundField` gives the full minimum
  at a field of any positive-order density term with this support.
* `StoppingTerms.ComponentHistory.IsYoung.background_bounds` gives that minimum and the
  scaled plaquette bound `B₃ ε` for the same field under the orbit and data hypotheses.

## Implementation notes

Work with one constituent at a time, before integration. The label determines the
sequence of domains, while the constituent supplies the datum and the representative
of the minimum. Regularity holds for every member of the minimal orbit, so the field
used in the action can also be used for the plaquette estimates.

## References

* [WL] `eq:young-old`, `eq:data-parameter`.
* Supplement `prop:two-run-stopping`, `def:equal-data`, `eq:two-minima`.
* Core `def:density`(i),(iv), `def:minimal`(ii), `thm:minimiser`(i).
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- Full support in Supplement `prop:two-run-stopping`. At positive order, youth
([WL] `eq:young-old`) with threshold `b > 1` fills `Ω₁`, which lies in `W ⊆ W⁺`.
At order zero the support is full by definition. -/
theorem StoppingTerms.ComponentHistory.IsYoung.supportPlus_eq_univ
    {W : ℂ} {L n b : ℕ} {A : StoppingTerms W L n} {H : A.ComponentHistory}
    {i : A.expansion.Index} (hy : H.IsYoung b i) (hb : 1 < b) :
    (A.label i).supportPlus = univ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact (A.label i).supportPlus_of_ord_eq_zero hn
  have h := ((A.label i).Ω_one_subset_support hn).trans (A.label i).support_subset_supportPlus
  rw [hy.Ω_eq_univ hb hn] at h
  exact Subset.antisymm (subset_univ _) h

/-- Core `def:density`(i),(iv) and `def:minimal`(ii) on the whole torus. When `W⁺`
is full, restricting the field used in the action recovers the constituent's minimum
at every history point where the test is nonzero. Order zero is excluded because
the prescribed datum there need not be regular. -/
theorem CoreTerm.IsDensityTerm.isMinimal_restrict_univ_backgroundField
    {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {t : CoreTerm C G n} {c : DensityConstants C G}
    {D : DensityCouplings N C} {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp)
    (hn : 1 ≤ n) (hW : t.label.supportPlus = univ)
    {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    IsMinimal c.hr t.label.toDomainSeq univ c.hG c.a₀v (t.data x)
      (SupportField.restrict univ (t.backgroundField x)) := by
  rw [← hW, t.backgroundField_eq, SupportField.restrict_extend]
  exact ht.background_isMinimal hn x hx hχ

/-- The full minimum for Supplement `eq:two-minima` and its layer plaquette bound
in `prop:two-run-stopping`, for either run at a field of a young constituent.

The constituent with its label and density certificate is assumed here (expected
from Supplement `lem:matched-terms` and Core `def:density`). The orbit hypothesis
for this sequence and these constants is assumed here (expected from Supplement
`def:equal-data` and Core `thm:minimiser`), as are regularity of this datum and
`ε ≤ c.a₁v` (expected from [WL] `eq:data-parameter` at small coupling). -/
theorem StoppingTerms.ComponentHistory.IsYoung.background_bounds
    {N L n b : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {W : ℂ} {A : StoppingTerms W L n} {H : A.ComponentHistory} {i : A.expansion.Index}
    (hy : H.IsYoung b i) (hb : 1 < b) (hn : 1 ≤ n)
    {t : CoreTerm A.cubeSystem G n} (hl : t.label = A.label i)
    {c : DensityConstants A.cubeSystem G} {D : DensityCouplings N A.cubeSystem}
    {Sp : DensitySpaces N A.cubeSystem} (ht : t.IsDensityTerm c D Sp)
    {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0)
    (hO : MinimalOrbit c.hr (A.label i).toDomainSeq univ c.hG c.a₀v c.a₁v c.minimiser.B₃)
    {ε : ℝ} (he : ε ≤ c.a₁v)
    (hV : IsRegularData c.hr (A.label i).toDomainSeq univ (t.data x) ε) :
    IsMinimal c.hr (A.label i).toDomainSeq univ c.hG c.a₀v (t.data x)
        (SupportField.restrict univ (t.backgroundField x)) ∧
    (A.label i).LayerPlaquettesLE (t.backgroundField x) (fun _ ↦ c.minimiser.B₃ * ε) := by
  have hW := hy.supportPlus_eq_univ hb
  have hmin := ht.isMinimal_restrict_univ_backgroundField hn (by rw [hl, hW]) hx hχ
  rw [hl] at hmin
  refine ⟨hmin, ?_⟩
  have hreg : SupportField.restrict (A.label i).supportPlus (t.backgroundField x) ∈
      regularFields (A.label i).toDomainSeq (A.label i).supportPlus c.hG
        (c.minimiser.B₃ * ε) := by
    rw [hW]
    exact hO.mem_regularFields_of_isMinimal hV.nonneg he hV hmin
  have hplaq := Label.layerPlaquettesLE_extend_of_mem_regularFields
    (mul_nonneg c.minimiser.B₃_nonneg hV.nonneg) hreg 1
  rwa [hW, SupportField.extend_restrict_univ] at hplaq

end CoreLean.WilsonLoop
