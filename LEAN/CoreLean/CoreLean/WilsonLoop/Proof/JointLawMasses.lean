module

public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.HistoryRunMassBound
public import CoreLean.WilsonLoop.Proof.RetainedHistoryKey

/-!
# Masses of labels with histories from equality of joint laws

## Main statements

* `MarkedDensity.exists_regionHistory_key_iff` reads a predicate of the label and the history of
  regions from the key of a term.
* `MarkedDensity.SameJointLaw.sameHistoryMasses` selects a label and a history of regions
  when the step answers in the marks recover those regions.
* `TubeSetting.HasJointLaws.sameHistoryMasses` compares the concrete history measure with
  the selected run of the Core, with the histories by descent needed in [WL]
  `prop:large-field-weight`.

## Implementation notes

The test is constant one on the fields. Finiteness of the two total masses lets us recover
the masses from their real values. We test the step answers only through the current order.
Above it, every region history is extended by the whole torus.

## References

[WL] `thm:densities`, `eq:term-integral`, `eq:history-quantities`, `prop:large-field-weight`.
Core `thm:r-operation`, `eq:r-exponentiation`.
-/

public section

open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- A predicate of the label and the history of regions of a term is a predicate of its key, if
the histories are read from the step answers in the marks ([WL] `eq:history-quantities`).
Above the order `n` every history is the whole torus, so these answers determine it. -/
theorem MarkedDensity.exists_regionHistory_key_iff {hn : n ≤ C.k} (d : MarkedDensity C G n hn)
    {H : d.density.Index → RegionHistory C n}
    (hH : ∀ i j, j ≤ n → (H i).Z j = CubeSystem.stepSites (d.marks i) j)
    (p : Label C n × RegionHistory C n → Prop) (i : d.density.Index) :
    (∃ r : RegionHistory C n, (∀ j ≤ n, r.Z j = CubeSystem.stepSites (d.key i).2 j) ∧
      p ((d.key i).1, r)) ↔ p ((d.density.term i).label, H i) := by
  refine ⟨fun ⟨r, hr, hp⟩ ↦ ?_, fun hp ↦ ⟨H i, hH i, hp⟩⟩
  have e : r = H i := RegionHistory.ext <| funext fun j ↦ by
    rcases le_or_gt j n with hj | hj
    · exact (hr j hj).trans (hH i j hj).symm
    · rw [RegionHistory.Z_of_lt _ _ hj, RegionHistory.Z_of_lt _ _ hj]
  exact e ▸ hp

/-- The masses at a given label and history agree if both histories are read from the
step answers in the marks ([WL] `eq:history-quantities`) and the joint laws agree.
Several terms may have the same marks. -/
theorem MarkedDensity.SameJointLaw.sameHistoryMasses {hn : n ≤ C.k}
    {s s' : MarkedDensity C G n hn} [Finite s.density.Index] [Finite s'.density.Index]
    (h : s.SameJointLaw (fun _ _ ↦ 1) s' (fun _ _ ↦ 1))
    (hs : s.density.totalMass ≠ ∞) (hs' : s'.density.totalMass ≠ ∞)
    {R : s.density.Index → RegionHistory C n} {R' : s'.density.Index → RegionHistory C n}
    (hr : ∀ i j, j ≤ n → (R i).Z j = CubeSystem.stepSites (s.marks i) j)
    (hr' : ∀ i j, j ≤ n → (R' i).Z j = CubeSystem.stepSites (s'.marks i) j) :
    s.density.toDensityExpansion.SameHistoryMasses s'.density.toDensityExpansion R R' := by
  intro ℓ r
  have mass_eq (d : MarkedDensity C G n hn) (H : d.density.Index → RegionHistory C n)
      (hH : ∀ i j, j ≤ n → (H i).Z j = CubeSystem.stepSites (d.marks i) j) :=
    (Equiv.subtypeEquivRight (d.exists_regionHistory_key_iff hH (· = (ℓ, r)))).tsum_eq
      fun i ↦ (d.density.term i.1).mass
  exact (mass_eq s R hr).symm.trans <|
    (TermExpansion.SameKeyLaw.tsum_mass_eq h hs hs' fun a ↦
      ∃ r' : RegionHistory C n,
        (∀ j ≤ n, r'.Z j = CubeSystem.stepSites a.2 j) ∧ (a.1, r') = (ℓ, r)).trans
      (mass_eq s' R' hr')

namespace ParameterConstants.TubeSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} {PC : ParameterConstants L}
  {S : PC.TubeSetting}

/-- For [WL] `prop:large-field-weight`, the concrete history and a Core run give equal
masses to each label with its history by descent (`eq:history-quantities`). The joint laws
are assumed here (expected from Core `thm:step-density`, `eq:r-exponentiation`), as is
finiteness of the concrete mass (see `totalMass_historyDensity_ne_top`). -/
theorem HasJointLaws.sameHistoryMasses {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.HasJointLaws 𝔇 β x R) (n : ℕ) (hn : n ≤ S.k)
    (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.SameHistoryMasses
      (R.density n hn).density.toDensityExpansion (S.descentRegions 𝔇 β x n hn)
      (R.descentRegions n hn) := by
  refine (h n hn).sameHistoryMasses hfin (R.totalMass_ne_top n hn) ?_ ?_
  · intro i j hj
    rw [S.descentRegions_Z 𝔇 β x n hn i hj]
    exact (𝔇.stepSites_retainedMarks _ _ n hn i hj).symm
  · exact fun i j hj ↦ R.run.descentRegions_Z_eq_stepSites_index n hn i j hj

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
