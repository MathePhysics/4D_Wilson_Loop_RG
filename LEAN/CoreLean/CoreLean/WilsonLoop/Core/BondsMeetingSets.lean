module

public import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# Bonds which meet sets

Two facts on the bonds `Scales.bondsMeeting j Ω` of `T^{(j)}` with an end in a set `Ω` of sites:
a bond with an end in `A` and none in `B` has an end in `A \ B`
(`Scales.subset_bondsMeeting_sdiff`, the analogue of `Set.subset_image_sdiff`), and a bond which
meets two sets has an end in the first within `L^j` of the second
(`Scales.exists_mem_siteNbhd_of_mem_bondsMeeting`).

## Implementation notes

The home of these lemmas is next to `Scales.bondsMeeting` (`Core/MinimalSequence.lean`) and
`Scales.centre_mem_siteNbhd_of_mem_bondsMeeting` (`Core/StepRegionDistance.lean`).  Both files
have thousands of dependents, so the lemmas are collected in this leaf file instead, which only
new files import.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Scales

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k}

/-- **A bond with an end in `A` and none in `B` has an end in `A \ B`.** -/
theorem subset_bondsMeeting_sdiff (A B : Finset (Site S.size)) :
    S.bondsMeeting j hj A \ S.bondsMeeting j hj B ⊆ S.bondsMeeting j hj (A \ B) := fun _ hb ↦ by
  obtain ⟨hA, hB⟩ := mem_sdiff.1 hb
  rw [Scales.mem_bondsMeeting, not_or] at hB
  exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hA).imp
    (fun h ↦ mem_sdiff.2 ⟨h, hB.1⟩) fun h ↦ mem_sdiff.2 ⟨h, hB.2⟩)

/-- **A bond which meets two sets has an end in the first within the length `L^j` of the
second**: its two ends are at most `L^j` apart
(`Scales.centre_mem_siteNbhd_of_mem_bondsMeeting`). -/
theorem exists_mem_siteNbhd_of_mem_bondsMeeting {A B : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum j)} (hA : b ∈ S.bondsMeeting j hj A)
    (hB : b ∈ S.bondsMeeting j hj B) : ∃ x ∈ A, x ∈ siteNbhd B (S.L ^ j) := by
  rcases Scales.mem_bondsMeeting.1 hA with h | h
  · exact ⟨_, h, Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hB (Sym2.mem_mk_left _ _)⟩
  · exact ⟨_, h, Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hB (Sym2.mem_mk_right _ _)⟩

end Scales

end WilsonLoop

end CoreLean
