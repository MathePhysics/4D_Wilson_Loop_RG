module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
import CoreLean.WilsonLoop.Core.RegularAverageFieldValues
import CoreLean.WilsonLoop.Core.RegularAverageSecondValues

/-!
# The averages of a regular gauge field: the values in `𝔤^c`

The field `Y_U(Z)` of a small form `Z` with values in `𝔤^c`, and the second entry of the
pull-back of forms with values in `𝔤^c`, have their values in `𝔤^c` on the bonds of `X`.

## Main statements

* `exists_regularAverageValues`: a number `c ∈ (0, 1]` with `RegularAverageValues`.

## References

Supplement `lem:regular-averages` (all forms have their values in `𝔤^c`), `eq:moved-average-field`,
`eq:pull-back`, `def:regular-families`. Core `prop:relative-average`, `lem:average-domain`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`, the values in `𝔤^c`**: the number `c ∈ (0, 1]` exists,
depending on `L` and `G` only.

The Supplement uses these values and does not state them: its forms all have their values in `𝔤^c`,
and the moved pairs of `lem:moved-families` lie in `𝔘^c`. The field `Y_U(Z)` is
`exists_firstMovedField_mem_lieC` (Core `prop:relative-average`(vi)), the second entry is
`exists_pullSecond_mem_lieC`. `RegularAverageValues` asks for any forms with values in `𝔤^c` (no
skew-symmetry of `K`), and for the second entry at every bond of `X`, including the bonds at the
boundary: the backward differences there read averages at sites outside `X`, which read the fields
of run B in the collar of `X`, inside `X⁺`. -/
theorem exists_regularAverageValues [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ c : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageValues G L c := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_firstMovedField_mem_lieC (G := G) L
  obtain ⟨c₂, hc₂, h₂⟩ := exists_pullSecond_mem_lieC (G := G) L
  refine ⟨min c₁ c₂, ⟨lt_min hc₁.1 hc₂.1, (min_le_left _ _).trans hc₁.2⟩, ?_⟩
  intro A s hA j X U αr hset hαr
  exact ⟨fun Z hZ hZc ↦ h₁ s hA hset (hαr.trans (min_le_left _ _)) Z hZ
      (hZc.trans (min_le_left _ _)),
    h₂ s hA hset (hαr.trans (min_le_right _ _))⟩

end WilsonLoop

end CoreLean
