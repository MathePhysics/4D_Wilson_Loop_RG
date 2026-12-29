module

public import CoreLean.WilsonLoop.Core.ChainLink
public import CoreLean.WilsonLoop.Core.DomainPlaquettes

/-!
# Complex averages on the layers of a domain sequence

## Main statement

* `DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages` identifies the
  holomorphic and group averages on layer bonds whose blocks are in the set.

## Implementation notes

The bound on the plaquettes of the two blocks only uses the preceding domain.
The definition of `Scales.complexAverages` is needed only for this comparison.

## References

Core, `def:average`, `lem:average-domain`(ii), `lem:layer-bonds`(ii).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettesOn

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- The holomorphic averages agree with the averages on bonds of a smaller sequence
(Core, `def:average`, `lem:average-domain`(ii)). -/
theorem exists_complexAverages_eq_averages (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} {he : e ≤ S.mT}
      {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {X : Finset (Site S.size)} {U : GField G S.size} {α : ℝ}, 0 ≤ α → α * (S.L : ℝ) ^ 2 ≤ c →
      D.HasSmallPlaquettesOn X U α → ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
        S.bondCells hi b ⊆ X → S.complexAverages U.toConfig i b.1 b.2 =
          (Data.averages hr U i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  rcases Nat.eq_zero_or_pos ((L - 1) / 2) with hL | hL
  · refine ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c, hc, H⟩ := exists_fieldAverage_eq_complexAverage hr hL
  refine ⟨c, hc, ?_⟩
  rintro S rfl e R he D hRM X U α hα hαc hU i hi b hb hbX
  rw [Scales.complexAverages_of_le _ hi, Data.averages_apply_of_le _ _ hi]
  exact (H rfl (by positivity) hαc (hU.plaqLeOnBlocks hα hRM hi hb hbX)).symm

end CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettesOn
