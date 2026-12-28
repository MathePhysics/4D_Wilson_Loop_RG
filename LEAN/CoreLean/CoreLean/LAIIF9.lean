module

public import CoreLean.GridDG3
public import CoreLean.LACritDefs

@[expose] public section

/-! # The admissibility of the critical quadruple in the form of the grid statements

BALABAN_CORE.tex, `lem:domain-pair-admissible`: the quadruple `(𝐔^Y, 0, 0, J(𝐔^Y))` of the critical pair of `Y`, with
the current at the interior bonds of `Y`, is admissible on `Y^{∼−2}`. `domain_pair_admissible` (`DPA1`) states it on
`𝐞⁻¹(Y^{∼−2})` with the side of the grid `gridSide S (L^{m_M}) n` and the quadruple `⟨𝐔^Y, 0, 0, p_Y⟩`;
`VpairQ_grid2` and `VpairQ_grid_crit2` ask it with the side `piSide m_M n` of the walk torus and the quadruple
`Quad.move 𝐔^Y (0, 0, 0, critP 𝐔^Y)` of `eq:potential-pair` (`VspaceDef`). The two are the same (`gridSide_eq_piSide`,
`moveC_zero`, `critP` is `p_Y`): `admissible_crit_of_DPA` passes from the first to the second, for either family of
domains (`QXT` for `hadmQY`, `QGamXT` for `hadm𝔔Y` when `𝔔` is that family).
* `admissible_crit_of_DPA`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  WalkFamilies WalkBridge WalkLocal RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The admissibility of `lem:domain-pair-admissible` in the form of `VpairQ_grid2`** (see the module
documentation). -/
theorem admissible_crit_of_DPA (hG : G.LieInput) (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw' hC).L ^ (walkSeq S n mw hmw' hC).mM}
    {hR : 12 * (walkSeq S n mw hmw' hC).L ≤ (walkSeq S n mw hmw' hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))} {hD : GridDirichlet (walkSeq S n mw hmw' hC) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    (𝔔 : DomFamily (S := walkSeq S n mw hmw' hC) (hM := hM) (hR := hR) (N := N))
    (Y : Set (Tor (ellT S.L S.mT))) (UY : Config N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
    (h : WalkFamilies.Admissible hD RW 𝔔
      (SeqDom.ef (walkSeq S n mw hmw' hC) ⁻¹' RetainedSmallField.tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)
      ⟨UY, 0, 0, fun μ x => if RetainedSmallField.IsInteriorBond (walkSeq S n mw hmw' hC)
        (SeqDom.ef (walkSeq S n mw hmw' hC) ⁻¹' Y) μ x then current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG UY μ x
        else 0⟩) :
    WalkFamilies.Admissible hD RW 𝔔
      ((walkSeq S n mw hmw' hC).ef ⁻¹' RetainedSmallField.tildeNeg (walkSeq S n mw hmw' hC)
        (piSide (S := walkSeq S n mw hmw' hC) S.mM n) 2 Y)
      (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))),
        (0 : Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))),
        (0 : Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))),
        critP (walkSeq S n mw hmw' hC) hG ((walkSeq S n mw hmw' hC).ef ⁻¹' Y) UY)) := by
  rw [GridMaps.gridSide_eq_piSide] at h
  have hq : Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))),
      (0 : Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))),
      (0 : Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))),
      critP (walkSeq S n mw hmw' hC) hG ((walkSeq S n mw hmw' hC).ef ⁻¹' Y) UY) =
      ⟨UY, 0, 0, fun μ x => if RetainedSmallField.IsInteriorBond (walkSeq S n mw hmw' hC)
        (SeqDom.ef (walkSeq S n mw hmw' hC) ⁻¹' Y) μ x then current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG UY μ x
        else 0⟩ := by
    unfold Quad.move
    rw [smul_zero, AverageHolo.moveC_zero]
    rfl
  rw [hq]
  exact h

end RetainedUnit
end CoreLean
