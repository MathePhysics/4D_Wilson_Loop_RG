module

public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.MinimiserSetting

/-!
# The localised sequences in the setting of a minimiser
-/


@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}


namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

end MinimiserConstants


namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  (H : HistoryTests C G) {r : ℝ} {L : ℕ}

namespace MinimiserSetting

variable {H} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc)
include hS


section Localised

variable {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R} {eMc' M₁ : ℕ}
  {heMc' : eMc' ≤ C.mT} {heMc'_le : eMc' ≤ e} {hR : 27 ≤ R} {p : ℕ} {hp : p ≤ C.k}
  {X : Finset (Site C.size)}

/-- **A union `X` of cubes of the side `L M_c'`, `M_c' ≥ M_c`, is a support of the sequences
localised to it with the block size `M_c'`** (Core, the remark after `def:minimal-sequence` and
`def:localised-sequence`; `DomainSeq.localisedSeqSupport`), for the numbers `M₁`, `R₂` of `K`; the
distance `M₁ > 0` of the localised sequence is arbitrary.  Cases are the support `𝖸` of a boundary
field (`MinimiserSetting.boundarySupport`) and a component as a support of the localised sequences
of its stages (`MinimiserSetting.stageSupport`). -/
def localisedSupport (hle : eMc ≤ eMc') (hM₁ : 0 < M₁) {hg : eMc' + 1 ≤ C.mT + C.k}
    (hX : (C.grid (eMc' + 1) hg).IsUnion X) :
    (D.localisedSeq eMc' M₁ X heMc' heMc'_le hR p hp).Support K.eM₁ hS.eM₁_le K.R₂ :=
  DomainSeq.localisedSeqSupport
    (hX.of_dvd (Scales.grid_side_dvd _ _
      (((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans hle).trans (Nat.le_succ _))))
    (fun _ ↦ hX) hM₁
    (le_trans (by rw [hS.L_eq]; exact hS.L_eq ▸ hS.R₂_mul_M₁_le)
      (Nat.pow_le_pow_right C.L_pos hle))

end Localised

end MinimiserSetting

end HistoryTests

end WilsonLoop

end CoreLean
