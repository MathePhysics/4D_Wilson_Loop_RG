module

public import CoreLean.WilsonLoop.Core.OldSeqConstraints

/-!
# The real constraint rows on a full sequence

## Main statements

* `SeqDom.IsFull.constraints_of_move` identifies the principal constraints of
  data moved on a set of layer bonds with the rows of the localisation field: the case of a full
  sequence of `Lattices.SeqDom.constraints_of_move`, on which every bond of the layers has the
  scale `n` and its first end in `Ω_n = 𝕋`.

## References

* Core `prop:action-fluctuation`, `eq:parameter-step-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.Lattices.SeqDom.IsFull

open SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational

variable {N l n : ℕ} [NeZero N] [NeZero l] {G : GaugeGroup N} {T : SeqDom}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- On a full layer, moving the data on `E` changes exactly those constraint
rows, by `B / aₙ` (Core `prop:action-fluctuation`, remark). -/
theorem constraints_of_move (hf : T.IsFull n) (hG : G.LieInput)
    (hl : nn (hS T) T.mT T.k n = l) (E : Finset (Fin 4 × Site l))
    {B : Form1 N l} (hB : ∀ μ x, B μ x ∈ G.lie) (hb : ‖B‖ < Real.log 2)
    {U : Config N (SequenceAverages.N0 T)} {V : LBond T → GLN}
    (hm : ∀ c, let b := ((hf.lbondEquiv c).1, (hf.lbondEquiv c).2.cast hl)
      V c = expU (Complex.I • (if b ∈ E then B b.1 b.2 else 0)) * layerData T U c) :
    RetainedNearbyConstraintDefined T V (layerData T U) ∧
      principalConstraintField T V (layerData T U) = T.localisationRows hG hl E B := by
  classical
  let A : Form1 N l := fun μ x ↦ if (μ, x) ∈ E then B μ x else 0
  have hA : ∀ μ x, A μ x ∈ G.lie := fun μ x ↦ by
    unfold A
    split
    · exact hB _ _
    · exact G.zero_mem_lie
  have hAb : ‖A‖ < Real.log 2 := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun μ ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun x ↦ ?_) hb
    unfold A
    split
    · exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
    · simp
  rw [show T.localisationRows hG hl E B = T.localisationRows hG hl E A from
    localisationRows_congr fun b hb ↦ (ite_eq_left hb).symm]
  refine SeqDom.constraints_of_move (fun j hj ↦ ?_) hf.le_k hG hl E hA hAb
    (fun c _ hr ↦ ite_eq_right fun hc ↦ hr ((hf.isLevelRow_iff hl E c).2 hc))
    (fun c hc ↦ absurd (hf.scale_eq c) hc.ne) (fun c _ ↦ hm c)
  rw [hf j, ite_eq_right (by omega)]

end CoreLean.Lattices.SeqDom.IsFull
