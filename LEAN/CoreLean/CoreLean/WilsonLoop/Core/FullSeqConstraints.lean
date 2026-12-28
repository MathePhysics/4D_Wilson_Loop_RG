module

public import CoreLean.RAF8
public import CoreLean.WilsonLoop.Core.StepLocalisationRows

/-!
# The real constraint rows on a full sequence

## Main statements

* `SeqDom.IsFull.constraints_of_move` identifies the principal constraints of
  data moved on a set of layer bonds with the rows of the localisation field.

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
  have ht : ∃ Q : SeqDom, T = oldSeq Q n := by
    refine ⟨T, ?_⟩
    have hΩ : T.Ω = fun j ↦ if j ≤ n then T.Ω j else ∅ := by
      funext j
      simp [hf j]
    cases T
    unfold oldSeq
    congr 1
  obtain ⟨Q, rfl⟩ := ht
  let A : Form1 N (nn (hS Q) Q.mT Q.k n) :=
    fun μ x ↦ if (μ, x.cast hl) ∈ E then B μ (x.cast hl) else 0
  have ha : ∀ μ x, ‖A μ x‖ < Real.log 2 := by
    intro μ x
    unfold A
    split
    · exact ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans_lt hb
    · rw [norm_zero]; exact (norm_nonneg _).trans_lt hb
  have he : V = oldData Q n (layerData Q U) (AverageHolo.moveC (averaged Q U n) A) := by
    funext c
    have hc := (hf.scale_eq c).not_lt
    rw [hm, layerData_oldSeq Q n U, oldData_scale_n Q n _ _ c hc, oldData_scale_n Q n _ _ c hc]
    rfl
  rw [he]
  refine ⟨constraintDefined_moved Q U A ha, ?_⟩
  funext c
  rw [principalConstraintField_moved Q hf.le_k U A ha, ite_eq_left (hf.scale_eq c),
    hf.localisationRows_apply _ _ _ _ (fun μ x ↦ G.lie_subset_lieC (hB μ x)), hf.ac_eq]
  change _ • (if ((hf.lbondEquiv c).1, (hf.lbondEquiv c).2.cast hl) ∈ E then
    B (hf.lbondEquiv c).1 ((hf.lbondEquiv c).2.cast hl) else 0) = _
  split
  · rfl
  · exact smul_zero _

end CoreLean.Lattices.SeqDom.IsFull
