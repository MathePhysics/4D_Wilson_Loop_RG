module

public import CoreLean.WilsonLoop.Core.ResidualBounds

/-!
# Comparison of the gauge-fixing residuals of two runs

For a one-form `A` of run B let `r_B`, `r_A` be the gauge-fixing residuals of the two runs
(`fineResidual`, `coarseResidual`), and let `Q'₁`, `𝓛'` be the block average and its transpose. This
file states the bounds of `r_B`, `r_A`, `r_A - Q'₁r_B`, `𝓛'r_A - r_B` and `D_Ũ r_A` which the
gauge-fixing part of the defect of the one-form operator uses.

## Main definitions

* `Lattices.SeqDom.IsLocalShift.HasResidualBounds`: these five bounds on one local shift.

## Main statements

* `HasResidualBounds.mono`, `HasResidualBounds.mono_rate`: monotonicity in the constant and in the
  rate.

## Implementation notes

`HasResidualBounds` is a hypothesis of the estimates for one local shift. On the local cubes it is
proved in `WilsonLoop.exists_hasResidualBounds`. Its first two bounds are those of each run alone,
which `exists_hasOneRunResidualBounds` proves for every form `A`.

On one shift with one field some constant always exists, since the spaces are finite-dimensional.
The content is a constant which is uniform in the shift, the field and the domain, as on the local
cubes.

## References

Supplement `prop:form-defect`, `eq:projection-defect-core`, `eq:projection-defect-core-bound`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds PairConcrete WilsonLoop
  SmallFieldBlocks WalkLocal

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
  LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace Lattices.SeqDom.IsLocalShift

variable (s : S.IsLocalShift)

/-- **The bounds of the gauge-fixing residuals of two runs** (Supplement `prop:form-defect`,
`eq:projection-defect-core-bound` and “The gauge-fixing part: the sources”), for the one-forms `A`
of run B in the range of the compression to `D`. The right-hand sides are multiples of the weighted
norm of `A` at the block; the last three have the weight `ϖ` of the shell. -/
structure HasResidualBounds (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set (Site (SequenceAverages.N0 s.fine))) (β δ₀ C : ℝ) : Prop where
  /-- The residual of run B on each of its blocks. -/
  fine : ∀ A : Form1 N (SequenceAverages.N0 s.fine), piF1 hG D A = A →
    ∀ w : detB s.fine.toDomSeq, ∀ x ∈ s.fineSites w,
      ‖s.fineResidual hG U D A x‖ ≤ C * gaugeFormNorm s U β A δ₀ w
  /-- The residual of run A on each shared block. -/
  coarse : ∀ A : Form1 N (SequenceAverages.N0 s.fine), piF1 hG D A = A →
    ∀ w : detB s.fine.toDomSeq, ∀ x ∈ s.sharedSites w,
      ‖s.coarseResidual hG U A x‖ ≤ C * gaugeFormNorm s U β A δ₀ w
  /-- The defect `r_A - Q'₁r_B` of the two residuals. -/
  defect : ∀ A : Form1 N (SequenceAverages.N0 s.fine), piF1 hG D A = A →
    ∀ w : detB s.fine.toDomSeq, ∀ x ∈ s.sharedSites w,
      ‖s.coarseResidual hG U A x - firstQp U (s.fineResidual hG U D A) x‖ ≤
        C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w
  /-- The source `s₂ = 𝓛'r_A - r_B`, also on the extra shell. -/
  lift : ∀ A : Form1 N (SequenceAverages.N0 s.fine), piF1 hG D A = A →
    ∀ w : detB s.fine.toDomSeq, ∀ x ∈ s.fineSites w,
      ‖firstLift U (s.coarseResidual hG U A) x - s.fineResidual hG U D A x‖ ≤
        C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w
  /-- The first difference of the residual of run A, in units of the spacing of run A. -/
  difference : ∀ A : Form1 N (SequenceAverages.N0 s.fine), piF1 hG D A = A →
    ∀ w : detB s.fine.toDomSeq, ∀ x ∈ s.sharedSites w, ∀ μ,
      sp S.L S.k 0 * ‖D0 (aC S) (firstAverage (fun _ ↦ True) logM U)
          (s.coarseResidual hG U A) μ x‖ ≤
        C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w

omit [NeZero N] in
/-- The weighted norm of Supplement `prop:form-defect` is nonnegative. -/
theorem gaugeFormNorm_nonneg (U : Config N (SequenceAverages.N0 s.fine)) (β δ₀ : ℝ)
    (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq) :
    0 ≤ gaugeFormNorm s U β A δ₀ w :=
  (localFormNorm_nonneg s.fine U β A w).trans (s.localFormNorm_le_gaugeFormNorm U β δ₀ A w)

variable {s} {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set (Site (SequenceAverages.N0 s.fine))} {β δ₀ δ₁ C C' : ℝ}

/-- The bounds of Supplement `prop:form-defect` persist if their right-hand sides increase. -/
theorem HasResidualBounds.of_mul_gaugeFormNorm_le (h : s.HasResidualBounds hG U D β δ₀ C)
    (h₁ : ∀ A w, C * gaugeFormNorm s U β A δ₀ w ≤ C' * gaugeFormNorm s U β A δ₁ w) :
    s.HasResidualBounds hG U D β δ₁ C' := by
  have h₂ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq) :
      C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w ≤
        C' * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₁ w := by
    rw [mul_right_comm C, mul_right_comm C']
    exact mul_le_mul_of_nonneg_right (h₁ A w) (shellWeight_nonneg (Nat.cast_nonneg _))
  exact
    { fine := fun A hA w x hx ↦ (h.fine A hA w x hx).trans (h₁ A w)
      coarse := fun A hA w x hx ↦ (h.coarse A hA w x hx).trans (h₁ A w)
      defect := fun A hA w x hx ↦ (h.defect A hA w x hx).trans (h₂ A w)
      lift := fun A hA w x hx ↦ (h.lift A hA w x hx).trans (h₂ A w)
      difference := fun A hA w x hx μ ↦ (h.difference A hA w x hx μ).trans (h₂ A w) }

/-- Monotonicity in the constant, Supplement `prop:form-defect`. -/
theorem HasResidualBounds.mono (h : s.HasResidualBounds hG U D β δ₀ C) (hC : C ≤ C') :
    s.HasResidualBounds hG U D β δ₀ C' :=
  h.of_mul_gaugeFormNorm_le fun A w ↦
    mul_le_mul_of_nonneg_right hC (s.gaugeFormNorm_nonneg U β δ₀ A w)

/-- Lowering the rate preserves the bounds of Supplement `prop:form-defect`. -/
theorem HasResidualBounds.mono_rate (h : s.HasResidualBounds hG U D β δ₀ C) (hC : 0 ≤ C)
    (hδ : δ₁ ≤ δ₀) : s.HasResidualBounds hG U D β δ₁ C :=
  h.of_mul_gaugeFormNorm_le fun A w ↦
    mul_le_mul_of_nonneg_left (gaugeFormNorm_anti s U β A hδ w) hC

end Lattices.SeqDom.IsLocalShift

end CoreLean
