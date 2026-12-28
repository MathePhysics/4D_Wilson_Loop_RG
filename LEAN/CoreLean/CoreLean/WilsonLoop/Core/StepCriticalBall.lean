module

public import CoreLean.WilsonLoop.Core.StepCriticalScale
public import CoreLean.WilsonLoop.Core.StepDataBridge

/-!
# The critical ball at the background of a step of a sequence of domains

Core `thm:critical`(iii) and `lem:nearby-critical` at the background `U_{n+1}` of a step: in the
setting of a step of a sequence of domains (`DomainSeq.IsStepSetting`, Core `def:step-setting`),
the background is regular and critical for the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` regarded with the
block size `M_w` of the walks, so a uniform family of critical balls (`HasCriticalBallsAt`) gives a
critical ball at the quadruple of every chart of the field with parameters on the grid of the old
sequence at the background (`LocalisationChart.AtBackground`).  With
`LocalisationChart.AtBackground.field_one`, this identifies the field of such a chart at the
parameters one with the critical solution of the ball.

## Main statements

* `DomainSeq.walkSeq_eq_truncate_reblock`: the walk sequence of the old sequence is the truncation
  of the sequence at the order `n`, regarded with the block size of the walks.
* `DomainSeq.IsStepSetting.regularField_criticalField_walkSeq`: the background of a step is regular
  and critical for that sequence.
* `DomainSeq.IsStepSetting.nonempty_criticalBall`: the critical ball at the quadruple of a chart on
  the grid of the old sequence at the background of the step.

## Implementation notes

The old sequence of a general step need not be full (it may have large-field regions); the
regularity and the criticality pass from the new sequence to the old one by the comparison of
sequences with smaller domains (`DomainSeq.regularField_of_Ω_subset`,
`DomainSeq.criticalField_of_Ω_subset`, Core `prop:comparison`(i)).  The chart of the steps of a
label (`StepLocalisationChart.AtBackground.criticalBall`) is the case of a full old sequence.

## References

* Core `thm:critical`(iii), `lem:nearby-critical`, `prop:comparison`(i), `def:step-setting`,
  `def:parameter-operators`(i), `thm:minimiser`(i), (ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom RetainedUnit RetainedGauge RetainedVariational WalkLocal WalkFamilies

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The walk sequence of the old sequence is the truncation regarded with the block size of the
walks** (Core `def:step-setting`, `def:parameter-operators`(i)): upstream's `walkSeq` of the
sequence at the order `n` and the exponent `w ≤ e` is the sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n`
(`DomainSeq.truncate`) with the block size `L^w` (`DomainSeq.reblock`). -/
theorem DomainSeq.walkSeq_eq_truncate_reblock (D : DomainSeq S e he R) (n : ℕ) {w : ℕ}
    (hw : w ≤ e) :
    walkSeq D.toSeqDom n w hw (retained_base_cells hw) =
      ((D.truncate n).reblock w hw).toSeqDom := by
  rw [DomainSeq.toSeqDom_reblock]
  unfold walkSeq
  congr 1
  exact D.oldSeq_toSeqDom n

namespace DomainSeq.IsStepSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {D : DomainSeq S e he R} {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}

/-- **The background of a step is regular and critical for the old sequence with the block size
of the walks** (Core `thm:minimiser`(i), (ii), `prop:comparison`(i), the remark after
`def:step-setting`): in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport
rule and every exponent `w ≤ e`, the background `U_{n+1}` lies in `𝔘(max(B₃, 0) ε₁)` and is
critical for the sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` regarded with the block size `L^w`: it is so for the
new sequence, whose domains contain those of the old one. -/
theorem regularField_criticalField_walkSeq
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) {w : ℕ} (hw : w ≤ e) :
    RegularField ((D.truncate n).reblock w hw).toSeqDom hG
        ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast ((D.truncate n).reblock w hw).size_eq_N0)
        (max B₃ 0 * ε₁) ∧
      CriticalField ((D.truncate n).reblock w hw).toSeqDom hG
        ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast ((D.truncate n).reblock w hw).size_eq_N0) := by
  have hΩ : ∀ j, ((D.truncate n).reblock w hw).Ω j ⊆ D.Ω j := D.truncate_Ω_subset n
  have hRM := hset.two_mul_L_le hLMc
  refine ⟨DomainSeq.regularField_of_Ω_subset (D := D.reblock e le_rfl) hG hΩ
    hset.max_mul_nonneg (hset.regularField_stepBackground_reblock hLMc 𝔱 le_rfl),
    DomainSeq.criticalField_of_Ω_subset hG hΩ hRM ?_ (hset.criticalField_stepBackground hLMc hε₁ 𝔱)⟩
  rw [DomainSeq.reblock_mul_pow S hw]
  exact hRM

/-- **The critical ball at the background of a step** (Core `thm:critical`(iii),
`lem:nearby-critical`, at the base `U_{n+1}` of the old sequence): in the setting of a step of the
order `n < k` with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for a uniform family of critical balls of the
exponent `w` and the separation `ρ ≤ R M` (`HasCriticalBallsAt`), with `10 L^w < ℓ_𝕋` and
`max(B₃, 0) ε₁` at most the regularity `a` of the family, every chart of the field with parameters
on the grid of the old sequence with the block size `L^w` of the walks
(`StepLocalisationGrid.ofDomainSeq`) at the background `U_{n+1}` of the step has a critical ball
at its quadruple. -/
theorem nonempty_criticalBall (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hLMc : S.L ≤ Mc) (hn : n < S.k) (hε₁ : ε₁ ≤ a₁v) (𝔱 : TransportRule G S) {w : ℕ}
    {ρ a₀ a : ℝ} (ball : HasCriticalBallsAt hG S.L w ρ a₀ a)
    (hρ : ρ ≤ ((R * S.L ^ e : ℕ) : ℝ)) (h10 : 10 * S.L ^ w < S.L ^ S.mT)
    (ha : max B₃ 0 * ε₁ ≤ a) (hw : w ≤ e) {κ : ℝ} {E : Finset (Fin 4 × Site (S.cellNum n))}
    {X : LocalisationChart S e hn.le (S.grid (e + n) (by omega)) hG κ E}
    (hX : X.toStepLocalisationGrid = StepLocalisationGrid.ofDomainSeq D hn.le hw (by omega))
    {L : ℕ} {W : LocalisationWalkConstants L}
    (hat : X.AtBackground W (D.stepBackground hr hG 𝔱 a₀v a₁v V)) :
    Nonempty (CriticalBall X.T hG (Quad.move (S := X.T) X.U X.v).U a₀ a) := by
  have hT : X.T = ((D.truncate n).reblock w hw).toSeqDom :=
    (congrArg StepLocalisationGrid.T hX).trans (D.walkSeq_eq_truncate_reblock n hw)
  obtain ⟨hreg, hcrit⟩ := hset.regularField_criticalField_walkSeq hLMc hε₁ 𝔱 hw
  have hreg' := retained_regularField_mono hG _ _ ha hreg
  -- the sequence of the chart is the truncation with the block size of the walks
  have key : ∀ (T : SeqDom) (hs : S.size = SequenceAverages.N0 T),
      T = ((D.truncate n).reblock w hw).toSeqDom →
      RegularField T hG ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast hs) a ∧
        CriticalField T hG ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast hs) := by
    rintro _ _ rfl
    exact ⟨hreg', hcrit⟩
  obtain ⟨hreg'', hcrit''⟩ := key X.T X.size_eq hT
  refine hat.nonempty_criticalBall ball X.L_eq ?_ ?_ ?_ hreg'' hcrit''
  · rw [hT]
    rfl
  · rw [hT]
    change ρ ≤ ((R * S.L ^ (e - w) * S.L ^ w : ℕ) : ℝ)
    rw [DomainSeq.reblock_mul_pow S hw]
    exact hρ
  · rw [hT]
    exact h10

end DomainSeq.IsStepSetting

end CoreLean.WilsonLoop

end
