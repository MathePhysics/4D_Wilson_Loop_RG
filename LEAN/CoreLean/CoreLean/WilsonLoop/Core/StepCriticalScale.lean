module

public import CoreLean.WilsonLoop.Core.StepLocalisationAnalytic
public import CoreLean.WilsonLoop.Core.CriticalBall
public import CoreLean.WilsonLoop.Core.TorusComparison
public import CoreLean.WilsonLoop.Core.StepUnitData

/-!
# The critical ball at the old sequence of a step

## Main definitions

`LocalisationWalkConstants.criticalData` includes the separation product required
by the starting chart of Core `lem:nearby-critical` in the block-size data.

## Main statements

* `Label.truncate_step` recovers the old label's domains.
* `LocalisationChart.AtBackground.nonempty_criticalBall`: a uniform family of critical balls gives
  a critical ball at the quadruple of any chart at a regular critical background.
* `StepLocalisationChart.AtBackground.criticalBall` applies it to the step background on the old
  sequence.

## Implementation notes

The critical scale can be chosen before the minimiser constants. The regularity
of the moved field can then be prescribed to be `K.a₀v`.

## References

* Core `def:block-size`, `lem:nearby-critical`, `prop:comparison`, `prop:action-fluctuation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom RetainedUnit RetainedSmallField RetainedGauge RetainedVariational
  WalkLocal WalkFamilies

/-- **A property of a transported configuration along an equality of the indices of the
sizes**: for a family `f` of sizes, a property `P a'` of a configuration transported to the size
`f a'` holds at `a = a'` for the configuration transported to the size `f a`.  A property of the
background of a step on one description of a sequence (`DomainSeq.toSeqDom`) passes so to the
sequence of a chart which is equal to it (`LocalisationChart.T`). -/
theorem Config.prop_cast_of_eq {N : ℕ} {α : Sort*} {f : α → ℕ} (P : ∀ a, Config N (f a) → Prop)
    {a a' : α} (h : a = a') {n : ℕ} (U : Config N n) (hs : n = f a) (hs' : n = f a')
    (hP : P a' (U.cast hs')) : P a (U.cast hs) := by
  subst h
  exact hP

/-- **The critical ball at the quadruple of a chart at a background** (Core `thm:critical`(iii),
`lem:nearby-critical`): for a chart of the field with parameters at a background `U`
(`LocalisationChart.AtBackground`), on any grid and with any selection of bonds, whose sequence has
the scale factor, the block exponent, the separation and the size of a uniform family of critical
balls (`HasCriticalBallsAt`), and at which `U` is regular and critical, the moved quadruple of the
chart has a critical ball: its configuration is `U`. -/
theorem LocalisationChart.AtBackground.nonempty_criticalBall {N L : ℕ} [NeZero N]
    {G : GaugeGroup N} {hG : G.LieInput} {S : Scales} {e n : ℕ} {hn : n ≤ S.k}
    {g : CubeGrid S.size} {κ : ℝ} {E : Finset (Fin 4 × Site (S.cellNum n))}
    {X : LocalisationChart S e hn g hG κ E} {W : LocalisationWalkConstants L}
    {U : Config N S.size} {L' m : ℕ} {ρ a₀ a : ℝ} (hX : X.AtBackground W U)
    (ball : HasCriticalBallsAt hG L' m ρ a₀ a) (hL : X.T.L = L') (hm : X.T.mM = m)
    (hρ : ρ ≤ ((X.T.R * X.T.L ^ X.T.mM : ℕ) : ℝ)) (h10 : 10 * X.T.L ^ X.T.mM < X.T.L ^ X.T.mT)
    (hreg : RegularField X.T hG (U.cast X.size_eq) a)
    (hcrit : CriticalField X.T hG (U.cast X.size_eq)) :
    Nonempty (CriticalBall X.T hG (Quad.move (S := X.T) X.U X.v).U a₀ a) := by
  rw [hX.quad]
  exact ball X.T hL hm hρ h10 _ hreg hcrit

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ}
  {κ c ε₁ ρ a : ℝ} {W : LocalisationWalkConstants L}

/-- Add precisely the condition `27 M ≥ ρ` of the starting chart for
Core `lem:nearby-critical` to `eq:block-size`. -/
def LocalisationWalkConstants.criticalData (W : LocalisationWalkConstants L) (ρ : ℝ)
    (eMc : ℕ) : BlockSizeData :=
  let D := W.data eMc
  { D with R₁ := max D.R₁ (ρ / 27 / D.Mw) }

/-- Recover the original block conditions and the separation of the old sequence. -/
theorem LocalisationWalkConstants.criticalData_spec {M : ℕ}
    (h : (W.criticalData ρ eMc).IsBlockSize κ M) :
    (W.data eMc).IsBlockSize κ M ∧ ρ ≤ ((27 * M : ℕ) : ℝ) := by
  let D := W.data eMc
  have hp : 0 < D.Mw := by
    change 0 < ((L ^ W.w : ℕ) : ℝ)
    have := W.hL
    positivity
  obtain ⟨h₁, hrest⟩ := (W.criticalData ρ eMc).blockSize_condition h
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le).trans h₁
  constructor
  · refine ⟨h.1, ?_⟩
    have hd : D.Condition κ M := ⟨(mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (le_max_left _ _)) hp.le).trans h₁, hrest⟩
    obtain ⟨m, rfl⟩ := h.1
    apply D.Mstar_le
    rw [← Nat.cast_pow]
    exact hd
  · rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 27)).mp
      (calc
        ρ / 27 = ρ / 27 / D.Mw * D.Mw := (div_mul_cancel₀ _ hp.ne').symm
        _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le).trans h₂)

/-- Truncating the new sequence at the old order gives the old sequence
(Core `def:step-setting`). -/
theorem Label.truncate_step (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).toDomainSeq.truncate n = ℓ.toDomainSeq := by
  apply DomainSeq.ext
  funext j
  rw [DomainSeq.truncate_Ω]
  split_ifs with hj
  · exact ℓ.step_Ω_of_ne σ hLR (by omega)
  · exact (ℓ.Ω_of_lt j (by omega)).symm

/-- The sequence of the chart is the old label's sequence with the walk exponent
(Core `def:parameter-operators`). -/
theorem StepLocalisationChart.AtBackground.seq_eq {D : StepLocalisationChart S hG κ}
    (hd : D.AtBackground W) :
    ∃ hw : W.w ≤ C.eM, D.T = (ℓ.toDomainSeq.reblock W.w hw).toSeqDom := by
  obtain ⟨hw, he⟩ := hd.grid
  refine ⟨hw, (congrArg StepLocalisationGrid.T he).trans ?_⟩
  let A := (ℓ.step σ S.hLR).toDomainSeq
  refine (A.walkSeq_reblock n le_rfl hw).trans ?_
  have ht : oldSeq A.toSeqDom n = ℓ.toDomainSeq.toSeqDom := by
    rw [A.oldSeq_toSeqDom, show A.truncate n = _ from Label.truncate_step σ S.hLR]
  rw [DomainSeq.toSeqDom_reblock]
  unfold walkSeq
  congr 1

namespace HistoryTests.BoundaryChangeStep.IsLocalisationSetting

/-- The minimiser of the new sequence is regular and critical for the old
sequence at any smaller block exponent (Core `prop:comparison`(i)). -/
theorem old_regular_critical {D : BlockSizeData}
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) (hn : 1 ≤ n)
    {w : ℕ} (hw : w ≤ C.eM) :
    let A := ℓ.toDomainSeq.reblock w hw
    let U := S.background.toConfig.cast A.size_eq_N0
    RegularField A.toSeqDom hG U (K.B₃ * ε₁) ∧ CriticalField A.toSeqDom hG U := by
  let E := (ℓ.step σ S.hLR).toDomainSeq
  have hΩ : ∀ i, (ℓ.toDomainSeq.reblock w hw).Ω i ⊆ E.Ω i := by
    intro i
    change ℓ.Ω i ⊆ (ℓ.step σ S.hLR).Ω i
    by_cases hi : i = n + 1
    · rw [ℓ.Ω_of_lt i (by omega)]
      exact Finset.empty_subset _
    · rw [Label.step_Ω_of_ne σ S.hLR hi]
  have hRM := (h.minimiserSetting.fits h.minimiserSetting.eMc_le_eM (by decide) E).two_mul_L_le
  obtain ⟨hreg, hcrit⟩ := h.regular_critical_background hn le_rfl
  exact ⟨DomainSeq.regularField_of_Ω_subset hG hΩ
    (mul_nonneg K.B₃_nonneg h.isStepSetting.nonneg) hreg,
    DomainSeq.criticalField_of_Ω_subset hG hΩ hRM
      (by rw [DomainSeq.reblock_mul_pow C.toScales hw]; exact hRM) hcrit⟩

end HistoryTests.BoundaryChangeStep.IsLocalisationSetting

/-- Core `lem:nearby-critical` at the minimiser of the new sequence considered on
the old sequence. Both use the full torus at positive order. -/
theorem StepLocalisationChart.AtBackground.criticalBall
    (ball : HasCriticalBallsAt hG L W.w ρ K.a₀v a)
    (h : S.IsLocalisationSetting K hr hG eMc (W.criticalData ρ eMc) c κ ε₁)
    (hn : 1 ≤ n) (ha : K.B₃ * ε₁ ≤ a) {D : StepLocalisationChart S hG κ}
    (hd : D.AtBackground W) :
    Nonempty (CriticalBall D.T hG (Quad.move (S := D.T) D.U D.v).U K.a₀v a) := by
  obtain ⟨hw, hT⟩ := hd.seq_eq
  obtain ⟨hb, hρ⟩ := LocalisationWalkConstants.criticalData_spec h.isBlockSize
  have hL := h.minimiserSetting.L_eq
  have hw' : W.w ≤ C.eM - 1 := by
    have he : C.eM - 1 + 1 = C.eM := by have := C.eM₂_add_two_le; omega
    have hblock : (W.data eMc).IsBlockSize κ (L ^ (C.eM - 1 + 1)) := by
      rw [he, ← congrArg (· ^ C.eM) hL]
      exact hb
    have ht := W.intermediate_size hblock
    have hp : 1 < L := by have := W.hL; omega
    exact (Nat.pow_le_pow_iff_right hp).mp
      (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) ht)
  have h10 : 10 * C.L ^ W.w < C.L ^ C.mT :=
    ℓ.toDomainSeq.toSeqDom.ten_mul_pow_lt_pow_mT_of_lt
      (by change 10 < C.L; have := W.hL; omega)
      (by have := C.eM₂_add_two_le; have := C.eM_le_mT; change W.w < C.mT; omega)
  obtain ⟨hreg, hcrit⟩ := h.old_regular_critical hn hw
  let A := ℓ.toDomainSeq.reblock W.w hw
  have hsep : ρ ≤ ((A.toSeqDom.R * C.L ^ W.w : ℕ) : ℝ) := by
    change ρ ≤ ((27 * C.L ^ (C.eM - W.w) * C.L ^ W.w : ℕ) : ℝ)
    rw [DomainSeq.reblock_mul_pow C.toScales hw]
    exact hρ
  -- the sequence of the chart is the old sequence with the block size of the walks
  obtain ⟨hreg', hcrit'⟩ := Config.prop_cast_of_eq
    (fun T V ↦ RegularField T hG V a ∧ CriticalField T hG V) hT _ D.size_eq _
    ⟨retained_regularField_mono hG _ _ ha hreg, hcrit⟩
  refine hd.toAtBackground.nonempty_criticalBall ball (D.L_eq.trans hL) ?_ ?_ ?_ hreg' hcrit'
  all_goals rw [hT]
  exacts [rfl, hsep, h10]

end CoreLean.WilsonLoop
