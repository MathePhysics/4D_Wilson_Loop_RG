module

public import CoreLean.WilsonLoop.Core.StepLocalisationChart
public import CoreLean.WilsonLoop.Core.StepSettingChart

/-!
# The analytic chart on the background of a step

## Main definitions

* `LocalisationWalkConstants.threshold` controls the regularity of the step data.
* `StepLocalisationChart.AtBackground`: the grid of the chart, with the rate, constants,
  quadruple and operator expansions of a chart at the step background
  (`LocalisationChart.AtBackground`).

## Main statements

* `HistoryTests.BoundaryChangeStep.IsLocalisationSetting.background_eq`: at positive order the
  background of the step is the background `U_{n+1}` of its sequence of domains.
* `LocalisationWalkConstants.Supplies.exists_chart` constructs the analytic chart of one step.
* `exists_analyticLocalisationChart` chooses its numbers uniformly in the step, at every walk
  exponent above a cutoff.

## Implementation notes

At positive order the support contains the whole first domain, so the background
of the step is the minimiser on the torus, the background of the new sequence of domains. The
chart is then that of the setting of a step (`Supplies.exists_localisationChart`), which applies
the admissibility lemma after reblocking the new sequence at `M/L`
(`DomainSeq.IsStepSetting.isWalkStep_reblock`). The parameter grid continues to use `M`, by
`StepLocalisationGrid.ofDomainSeq_reblock`.

## References

* Core `def:step-setting`, `lem:background-admissible`, `eq:background-admissible`,
  `prop:parameter-field`.
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkBridge WalkLocal WalkFamilies RetainedGauge RetainedUnit SequenceAverages

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {eMc n : ℕ} {H : HistoryTests C G}
  {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {κ ε₁ c : ℝ}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ}

namespace HistoryTests.BoundaryChangeStep.IsLocalisationSetting

/-- **The order `M_c = L^{e_{M_c}}` of the tests is at least `L`** (Core `def:minimal-sequence`):
`e_{M_c} ≥ e_{M₁} ≥ 2`. -/
theorem L_le_pow_eMc {D : RetainedSmallField.BlockSizeData}
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) : C.L ≤ C.L ^ eMc := by
  have hm₁ := K.eM₁_le_of_mul_le (h.minimiserSetting.L_eq ▸ h.minimiserSetting.R₂_mul_M₁_le)
  have he : 1 ≤ eMc := by have := K.two_le_eM₁; omega
  simpa only [pow_one] using Nat.pow_le_pow_right C.L_pos he

/-- **At positive order the background of the step is the background `U_{n+1}` of its sequence of
domains** (Core `def:step-setting`(iii)): the label has no large fields, so the support of the step
is the whole torus, and the background is `stepBackgroundField` on the torus. -/
theorem background_eq {D : RetainedSmallField.BlockSizeData}
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) (hn : 1 ≤ n) :
    S.background = stepBackgroundField H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq Finset.univ
      H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
      (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) := by
  have h1 : (ℓ.step σ S.hLR).toDomainSeq.Ω 1 = Finset.univ := by
    rw [Label.toDomainSeq_step_Ω, Function.update_of_ne (by omega), h.noLargeFields.Ω_eq_univ hn]
  have hW : S.W.sites = Finset.univ :=
    Finset.eq_univ_of_forall fun x ↦ S.W.Ω_one_subset (h1 ▸ Finset.mem_univ x)
  unfold background stepMinimiser
  rw [hW]

/-- At positive order the step has the whole torus as support. Its minimiser is
therefore regular and critical on the new sequence, with the same bound after reblocking
(Core `def:step-setting`, `thm:minimiser`(i)–(ii)). -/
theorem regular_critical_background {D : RetainedSmallField.BlockSizeData}
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) (hn : 1 ≤ n)
    {m : ℕ} (hm : m ≤ C.eM) :
    let A := (ℓ.step σ S.hLR).toDomainSeq.reblock m hm
    RegularField A.toSeqDom hG (S.background.toConfig.cast A.size_eq_N0) (K.B₃ * ε₁) ∧
    RetainedVariational.CriticalField A.toSeqDom hG (S.background.toConfig.cast A.size_eq_N0) := by
  have hreg := h.isStepSetting.regularField_stepBackground h.L_le_pow_eMc K.B₃_nonneg
    (h.isStepSetting.le_a₁v_of_one_le K.one_le_B₃) H.𝔱
  intro A
  rw [h.background_eq hn]
  exact ⟨hreg, h.isStepSetting.criticalField_stepBackground h.L_le_pow_eMc
    (h.isStepSetting.le_a₁v_of_one_le K.one_le_B₃) H.𝔱⟩

/-- Regularity of the new background after reblocking (Core `thm:minimiser`(i)). -/
theorem regularField_background {D : RetainedSmallField.BlockSizeData}
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) (hn : 1 ≤ n)
    {m : ℕ} (hm : m ≤ C.eM) :
    let A := (ℓ.step σ S.hLR).toDomainSeq.reblock m hm
    RegularField A.toSeqDom hG (S.background.toConfig.cast A.size_eq_N0) (K.B₃ * ε₁) :=
  (h.regular_critical_background hn hm).1

end HistoryTests.BoundaryChangeStep.IsLocalisationSetting

namespace LocalisationWalkConstants

variable (W : LocalisationWalkConstants L)

/-- Regularity threshold for Core `eq:background-admissible`. The first term bounds
`α = B₃ε₁` by the cutoff for the boxes. The second, multiplied by `exp (-112κ)`,
makes `L³α` strictly smaller than the second entry radius. -/
def threshold (c : ℝ) (K : MinimiserConstants G r L) : ℝ :=
  min (c / K.B₃) (min W.γ₀ W.c₁₂ / ((L : ℝ) ^ 3 * K.B₃) / 2)

/-- The threshold in Core `eq:background-admissible` is positive for each `K`. -/
theorem threshold_pos (hc : 0 < c) (K : MinimiserConstants G r L) :
    0 < W.threshold c K := by
  have hL := W.hL
  have := K.B₃_pos
  have := W.c₁₂_pos
  have := W.γ₀_pos
  unfold threshold
  positivity

/-- The bound on `B₃ε₁` and the choice of `γ` in `𝔔_X` for the background of Core
`prop:parameter-field` and `eq:background-admissible`. -/
theorem regularity_le_and_exists_gamma (hc : 0 < c)
    (h : S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁) :
    K.B₃ * ε₁ ≤ c ∧ ∃ γ, 0 < γ ∧ γ ≤ W.γ₀ ∧ γ * Real.exp (112 * κ) ≤ W.c₁₂ ∧
      (L : ℝ) ^ 3 * (K.B₃ * ε₁) < γ := by
  have ht := W.threshold_pos hc K
  have hL := W.hL
  have hp := K.B₃_pos
  have hd : 0 < (L : ℝ) ^ 3 * K.B₃ := by positivity
  let b := min W.γ₀ W.c₁₂
  have hb : 0 < b := lt_min W.γ₀_pos W.c₁₂_pos
  have he := Real.exp_pos (-(112 * κ))
  refine ⟨?_, b * Real.exp (-(112 * κ)), mul_pos hb he, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp ((h.le_threshold ht.le).trans (min_le_left _ _))
  · exact (mul_le_of_le_one_right hb.le
      (Real.exp_le_one_iff.2 (by linarith [h.one_le_κ₁]))).trans (min_le_left _ _)
  · rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact min_le_right _ _
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left h.le_mul_exp hd.le).trans_lt ?_
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ he
    rw [mul_comm, ← lt_div_iff₀ hd]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos hb hd))

end LocalisationWalkConstants

/-- **A chart of a step at its background** (Core `prop:parameter-field`(i),
`lem:background-admissible`): the rate, the constants, the quadruple
`(U_{n+1}, 0, 0, J(U_{n+1}))` and the expansions of `H`, `H₀` and `G̃` at the step background
(`LocalisationChart.AtBackground`), on the grid `π_n` of the old sequence at the original block
size `M`, with the walks at `M_w`. -/
structure StepLocalisationChart.AtBackground {e R : ℕ} {S : H.BoundaryChangeStep e R σ}
    (D : StepLocalisationChart S hG κ) (W : LocalisationWalkConstants L) : Prop
    extends D.toLocalisationChart.AtBackground W S.background.toConfig where
  /-- The grid `π_n` at the original block size `M`, with walks at `M_w`. -/
  grid : ∃ hw : W.w ≤ C.eM, D.toStepLocalisationGrid = ℓ.localisationGrid σ S.hLR le_rfl hw

/-- **The analytic chart of a positive-order step** ([WL] `sec:localisation-expansion`,
Core `prop:parameter-field`): the chart of a step of a sequence of domains
(`Supplies.exists_localisationChart`) at the new sequence of the step, whose old sequence is full
and whose background is that of the step (`IsLocalisationSetting.background_eq`). Its real
identification with the minimiser on the ball of Core `prop:action-fluctuation` is a separate
assertion. -/
theorem LocalisationWalkConstants.Supplies.exists_chart [ConnectedSpace G.carrier]
    {W : LocalisationWalkConstants L} (hf : W.Supplies hG) (ha : W.AdmitsBackground hG c)
    (hc : 0 < c) (hn : 1 ≤ n)
    (h : S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁) :
    ∃ D : StepLocalisationChart S hG κ, D.AtBackground W := by
  have hL := h.minimiserSetting.L_eq
  have hblock : (W.data eMc).IsBlockSize κ (L ^ C.eM) := by
    rw [← congrArg (· ^ C.eM) hL]
    exact h.isBlockSize
  obtain ⟨hb, γ, hγ, hγ₀, hγc, hγb⟩ := W.regularity_le_and_exists_gamma hc h
  have hB : max K.B₃ 0 = K.B₃ := max_eq_left K.B₃_nonneg
  obtain ⟨hw, X, hg, hX⟩ := hf.exists_localisationChart ha h.isStepSetting hL hk h.L_le_pow_eMc
    H.𝔱 h.one_le_κ₁ hblock (by rwa [hB]) hγ hγ₀ hγc (by rwa [hB]) (C.stepBonds hk σ.region)
  have hg' : X.toStepLocalisationGrid = ℓ.localisationGrid σ S.hLR le_rfl hw :=
    hg.trans (StepLocalisationGrid.ofDomainSeq_reblock _ hk.le _ le_rfl hw).symm
  have hU : S.background.toConfig = (ℓ.step σ S.hLR).toDomainSeq.stepBackground H.cubeTest.hr
      H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
      (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) := by
    rw [h.background_eq hn]
    rfl
  rw [← hU] at hX
  let D : StepLocalisationChart S hG κ := {
    toLocalisationChart := X
    full := hg' ▸ h.noLargeFields.isFull_oldSeq σ S.hLR le_rfl
    config := congrArg Quad.U hX.quad }
  exact ⟨D, { hX with grid := ⟨hw, hg'⟩ }⟩

/-- Choose the numbers of the analytic chart at every sufficiently large walk
exponent, in particular at the common scale of Core `lem:nearby-critical`.
The threshold on the data may then depend on `K`, as in Core `eq:background-admissible`. -/
theorem exists_analyticLocalisationChart [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ (W : LocalisationWalkConstants R₀.L) (c : ℝ), W.w = w ∧ 0 < c ∧
      ∀ (K : MinimiserConstants G r R₀.L) (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G}
        {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
        (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ ε₁ : ℝ}, 1 ≤ n →
        S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁ →
          ∃ D : StepLocalisationChart S hG κ, D.AtBackground W := by
  obtain ⟨w₁, ha⟩ := exists_admitsBackground hG R₀ hL
  obtain ⟨m, hm⟩ := exists_localisationWalkConstants_supplies hG R₀ hL
  refine ⟨max m w₁, fun w hw ↦ ?_⟩
  obtain ⟨W, rfl, hf⟩ := hm w ((le_max_left _ _).trans hw)
  obtain ⟨c, hc, hadm⟩ := ha W ((le_max_right _ _).trans hw)
  refine ⟨W, c, rfl, hc, ?_⟩
  intro K eMc C H n ℓ hk σ S κ ε₁ hn h
  exact hf.exists_chart hadm hc hn h

end CoreLean.WilsonLoop
