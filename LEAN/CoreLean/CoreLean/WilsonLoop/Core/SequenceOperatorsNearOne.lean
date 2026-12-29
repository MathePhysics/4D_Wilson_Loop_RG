module

public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.LevelGaugeAverageComposite
public import CoreLean.WilsonLoop.Core.LevelOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelStepLie
public import CoreLean.WilsonLoop.Core.RegularStepNearOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsLie
public import CoreLean.WilsonLoop.Lattice.ConfigTopology

/-!
# The averages of a sequence preserve the `𝔤`-valued forms near the trivial configuration

The averaged configurations `M^j(U)` are continuous at `U = 1`, on a fixed torus.  So for the
configurations `U` with values in `G` near `1` every step below the top is regular: the transports
of its blocks lie in `G`, which is the hypothesis `SequenceOperators.HasTransportsIn` for the
operators of the `0`-forms, and the linear part of its relative average preserves the `𝔤`-valued
`1`-forms.  The configurations `e^{iz}` of the exponential chart, `z` near `0`, are the case which
the vertices use.

## Main statements

* `MultiscaleAverages.tendsto_Mpow_inBall_one`: `M^j(U) → 1` as `U → 1`.
* `MultiscaleAverages.eventually_isRegularStep_Mpow_nhds_one`,
  `MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_nhds_one`,
  `MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_nhds_one`: near `1` the steps are regular, and
  they and the block averages preserve the `𝔤`-valued forms (`WilsonLoop.StepsPreserveLie`,
  `WilsonLoop.BlockAveragesPreserveLie`).
* `SequenceOperators.eventually_hasTransportsIn_nhds_one`: the transports lie in `G` near `1`;
  `SequenceOperators.eventually_hasTransportsIn_expField` in the exponential chart.
* `SequenceAverages.eventually_preservesLie_Qseq_nhds_one`: `Q(U)` preserves the `𝔤`-valued
  `1`-forms near `1`; `SequenceAverages.eventually_preservesLie_Qseq_expField` in the exponential
  chart.

## References

* Core `eq:block-average`, `def:operators`(i), `prop:relative-average`(i), `lem:average-domain`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages GaugeGroup MultiscaleAverages RelativeAverage
  WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {r : ℝ}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-- **The averaged configurations `M^j(U)` tend to `1` as `U → 1`** (Core `lem:average-domain`(ii)),
on a fixed torus, with the group mean on the ball of radius `0 < r ≤ 1`: `M^j` is holomorphic at `1`
(`MultiscaleAverages.analyticAt_Mpow_inBall_apply_of_eq_one`, in the chart `B ↦ e^{iB}`). -/
theorem MultiscaleAverages.tendsto_Mpow_inBall_one (hr : 0 < r) (hr₁ : r ≤ 1) {h m k j : ℕ}
    (hj : j ≤ k) :
    Tendsto (fun U : Config N (nn h m k 0) ↦ Mpow h m k (Average.InBall r) Average.logU U j)
      (𝓝 1) (𝓝 1) := by
  have hc : ContinuousAt
      (fun U : Config N (nn h m k 0) ↦ Mpow h m k (Average.InBall r) Average.logU U j) 1 := by
    refine AverageHolo.continuousAt_comp_moveC_iff.1 ?_
    refine continuousAt_pi.2 fun κ ↦ continuousAt_pi.2 fun y ↦ ?_
    rw [Units.isOpenEmbedding_val.isInducing.continuousAt_iff]
    exact (analyticAt_Mpow_inBall_apply_of_eq_one hr hr₁
      (RelativeAverage.moveC_analyticAt (1 : Config N (nn h m k 0)) 0) (AverageHolo.moveC_zero _)
        hj κ y).continuousAt
  rwa [ContinuousAt, Mpow_inBall_one hj] at hc

/-- `e^{iz} → 1` as `z → 0`, as configurations. -/
private theorem tendsto_toConfig_expField (hG : G.LieInput) {n : ℕ} [NeZero n] :
    Tendsto (fun z : Fin 4 × Site n → LieSpace hG ↦ (expField hG 1 z).toConfig) (𝓝 0) (𝓝 1) :=
  (GField.continuous_toConfig.comp (continuous_expField hG 1)).tendsto' 0 1 (by
    rw [Function.comp_apply, expField_zero, GField.toConfig_one])

variable [CompactSpace G.carrier]

/-- **The steps of the averaged configurations `M^i(U)`, `i < k`, are regular at the configurations
with values in `G` near `1`** (`MultiscaleAverages.eventually_isRegularStep_nhds_one`). -/
theorem MultiscaleAverages.eventually_isRegularStep_Mpow_nhds_one (hr : G.IsLogRadius r)
    (h m k : ℕ) :
    ∀ᶠ U : Config N (nn h m k 0) in 𝓝 1, LatticeKappa.IsGField G U → ∀ i < k,
      IsRegularStep G (Average.InBall r) h i
        (Mpow h m k (Average.InBall r) Average.logU U i) := by
  filter_upwards [eventually_all.2 fun i : Fin k ↦
    (tendsto_Mpow_inBall_one hr.pos hr.lt_one.le i.2.le).eventually
      (eventually_isRegularStep_nhds_one G G.isClosed_mats hr.pos h m k i)] with U hU hG i hi
  exact hU ⟨i, hi⟩ (isGField_Mpow_inBall hr hi.le hG)

/-- **The steps `Q(M^i(U))`, `i < k`, preserve the `𝔤`-valued `1`-forms at the configurations with
values in `G` near `1`** (Core `prop:relative-average`(i); `exists_pos_forall_Qstep_mem_lie`), where
the lattices below the top hold the boxes of the relative averages. -/
theorem MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_nhds_one (hG : G.LieInput)
    (hr : G.IsLogRadius r) {h m k : ℕ} (hn : ∀ i < k, 4 * h + 4 ≤ nn h m k i) :
    ∀ᶠ U : Config N (nn h m k 0) in 𝓝 1, LatticeKappa.IsGField G U →
      StepsPreserveLie G h m k (Average.InBall r) Average.logU U k := by
  obtain ⟨c, hc, hQ⟩ := exists_pos_forall_Qstep_mem_lie hG G.isClosed_mats h
  filter_upwards [eventually_all.2 fun i : Fin k ↦
    (tendsto_Mpow_inBall_one hr.pos hr.lt_one.le i.2.le).eventually
      (eventually_hs_plaq_sub_one_le_nhds_one hc)] with U hU hV i hi
  exact hQ _ (isGField_Mpow_inBall hr hi.le hV) (hn i hi) (hU ⟨i, hi⟩)

/-- **The block averages `Q'(M^i(U))`, `i < k`, preserve the `𝔤`-valued `0`-forms at the
configurations with values in `G` near `1`** (Core `eq:block-average`): their transports lie in `G`
(`eventually_isRegularStep_Mpow_nhds_one`, `QpStep_mem_lie`). -/
theorem MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_nhds_one (hG : G.LieInput)
    (hr : G.IsLogRadius r) (h m k : ℕ) :
    ∀ᶠ U : Config N (nn h m k 0) in 𝓝 1, LatticeKappa.IsGField G U →
      WilsonLoop.BlockAveragesPreserveLie G h m k (Average.InBall r) Average.logU U k :=
  (eventually_isRegularStep_Mpow_nhds_one hr h m k).mono fun _ hU hV i hi _ hl y ↦
    QpStep_mem_lie hG (fun y x ↦ (hU hV i hi).trans_mem y x) hl y

/-- **The transports of the averages `Q'(U)` of a sequence lie in `G` at the configurations with
values in `G` near `1`** (Core `eq:block-average`, `def:operators`(i)), the hypothesis
`SequenceOperators.HasTransportsIn`. -/
theorem SequenceOperators.eventually_hasTransportsIn_nhds_one (hr : G.IsLogRadius r) (S : SeqDom) :
    ∀ᶠ U : Config N (SequenceAverages.N0 S) in 𝓝 1, LatticeKappa.IsGField G U →
      HasTransportsIn G S (Average.InBall r) Average.logU U :=
  (eventually_isRegularStep_Mpow_nhds_one hr (hS S) S.mT S.k).mono fun _ hU hV b i hi y x ↦
    (hU hV i (hi.trans_le b.2.1)).trans_mem y x

/-- `SequenceOperators.eventually_hasTransportsIn_nhds_one` in the exponential chart: the transports
at `e^{iz}` lie in `G` for `z` near `0`, on every torus. -/
theorem SequenceOperators.eventually_hasTransportsIn_expField (hG : G.LieInput)
    (hr : G.IsLogRadius r) (S : SeqDom) :
    ∀ᶠ z : Fin 4 × Site (SequenceAverages.N0 S) → LieSpace hG in 𝓝 0,
      HasTransportsIn G S (Average.InBall r) Average.logU (expField hG 1 z).toConfig :=
  ((tendsto_toConfig_expField hG).eventually (eventually_hasTransportsIn_nhds_one hr S)).mono
    fun _ h ↦ h (GField.isGField_toConfig _)

/-- **`Q(U)` preserves the `𝔤`-valued `1`-forms at the configurations with values in `G` near `1`**
(Core `def:operators`(i), `prop:relative-average`(i)), read through the currying, on a sequence
whose lattices below the top hold the boxes of the relative averages. -/
theorem SequenceAverages.eventually_preservesLie_Qseq_nhds_one (hG : G.LieInput)
    (hr : G.IsLogRadius r) (S : SeqDom)
    (hS : ∀ i < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k i) :
    ∀ᶠ U : Config N (SequenceAverages.N0 S) in 𝓝 1, LatticeKappa.IsGField G U →
      PreservesLie G (Qseq S (Average.InBall r) Average.logU U ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap) :=
  (eventually_Qstep_Mpow_mem_lie_nhds_one hG hr hS).mono fun _ hU hV ↦
    preservesLie_iff.2 fun _ hA b ↦ Qcomp_mem_lie _ _ _ _ _ _
      (fun i hi ↦ hU hV i (by have := b.2.1; omega)) (fun μ x ↦ hA (μ, x)) _ _

/-- `SequenceAverages.eventually_preservesLie_Qseq_nhds_one` in the exponential chart: `Q(e^{iz})`
preserves the `𝔤`-valued `1`-forms for `z` near `0`. -/
theorem SequenceAverages.eventually_preservesLie_Qseq_expField (hG : G.LieInput)
    (hr : G.IsLogRadius r) (S : SeqDom)
    (hS : ∀ i < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k i) :
    ∀ᶠ z : Fin 4 × Site (SequenceAverages.N0 S) → LieSpace hG in 𝓝 0,
      PreservesLie G (Qseq S (Average.InBall r) Average.logU (expField hG 1 z).toConfig ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap) :=
  ((tendsto_toConfig_expField hG).eventually
    (eventually_preservesLie_Qseq_nhds_one hG hr S hS)).mono
    fun _ h ↦ h (GField.isGField_toConfig _)

end CoreLean
