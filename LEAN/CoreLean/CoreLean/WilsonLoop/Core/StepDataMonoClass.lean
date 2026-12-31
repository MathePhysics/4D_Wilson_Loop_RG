module

public import CoreLean.StepDataExist
public import CoreLean.WilsonLoop.Core.BackgroundBaseBridge
public import CoreLean.WilsonLoop.Core.ChainRegularPairs
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.StepDataRadius

/-!
# Our minimal configurations as upstream's data of a step, at upstream's numbers

Upstream proves Core `thm:small-field-step` (`RetainedUnit.small_field_step`) for the data of a
step `RetainedUnit.StepData` (`def:step-setting`(iii)) at numbers `a^v_0`, `a^v_1`, `B₃`, `ε_BF` of
its own choice, of which it says that data of a step exist for all regular data with a small
constant (`RetainedUnit.StepDataExist`).  Our minimal configurations are those of the numbers of a
setting (`MinimiserConstants`, `ZeroCouplingSetting.K`), and `IsStepSetting.toStepData` reads them
as data of a step at these numbers.  This file passes from the one set of numbers to the other,
with the same configuration `U`.

The two classes `𝔘(a₀)`, `𝔘(a^v_0)` in which the action is minimised contain each other's
minimisers when the constant `ε` of the data is small, so that the two minima agree
(`RetainedVariational.MinimalField.mono_class`).  The identity `thm:small-field-step`(iii) is stated
for all data `D'` of a step with `B₃ ε ≤ c_loc`; with this file it can be read at every regular
minimal configuration of a level of the chain (`ZeroCouplingSetting.chainRegularLevel`), whose
averages are regular data with a constant proportional to that of the configuration.

## Main definitions

* `CoreLean.RetainedUnit.StepData.monoClass`: data of a step at the numbers `a₀, a₁, b, ε_*`, read
  at other numbers at which the same data `V` have a step.

## Main statements

* `CoreLean.RetainedUnit.StepDataExist.exists_forall_le_mM`: the existence of the data of a step,
  with its conditions on the sequence in the form `m₀ ≤ m_M`.
* `CoreLean.RetainedUnit.StepDataExist.exists_monoClass`: hence data of a step at any numbers are
  data of a step at upstream's, with the same `V` and `U` and a constant `ε` of our choice.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.exists_stepData_of_stepDataExist`: the same for the
  background of our setting of a step.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_exists_stepData_of_mem_chainRegularLevel`:
  in the regime, every regular minimal configuration of a level of the chain is the configuration
  `U_{j+1}` of data of a step at upstream's numbers.

## Implementation notes

* **The constant `ε` is free** between a multiple of the constant `ρ` of the configuration and a
  threshold of the setting: a configuration in `𝔘(ρ)` has averages which are regular with the
  constant `2ρ` (`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`), hence with every larger
  one, and lies in `𝔘(B₃ ε)` for `B₃ ≥ 1`.  So the condition `B₃ ε ≤ c_loc` of
  `thm:small-field-step`(iii) is a further condition on `ρ` only.
* **The sign of `a^v_0`.**  The statements for a general `L` assume `0 < a^v_0`, as
  `RetainedUnit.stepDataExist_of_orbit` does; for `𝔤 ≠ 0` and an odd `L ≥ 11` it follows from
  `StepDataExist` (`StepDataExist.aV0_pos`), and the statement on the chain does not assume it.

## References

* Core `def:step-setting`(iii), `def:minimal`, `thm:minimiser`(i), (ii), `def:regular-data`,
  `prop:regular-averages`(ii), `thm:small-field-step`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N]

/-! ### Data of a step at two sets of numbers -/

namespace RetainedUnit

open Lattices SeqDom SequenceIndex RetainedGauge RetainedVariational

variable {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {a₀ a₁ b εs aV0 aV1 B₃ εBF : ℝ}

/-- **Data of a step at other numbers** (Core `def:step-setting`(iii), `def:minimal`): let `D` be
data of a step at the numbers `a₀, a₁, b, ε_*`, and `D'` data of a step at the numbers
`a^v_0, a^v_1, B₃, ε_BF` for the same data `V`, with the constant `ε = D'.ε₁`. If the configuration
`U` of `D` lies in `𝔘(B₃ ε)`, and `B₃ ε` is at most `a₀` and `a^v_0`, then `U` is the configuration
of data of a step at the second numbers, with the constant `ε`: each of the classes `𝔘(a₀)`,
`𝔘(a^v_0)` contains the minimiser of the other, so `U` is minimal in the second
(`MinimalField.mono_class`); that it is critical and in the axial gauge does not depend on the
numbers. -/
@[simps! -fullyApplied V ε₁ U]
def StepData.monoClass (D : StepData hG S a₀ a₁ b εs) (D' : StepData hG S aV0 aV1 B₃ εBF)
    (hV : D'.V = D.V) (hU : RegularField S hG D.U (B₃ * D'.ε₁)) (ha₀ : B₃ * D'.ε₁ ≤ a₀)
    (haV0 : B₃ * D'.ε₁ ≤ aV0) : StepData hG S aV0 aV1 B₃ εBF :=
  .ofTorus D.V D'.ε₁ D'.ε₁_nonneg D'.ε₁_BF D'.ε₁_small D.V_G (hV ▸ D'.regular) D.U hU
    (D.minimal.mono_class (hV ▸ D'.minimal) (retained_regularField_mono hG S _ haV0 hU)
      (retained_regularField_mono hG S _ ha₀ D'.U_regular))
    D.critical D.axial

/-- **The data of a step exist for all regular data, for large blocks** (Core
`def:step-setting`(iii), `thm:minimiser`): the conditions of `StepDataExist` on the block size and
the separation of the sequence hold when the exponent `m_M` of the block size `M = L^{m_M}` is at
least a number `m₀`, whatever the separation `R ≥ 1`. -/
theorem StepDataExist.exists_forall_le_mM {L : ℕ} (h : StepDataExist hG L aV0 aV1 B₃ εBF) :
    ∃ m₀ : ℕ, ∃ a > (0 : ℝ), ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ (V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ε : ℝ), (∀ c, V c ∈ G.carrier) → 0 ≤ ε →
        ε ≤ a → RegularData S V ε →
        ∃ D : StepData hG S aV0 aV1 B₃ εBF, D.V = V ∧ D.ε₁ = ε := by
  obtain ⟨m, R, a, ha, h⟩ := h
  refine ⟨m + R + 2, a, ha, fun S hSL hm h10 ↦ h S hSL (by omega) ?_ h10 ?_⟩
  · have hL1 : 1 < S.L := by have := S.three_le_L; omega
    calc R ≤ S.L ^ R := (Nat.lt_pow_self hL1).le
      _ ≤ S.L ^ (S.mM - m) := Nat.pow_le_pow_right S.Lpos (by omega)
      _ ≤ S.R * S.L ^ (S.mM - m) := Nat.le_mul_of_pos_left _ S.one_le_R
  · calc 2 * S.L ≤ S.L * S.L := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
      _ = S.L ^ 2 := (sq _).symm
      _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (by omega)
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R

/-- **Data of a step at any numbers are data of a step at the numbers of `StepDataExist`** (Core
`def:step-setting`(iii), `def:minimal`, `thm:minimiser`(i)): for numbers `a^v_0 > 0`, `a^v_1`,
`B₃ > 0`, `ε_BF` at which the data of a step exist, there are `m₀` and `c > 0` such that on every
sequence with `m₀ ≤ m_M` and `10 M < L^{m_𝕋}`, for data `D` of a step at any numbers
`a₀, a₁, b, ε_*` and every constant `D.ε₁ ≤ ε ≤ c` with `B₃ ε ≤ a₀` and `U ∈ 𝔘(B₃ ε)`, there are
data of a step at the first numbers with the same data `V`, the same configuration `U`, and the
constant `ε` (`StepData.monoClass`). -/
theorem StepDataExist.exists_monoClass {L : ℕ} (h : StepDataExist hG L aV0 aV1 B₃ εBF)
    (haV0 : 0 < aV0) (hB₃ : 0 < B₃) :
    ∃ m₀ : ℕ, ∃ c > (0 : ℝ), ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ {a₀ a₁ b εs : ℝ} (D : StepData hG S a₀ a₁ b εs) {ε : ℝ}, D.ε₁ ≤ ε → ε ≤ c → B₃ * ε ≤ a₀ →
        RegularField S hG D.U (B₃ * ε) →
        ∃ D' : StepData hG S aV0 aV1 B₃ εBF, D'.V = D.V ∧ D'.ε₁ = ε ∧ D'.U = D.U := by
  obtain ⟨m₀, a, ha, h⟩ := h.exists_forall_le_mM
  refine ⟨m₀, min a (aV0 / B₃), lt_min ha (div_pos haV0 hB₃),
    fun S hSL hm h10 a₀ a₁ b εs D ε hDε hε ha₀ hU ↦ ?_⟩
  obtain ⟨D', hV, rfl⟩ := h S hSL hm h10 D.V ε D.V_G (D.ε₁_nonneg.trans hDε)
    (hε.trans (min_le_left _ _)) (D.regular.mono hDε)
  exact ⟨D.monoClass D' hV hU ha₀ ((le_div_iff₀' hB₃).1 (hε.trans (min_le_right _ _))),
    rfl, rfl, rfl⟩

end RetainedUnit

namespace WilsonLoop

open RetainedUnit RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The background of our setting of a step -/

/-- **The background of a step is the configuration of upstream's data of a step, at upstream's
numbers** (Core `def:step-setting`(iii), `thm:minimiser`(i)): for numbers `a^v_0 > 0`, `a^v_1`,
`B₃ > 0`, `ε_BF` at which the data of a step exist (`RetainedUnit.StepDataExist`) there are `m₀` and
`c > 0` such that in the setting of a step at any numbers `a₀, a₁, b`, with the block size
`M = L^e`, `e ≥ m₀`, `10 M < L^{m_𝕋}`, `L ≤ M_c`, `1 ≤ b`, `b ε₁ ≤ c₂` and `0 ≤ a₀ ≤ c₂`, and for
every constant `ε₁ ≤ ε ≤ c` with `B₃ ε ≤ a₀`: if the background `U_{n+1}` of the mean rule lies in
`𝔘(B₃ ε)`, there are data of a step at the first numbers with the data `V`, the constant `ε` and the
configuration `U_{n+1}` (`IsStepSetting.toStepData`, `StepDataExist.exists_monoClass`). For
`b ε₁ ≤ B₃ ε` the last hypothesis is `IsStepSetting.regularField_stepBackground`. -/
theorem DomainSeq.IsStepSetting.exists_stepData_of_stepDataExist {hG : G.LieInput} {L : ℕ}
    {aV0 aV1 B₃ εBF : ℝ} (hData : StepDataExist hG L aV0 aV1 B₃ εBF) (haV0 : 0 < aV0)
    (hB₃ : 0 < B₃) :
    ∃ m₀ : ℕ, ∃ c > (0 : ℝ), ∀ {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, S.L = L → m₀ ≤ e → 10 * S.L ^ e < S.L ^ S.mT →
      ∀ {a₀ a₁ b ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}, D.IsStepSetting hr hG a₀ a₁ b Mc n V ε₁ →
        S.L ≤ Mc → 1 ≤ b → b * ε₁ ≤ regAvgSmallConst G r S.L → 0 ≤ a₀ →
        a₀ ≤ regAvgSmallConst G r S.L →
        ∀ {ε : ℝ}, ε₁ ≤ ε → ε ≤ c → B₃ * ε ≤ a₀ →
        RegularField D.toSeqDom hG
          ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀ a₁ V).cast D.size_eq_N0)
          (B₃ * ε) →
        ∃ D' : StepData hG D.toSeqDom aV0 aV1 B₃ εBF, D'.V = V.toLayer D ∧ D'.ε₁ = ε ∧
          D'.U = (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀ a₁ V).cast
            D.size_eq_N0 := by
  obtain ⟨m₀, c, hc, h⟩ := hData.exists_monoClass haV0 hB₃
  exact ⟨m₀, c, hc, fun {r hr S e he R _ D} hSL hm h10 a₀ a₁ b ε₁ Mc n V hset hLMc hb hbc ha₀ hc₀
    ε hε hεc hεa hU ↦
      h D.toSeqDom hSL hm h10 (hset.toStepData hLMc hb hbc ha₀ hc₀ le_rfl) hε hεc hεa hU⟩

/-! ### The regular minimal configurations of a level of the chain -/

/-- **The regular minimal configurations of a level are configurations of upstream's data of a
step** (Core `def:step-setting`(iii), `thm:minimiser`(i), `prop:regular-averages`(ii)): for
`𝔤 ≠ 0` and numbers `a^v_0`, `a^v_1`, `B₃ ≥ 1`, `ε_BF` at which the data of a step exist, in the
regime there is a number `c > 0` of the setting such that for `0 ≤ ρ`, `2ρ ≤ ε ≤ c`, on every torus
of the chain and at every level `j + 1 ≤ n + 1`, every configuration `U` of
`chainRegularLevel n m ρ (j + 1)` is the configuration `U_{j+1}` of data of a step on the sequence
of the level, with the data `M^{j+1} U` and the constant `ε`.

`U` is the minimal configuration of its averages, which are regular data with the constant `2ρ`
(`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`), so it is the background of our setting of a
step for them, and it lies in `𝔘(ρ) ⊆ 𝔘(B₃ ε)`.  The identity of `thm:small-field-step`(iii) is
stated for the data of a step with `B₃ ε ≤ c_loc`: with `ε = 2ρ` this is a further upper bound
for `ρ`. -/
theorem ZeroCouplingSetting.eventually_exists_stepData_of_mem_chainRegularLevel_blockRegime {L : ℕ}
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ c > (0 : ℝ), ∀ ρ ε : ℝ, 0 ≤ ρ → 2 * ρ ≤ ε →
      ε ≤ c → ∀ (n m j : ℕ) (hj : j ≤ n),
      ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
      ∃ D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF,
        D.V = (Data.ofLayer (j + 1) (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
          (Nat.succ_le_succ hj) U)).toLayer (P.levelTorus n m j hj) ∧
        D.ε₁ = ε ∧ D.U = U.toConfig.cast (P.size_eq_N0_levelSeqDom hj) := by
  have hB₃0 : 0 < B₃ := zero_lt_one.trans_le hB₃
  -- there are no settings for the other `L`
  by_cases hL : Odd L ∧ 49 ≤ L
  swap
  · exact .of_forall fun P ↦ absurd ⟨P.odd_L, P.fortyNine_le_L⟩ hL
  have haV0 : 0 < aV0 := hData.aV0_pos hL.1 (by omega)
  obtain ⟨m₀, c, hc, h⟩ :=
    DomainSeq.IsStepSetting.exists_stepData_of_stepDataExist hData haV0 hB₃0
  filter_upwards [eventually_le_pow_e_blockRegime G L (L ^ (m₀ + 1))] with P hMc
  have h3 := P.three_le_L
  have he : m₀ + 1 ≤ P.e := (Nat.pow_le_pow_iff_right (by omega : 1 < L)).1 hMc
  have hb := P.K.B₃_pos
  have hc₂ : 0 < regAvgSmallConst G P.r L :=
    regAvgSmallConst_pos G P.isLogRadius.pos (by omega)
  -- the bounds for the constant of the configuration at the numbers of the setting
  set c₀ := min (P.K.a₁v / (4 * P.K.B₃)) (regAvgSmallConst G P.r L / P.K.B₃)
  have hc₀ : 0 < c₀ := lt_min (div_pos P.K.a₁v_pos (by positivity)) (div_pos hc₂ hb)
  refine ⟨min c (min (P.K.a₀v / B₃) c₀), lt_min hc (lt_min (div_pos P.K.a₀v_pos hB₃0) hc₀),
    fun ρ ε hρ hρε hε n m j hj U hU ↦ ?_⟩
  have hεa : B₃ * ε ≤ P.K.a₀v :=
    (le_div_iff₀' hB₃0).1 (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρc₀ : 2 * ρ ≤ c₀ := hρε.trans (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h4 : 4 * P.K.B₃ * (2 * ρ) ≤ P.K.a₁v :=
    (le_div_iff₀' (by positivity)).1 (hρc₀.trans (min_le_left _ _))
  have hρc₂ : P.K.B₃ * (2 * ρ) ≤ regAvgSmallConst G P.r L :=
    (le_div_iff₀' hb).1 (hρc₀.trans (min_le_right _ _))
  have hρ2 : ρ ≤ regAvgSmallConst G P.r L := by nlinarith [P.K.one_le_B₃]
  have hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  have hK : P.K.Fits (P.levelTorus n m j hj) :=
    P.fitsBlock_chainScales _
  -- the setting of the step of the order `j` for the averages of `U`
  have hset : (P.levelTorus n m j hj).IsStepSetting P.isLogRadius G.lieInput_of_compactSpace
      P.K.a₀v P.K.a₁v P.K.B₃ L j
      (Data.ofLayer (j + 1) (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj' U))
      (2 * ρ) :=
    { twentySeven_le_R := P.twentySeven_le_R
      blockSize_le := Nat.le_self_pow (by omega) L
      Ω_eq_empty := DomainSeq.torus_Ω_of_lt (by omega)
      minimalOrbit := P.isMinimalOrbit.minimalOrbit_univ hK
      four_mul_le := h4
      isRegularData := DomainSeq.isRegularData_torus_ofLayer_fieldAverage hj' hρ hρ2 hU.2 }
  -- its background is `U`
  have hUb : (P.levelTorus n m j hj).stepBackground P.isLogRadius G.lieInput_of_compactSpace
      (TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)
      P.K.a₀v P.K.a₁v
      (Data.ofLayer (j + 1) (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj' U)) =
        U.toConfig :=
    congrArg GField.toConfig
      ((torusBackground_of_ne_zero _ _ _ _ _ _ _ _ hj' j.succ_ne_zero _).symm.trans hU.1)
  have hreg : RegularField (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace
      (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) (B₃ * ε) :=
    retained_regularField_mono _ _ _ (by nlinarith)
      ((restrict_univ_mem_regularFields_iff G.lieInput_of_compactSpace hρ U).1 hU.2)
  have h10 : 10 * L ^ P.e < L ^ (P.e + m + 1) := by
    have h49 := P.fortyNine_le_L
    calc 10 * L ^ P.e < L * L ^ P.e := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = L ^ (P.e + 1) := (pow_succ' _ _).symm
      _ ≤ L ^ (P.e + m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have key := h (D := P.levelTorus n m j hj) rfl (by omega) h10 hset le_rfl P.K.one_le_B₃ hρc₂
    P.K.a₀v_pos.le P.K.a₀v_le_regAvgSmallConst hρε (hε.trans (min_le_left _ _)) hεa
  rw [hUb] at key
  exact key hreg

/-- Restrict the block estimate for Core `def:step-setting` to `regime`. -/
theorem ZeroCouplingSetting.eventually_exists_stepData_of_mem_chainRegularLevel {L : ℕ}
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ c > (0 : ℝ), ∀ ρ ε : ℝ, 0 ≤ ρ → 2 * ρ ≤ ε →
      ε ≤ c → ∀ (n m j : ℕ) (hj : j ≤ n),
      ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
      ∃ D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF,
        D.V = (Data.ofLayer (j + 1) (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
          (Nat.succ_le_succ hj) U)).toLayer (P.levelTorus n m j hj) ∧
        D.ε₁ = ε ∧ D.U = U.toConfig.cast (P.size_eq_N0_levelSeqDom hj) :=
  (eventually_exists_stepData_of_mem_chainRegularLevel_blockRegime hData hB₃).filter_mono
    (regime_le_blockRegime G L)

end WilsonLoop

end CoreLean
