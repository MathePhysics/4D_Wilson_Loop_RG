module

public import CoreLean.WilsonLoop.Core.BoxDensityContinuity
public import CoreLean.WilsonLoop.Proof.TestedOperationNumbers

/-!
# Continuity of the tests of the box along a history

The operation of Core `def:r-operation` reads the new block field through the test
`χ_{n,Λ}` of `def:box-background` and the density of `eq:box-density`. Continuity at fields
passing the tests of the top label serves the representatives of Supplement `S-prop:flat-values`.

* `RunData.IsTestedBoxNumbers.plaquette_bound_le_δ` uses `eq:relic-data-room` to
  control the plaquette bounds for both the test and the weight by `δ̄_n`.
* `IsBoxNumbersAt` has the numbers of the box and of the stages at an order of a history, and
  `IsTestedOperationNumbers.exists_isBoxNumbersAt` gives them.
* `IsTestedOperationNumbers.isClosed_criticalSmallSet_and_eventually_boxBackgroundProperty` has the
  inputs of the continuity of the weight and of the density of the box.
* `IsTestedOperationNumbers.continuousAt_boxTestFactorAt` and `.continuousAt_boxDensity` are the
  continuity along a history. The bound `δ̄_n < a^v_1` among the numbers of the operation
  keeps the fields inside the regular set.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}

/-- **The plaquette bound for the support of the weight is at most `δ̄_n`** (Core
`eq:relic-data-room`, `prop:history-regular`). -/
theorem _root_.CoreLean.WilsonLoop.RunData.IsTestedBoxNumbers.plaquette_bound_le_δ
    {n : ℕ} {b : 𝔇.BoxConstants}
    (hb : 𝔇.IsTestedBoxNumbers PC.admissibleConstants S.ref PC.γ b n)
    (hR : S.IsRunData 𝔇) :
    5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (𝔇.c.ε n).toReal +
      4 * ((1 + 𝔇.c.κs) * ((𝔇.op n).M₀ * (𝔇.c.ε n).toReal)) ≤ 𝔇.δ n := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb.relic_data_room
    (𝔇.c.ε n).toReal_nonneg).trans_eq ?_)
  · exact le_of_eq (by ring)
  · rw [hR.δ_eq, hR.toReal_ε]
    rfl

/-- **The test threshold lies below the cascade bound** (Core `eq:relic-data-room`).
The first term of the bound for the weight dominates `5 ε_n`. -/
theorem _root_.CoreLean.WilsonLoop.RunData.IsTestedBoxNumbers.five_mul_toReal_ε_le_δ
    {n : ℕ} {b : 𝔇.BoxConstants}
    (hn : 𝔇.IsTestedBoxNumbers PC.admissibleConstants S.ref PC.γ b n)
    (hR : S.IsRunData 𝔇) (hk : 0 < 𝔇.c.κs) :
    5 * (𝔇.c.ε n).toReal ≤ 𝔇.δ n := by
  have hε := (𝔇.c.ε n).toReal_nonneg
  have hM : (1 : ℝ) ≤ S.cubeSystem.M := by
    exact_mod_cast pow_pos S.cubeSystem.L_pos S.cubeSystem.eM
  have hm := (𝔇.op n).M₀_pos
  refine le_trans ?_ (hn.plaquette_bound_le_δ hR)
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ hε) (by positivity)
  exact (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 5) b.one_le_B₈).trans
    (le_mul_of_one_le_right (by have := b.one_le_B₈; positivity) (one_le_pow₀ hM))

variable (S 𝔇) in
/-- **The numbers of the box and of the stages at the order `n` of a history** (Core
`thm:r-operation`, `def:box-weight`, `lem:stage-coordinates`), for the numbers `b` of the box and
the number `c` of the stages.  They exist by `IsTestedOperationNumbers.exists_isBoxNumbersAt`. -/
structure IsBoxNumbersAt (x : ℕ → ℝ) (n : ℕ) (b : 𝔇.BoxConstants) (c : ℝ) : Prop where
  /-- `s = c₉ M^{-10}`. -/
  s_eq : 𝔇.s = b.smallness S.cubeSystem.M
  /-- `M₀` is the scale of the cut-offs of the numbers `b`. -/
  M₀_eq : ∀ j, (𝔇.op j).M₀ = b.cutoffScale N S.cubeSystem.M
  /-- The conditions on the numbers of the box. -/
  box : 𝔇.IsTestedBoxNumbers PC.admissibleConstants S.ref PC.γ b n
  /-- The conditions on the numbers of the stages. -/
  stage : 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
    (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op n) n
  /-- The thresholds of the tests are positive. -/
  ε_pos : 0 < (𝔇.c.ε n).toReal

namespace IsTestedOperationNumbers

variable (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
  (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x)

include h hR hop hx

/-- **The numbers of the box and of the stages exist at every order of a history** (Core
`thm:r-operation`, `lem:stage-coordinates`). -/
theorem exists_isBoxNumbersAt {n : ℕ} (hn : n ≤ S.k) : ∃ b c, S.IsBoxNumbersAt 𝔇 x n b c := by
  obtain ⟨b, hs, hM₀, hb⟩ := h.exists_boxConstants
  obtain ⟨c, -, hc⟩ := hop.exists_isStageConstant
  exact ⟨b, c, hs, hM₀, hb n hn, hc x hx n hn,
    (hR.toReal_ε n).symm ▸ S.couplingThreshold_ref_pos PC.A₀_pos _ n⟩

/-- **The tests of the box stay nonzero nearby** along a history (Core `prop:box-background`(i)),
where the tests of the top label do not vanish. -/
theorem eventually_isBoxTested {n : ℕ} {ℓ : Label S.cubeSystem n}
    {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) {V₀ : GField G (S.cubeSystem.cellNum n)}
    (hV : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) V₀ ≠ 0)
    (hbox : ℓ.IsBoxTested (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V₀) :
    ∀ᶠ V in 𝓝 V₀, ℓ.IsBoxTested (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V := by
  obtain ⟨b, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  exact hX.eventually_isBoxTested H.stage.minimiserSetting H.box.seven_le_R H.stage.κs_pos
    H.stage.κs_le H.ε_pos
    ((H.box.five_mul_toReal_ε_le_δ hR H.stage.κs_pos).trans_lt (h.δ_lt n ℓ.ord_le)) hV hbox

/-- **The closed set of small critical fields, and the background near a field which passes the
tests** (Core `prop:free-data`, `prop:box-background`(i)), along a history: the two inputs of the
continuity of the weight and of the density of the box. -/
theorem isClosed_criticalSmallSet_and_eventually_boxBackgroundProperty {n : ℕ}
    {ℓ : Label S.cubeSystem n} {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) {V₀ : GField G (S.cubeSystem.cellNum n)}
    (hV : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) V₀ ≠ 0)
    (hbox : ℓ.IsBoxTested (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V₀)
    {b : 𝔇.BoxConstants} {c : ℝ} (H : S.IsBoxNumbersAt 𝔇 x n b c) :
    IsClosed ((𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.criticalSmallSet
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling).𝔱 n ℓ.ord_le
        ((S.cubeSystem.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox (𝔇.op n).toOperationParams X) 𝔇.s) ∧
      ∀ᶠ V in 𝓝 V₀,
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.BoxBackgroundProperty
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).𝔱 n ℓ.ord_le
          ((S.cubeSystem.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox (𝔇.op n).toOperationParams X) 𝔇.s V
          (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (𝔇.c.ε n).toReal)
          (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7 * (S.parameterSystem x).ε n)
          (5 * 𝔇.c.minimiser.B₃ * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε n) := by
  have hS := H.stage.minimiserSetting
  have hM : 0 < (S.cubeSystem.M : ℝ) := by
    exact_mod_cast pow_pos S.cubeSystem.L_pos S.cubeSystem.eM
  rw [H.s_eq]
  constructor
  · rw [hS.cubeTest_eq]
    exact b.isCriticalClosedConstants.isClosed _ rfl _ hS.eMc_le_eM₂ _ _ _ hX.one_le _ _
      hX.isFreeDataRegion _ (b.smallness_pos hM).le le_rfl
  · filter_upwards [h.eventually_isBoxTested hR hop hx hX hV hbox] with U hU
    rw [hR.toReal_ε]
    exact Label.DenominatorHyp.boxBackgroundProperty_of_isBoxSmall (S := S.parameterSystem x)
      (a := PC.admissibleConstants) (γ₀ := PC.γ) (ĝ := S.ref)
      { hU with
        isAdmissible := S.isAdmissible_parameterSystem hx
        ref_le := S.tube.ref_le_gamma _
        κs_le := hR.κs_eq.symm.trans_le H.stage.κs_le
        minimiserSetting := hS
        κs_eq := hR.κs_eq
        g_eq := rfl
        ε_eq := hR.ε_eq n
        isSmallOld := hX } b.isBoxGeneralConstants (H.box.isBoxSmall hR x)

/-- **Continuity of `χ_{n,Λ}` in the new field** (Core `def:box-background`(i),
`prop:box-background`(i)) along a history, at fields at which all the soft tests of the top
label are nonzero. -/
theorem continuousAt_boxTestFactorAt {n : ℕ} {ℓ : Label S.cubeSystem n}
    {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) {V₀ : GField G (S.cubeSystem.cellNum n)}
    (hV : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) V₀ ≠ 0) :
    ContinuousAt (ℓ.boxTestFactorAt (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling)) V₀ := by
  obtain ⟨b, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  refine hX.continuousAt_boxTestFactorAt H.stage.minimiserSetting H.box.seven_le_R H.stage.κs_pos
    H.stage.κs_le H.ε_pos ?_ hV
  exact (H.box.five_mul_toReal_ε_le_δ hR H.stage.κs_pos).trans_lt (h.δ_lt n ℓ.ord_le)

/-- **Continuity of the box density in the new field** (Core `lem:box-slice`,
`prop:box-background`, `prop:box-denominator`) along a history.
The two tests in the hypotheses of the background proposition stay nonzero locally. -/
theorem continuousAt_boxDensity {n : ℕ} {ℓ : Label S.cubeSystem n}
    {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) (R : SignedPerm (Fin 4))
    {V₀ : GField G (S.cubeSystem.cellNum n)}
    (hV : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) V₀ ≠ 0)
    (hbox : ℓ.IsBoxTested (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V₀) :
    ContinuousAt (ℓ.boxDensity (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s) V₀ := by
  obtain ⟨b, c, H⟩ := h.exists_isBoxNumbersAt hR hop hx ℓ.ord_le
  obtain ⟨hclosed, hbg⟩ :=
    h.isClosed_criticalSmallSet_and_eventually_boxBackgroundProperty hR hop hx hX hV hbox H
  have hB := b.one_le_B₈
  exact hX.continuousAt_boxDensity_of_boxBackgroundProperty H.stage.minimiserSetting R
    H.stage.κs_pos H.ε_pos (by positivity)
    ((H.box.plaquette_bound_le_δ hR).trans_lt (h.δ_lt n ℓ.ord_le)) hclosed hbg

end IsTestedOperationNumbers

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
