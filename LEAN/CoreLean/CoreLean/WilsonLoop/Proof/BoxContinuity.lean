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
* `PreCouplingConstants.eventually_δ_lt_a₁v` supplies the strict inequality needed
  to stay inside the regular set. The tested operation numbers record `δ̄_n ≤ 2 a_⋆`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

/-- **The cascade thresholds lie inside the domain of the minimiser for small couplings**
(Core `eq:cascade-factor`, `sec:constants`). This includes the last order, where no
further step is assumed. -/
theorem PreCouplingConstants.eventually_δ_lt_a₁v (C : PreCouplingConstants L) {r : ℝ}
    (K : MinimiserConstants G r L) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
      S.IsRunData 𝔇 → ∀ {eMc O}, 𝔇.HasPreCouplingNumbers K eMc O →
        ∀ n, 𝔇.δ n < 𝔇.c.a₁v := by
  refine (C.eventually_cascadeThreshold_ref (gt_mem_nhds K.a₁v_pos)).mono ?_
  intro γ hγ S ht 𝔇 hR eMc O hnum n
  rw [hR.δ_eq, DensityConstants.a₁v, hnum.a₁v_eq]
  exact ht n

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

namespace IsTestedOperationNumbers

variable (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
  (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x)

include h hR hop hx

/-- **Continuity of `χ_{n,Λ}` in the new field** (Core `def:box-background`(i),
`prop:box-background`(i)) along a history with `δ̄_n < a^v_1`, at fields at which
all the soft tests of the top label are nonzero. -/
theorem continuousAt_boxTestFactorAt_of_δ_lt {n : ℕ} {ℓ : Label S.cubeSystem n}
    {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hδ : 𝔇.δ n < 𝔇.c.a₁v)
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) {V₀ : GField G (S.cubeSystem.cellNum n)}
    (hV : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) V₀ ≠ 0) :
    ContinuousAt (ℓ.boxTestFactorAt (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling)) V₀ := by
  obtain ⟨b, -, -, hb⟩ := h.exists_boxConstants
  obtain ⟨_, -, hc⟩ := hop.exists_isStageConstant
  have hn := hb n ℓ.ord_le
  have hnum := hc x hx n ℓ.ord_le
  have hε : 0 < (𝔇.c.ε n).toReal :=
    (hR.toReal_ε n).symm ▸ S.couplingThreshold_ref_pos PC.A₀_pos _ n
  refine hX.continuousAt_boxTestFactorAt hnum.minimiserSetting hn.seven_le_R hnum.κs_pos
    hnum.κs_le hε ?_ hV
  exact (hn.five_mul_toReal_ε_le_δ hR hnum.κs_pos).trans_lt hδ

/-- **Continuity of the box density in the new field** (Core `lem:box-slice`,
`prop:box-background`, `prop:box-denominator`) along a history with `δ̄_n < a^v_1`.
The two tests in the hypotheses of the background proposition stay nonzero locally. -/
theorem continuousAt_boxDensity_of_δ_lt {n : ℕ} {ℓ : Label S.cubeSystem n}
    {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hδ : 𝔇.δ n < 𝔇.c.a₁v)
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) (R : SignedPerm (Fin 4))
    {V₀ : GField G (S.cubeSystem.cellNum n)}
    (hV : 𝔇.c.historyTests.labelTest (Label.top S.cubeSystem n ℓ.ord_le) V₀ ≠ 0)
    (hbox : ℓ.IsBoxTested (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V₀) :
    ContinuousAt (ℓ.boxDensity (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s) V₀ := by
  obtain ⟨b, hs, -, hb⟩ := h.exists_boxConstants
  obtain ⟨_, -, hc⟩ := hop.exists_isStageConstant
  have hn := hb n ℓ.ord_le
  have hnum := hc x hx n ℓ.ord_le
  have hS := hnum.minimiserSetting
  have hε : 0 < (𝔇.c.ε n).toReal :=
    (hR.toReal_ε n).symm ▸ S.couplingThreshold_ref_pos PC.A₀_pos _ n
  have htest := hX.eventually_isBoxTested hS hn.seven_le_R hnum.κs_pos hnum.κs_le hε
    ((hn.five_mul_toReal_ε_le_δ hR hnum.κs_pos).trans_lt hδ) hV hbox
  have hM : 0 < (S.cubeSystem.M : ℝ) := by
    exact_mod_cast pow_pos S.cubeSystem.L_pos S.cubeSystem.eM
  have hB := b.one_le_B₈
  rw [hs]
  refine hX.continuousAt_boxDensity_of_boxBackgroundProperty hS R hnum.κs_pos hε
    (εb := b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7 * (S.parameterSystem x).ε n)
    (α := 5 * 𝔇.c.minimiser.B₃ * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε n)
    ?_ ((hn.plaquette_bound_le_δ hR).trans_lt hδ) ?_ ?_
  · positivity
  · rw [hS.cubeTest_eq]
    exact b.isCriticalClosedConstants.isClosed _ rfl _ hS.eMc_le_eM₂ _ _ _ hX.one_le _ _
      hX.isFreeDataRegion _ (b.smallness_pos hM).le le_rfl
  · filter_upwards [htest] with U hU
    rw [hR.toReal_ε]
    exact Label.DenominatorHyp.boxBackgroundProperty_of_isBoxSmall (S := S.parameterSystem x)
      (a := PC.admissibleConstants) (γ₀ := PC.γ) (ĝ := S.ref)
      { hU with
        isAdmissible := S.isAdmissible_parameterSystem hx
        ref_le := S.tube.ref_le_gamma _
        κs_le := hR.κs_eq.symm.trans_le hnum.κs_le
        minimiserSetting := hS
        κs_eq := hR.κs_eq
        g_eq := rfl
        ε_eq := hR.ε_eq n
        isSmallOld := hX } b.isBoxGeneralConstants (hn.isBoxSmall hR x)

end IsTestedOperationNumbers

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
