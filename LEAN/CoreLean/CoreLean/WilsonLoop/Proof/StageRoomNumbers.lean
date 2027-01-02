module

public import CoreLean.WilsonLoop.Core.StageEarlierTests
public import CoreLean.WilsonLoop.Proof.LastStageRoom
public import CoreLean.WilsonLoop.Proof.StageRoomStep
public import CoreLean.WilsonLoop.Proof.TestedOperationNumbers

/-!
# The numbers of the run at which the stages of the operation have room

The stages of the operation `𝐑` on a small and old component have room at old data near `1` if the
couplings are small against `a_⋆` (`MinimiserConstants.IsStageRoomStepConstants`,
`MinimiserConstants.IsLastStageRoomConstants`).  The Core (`sec:constants`) chooses `a_⋆` before the
bound `γ` of the couplings, and takes the thresholds of the couplings small against it (the
paragraph after `eq:a-star`).  This file states the conditions on the numbers of the run of a tube
which this needs, and proves that they hold for all small `γ`.

The condition `𝔤 ≠ 0` is among them.  The density of a relic region has the factor
`1 - χ_m(Y^{∼-6})` (`def:r-operation`), which vanishes for the trivial group, as every test passes.

## Main definitions

* `MinimiserConstants.HasStageRoomThresholds`: for small `a_⋆`, large `M` and all constants chosen
  after them, both conditions hold below some bound of the couplings.
* `ParameterConstants.TubeSetting.IsStageRoomNumbers`: the conditions along the run.

## Main statements

* `MinimiserConstants.eventually_hasStageRoomThresholds`: the thresholds exist in the regime of
  `thm:minimiser`.
* `PreCouplingConstants.exists_eventually_isStageRoomNumbers`: the conditions hold for all small
  `γ`.
* `ParameterConstants.TubeSetting.IsStageRoomNumbers.passesStageRoom`,
  `.exists_forall_hasStageRoomAt_depth`: with them, along every history, a stage passes its room on
  and the last stage has room at old data near `1`.

## References

* Core, `sec:constants`, `eq:a-star`, `prop:preparatory-tests`, `prop:last-tests`,
  `lem:last-tests-conditions`, `def:r-operation`.
* [WL] `app:constants`.
-/

@[expose] public section

open Filter

open scoped ENNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The thresholds -/

/-- **There are bounds of the couplings below which the stages have room** (Core, `eq:a-star`,
`sec:constants`), at the numbers `K` of `thm:minimiser` and the block size `M_c = L^{eMc}`: there
are `a₀ > 0` and a bound from below of the block size `M`, such that for every larger `M`, every
`a_⋆ ≤ a₀`, all constants `a` of `def:admissible` with `p₀ > 0` and every `β > 0`, for the couplings
of at most some `γ₀ > 0` a stage passes its room on (`IsStageRoomStepConstants`) and the last stage
has room at old data near `1` (`IsLastStageRoomConstants`). -/
def MinimiserConstants.HasStageRoomThresholds {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) : Prop :=
  ∃ a₀ > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, 0 < a.p₀ → ∀ β : ℝ, 0 < β → ∃ γ₀ > (0 : ℝ),
      K.IsStageRoomStepConstants hr hG eMc aStar a β M γ₀ ∧
        K.IsLastStageRoomConstants hr hG eMc aStar a β M γ₀

/-- **The thresholds of the room of the stages exist in the regime of `thm:minimiser`** (Core,
`prop:preparatory-tests`, `prop:last-tests`, `sec:constants`): for a compact connected group and
`L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds and every large block size
`M_c = L^{eMc}`. -/
theorem MinimiserConstants.eventually_hasStageRoomThresholds [ConnectedSpace G.carrier] {r : ℝ}
    {L : ℕ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime (G := G) L hr hG, ∀ᶠ eMc in atTop,
      K.HasStageRoomThresholds hr hG eMc := by
  filter_upwards [eventually_exists_isPreparatoryConstants hr hG hL,
    eventually_exists_isLastStageRoomConstants hr hG hL] with K ⟨δ, hδ, h₁⟩ h₂
  filter_upwards [h₁, h₂] with eMc ⟨a₁, ha₁, A, hA, h₁⟩ ⟨a₂, ha₂, h₂⟩
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, h₂.mono fun M h₂ aStar ha haa a hp₀ β hβ ↦ ?_⟩
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨c, hc, h₁⟩ := h₁ aStar ha haa₁
  obtain ⟨γ₁, hγ₁, h₁⟩ :=
    h₁.exists_isStageRoomStepConstants hδ hc (zero_le_one.trans hA) ha a hp₀.le hβ
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ aStar ha haa₂ a hp₀ β hβ
  exact ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (h₁ M).mono (min_le_left _ _), h₂.mono (min_le_right _ _)⟩

/-! ### The conditions along the run -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

/-- **The conditions on the numbers of the run of a tube with which the stages of the operation have
room along a history** (Core, `sec:constants`, `eq:a-star`, `prop:preparatory-tests`,
`prop:last-tests`): those with which the sharp tests equal one (`IsTestedOperationNumbers`);
`𝔤 ≠ 0`, without which the density of a relic region vanishes at the fields near `1`; and at every
order the bound `γ` of the couplings is so small, after the `a_⋆` of the operation, that below it a
stage passes its room on, and the last stage has room at old data near `1`.

They follow from the order of choices of the Core
(`PreCouplingConstants.exists_eventually_isStageRoomNumbers`). -/
structure IsStageRoomNumbers : Prop extends S.IsTestedOperationNumbers 𝔇 where
  /-- `𝔤 ≠ 0` ([WL] takes `G` simple). -/
  nontrivial_lieSpace : Nontrivial (LieSpace 𝔇.c.hG)
  /-- `γ` is small enough for the step from the stage `m + 1` to the stage `m` (Core
  `prop:preparatory-tests`(i), (vi)). -/
  isStageRoomStepConstants : ∀ n ≤ S.k,
    𝔇.c.minimiser.IsStageRoomStepConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc (𝔇.op n).aStar
      PC.admissibleConstants wlCascadeBeta S.cubeSystem.M PC.γ
  /-- `γ` is small enough for the last stage (Core `prop:last-tests`). -/
  isLastStageRoomConstants : ∀ n ≤ S.k,
    𝔇.c.minimiser.IsLastStageRoomConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc (𝔇.op n).aStar
      PC.admissibleConstants wlCascadeBeta S.cubeSystem.M PC.γ

namespace IsStageRoomNumbers

variable {S 𝔇} (h : S.IsStageRoomNumbers 𝔇) (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
  {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} {ℓ : Label S.cubeSystem n}
  {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X)

include h hR hop hx

/-- **Every stage passes its room on along every history** (Core, `prop:preparatory-tests`(i),
(vi)), with the constant `3/2 a_⋆`. -/
theorem passesStageRoom :
    hX.PassesStageRoom 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
      (3 / 2 * (𝔇.op n).aStar) := by
  obtain ⟨_, -, hc⟩ := hop.exists_isStageConstant
  have hnum := hc x hx n ℓ.ord_le
  have hβ := hop.hasCoreNumbers.op_β_eq n
  exact h.isStageRoomStepConstants n ℓ.ord_le (S.parameterSystem x) S.ref
    (S.isAdmissible_parameterSystem hx) rfl (S.tube.ref_le_gamma _) 𝔇.hL _ hnum.minimiserSetting
    hnum.usesMeanTransports n ℓ (𝔇.op n) X hX (hR.hasSystemNumbers_stageNumbers x n) hβ
    (hβ ▸ hR.κs_eq.symm.trans_le h.κs_le) rfl (hR.depth_eq _) fun i _ ↦ congrFun (hR.δ'_eq _) i

@[deprecated (since := "2027-01-02")] alias hasStageRoomAt_of_stageNext := passesStageRoom

/-- **The last stage has room at old data near `1` along every history** (Core,
`prop:last-tests`): there is `η > 0` such that for every field `V` at which the test function of `X`
does not vanish, and all old data `F` within `δ̄_n` of `1`, and within `η` off the old region, there
are data `W` which are `V` off the box and `F` on the old bonds of `X` which no stage writes, at
which the last stage has room with the constant `3/2 a_⋆`. -/
theorem exists_forall_hasStageRoomAt_depth :
    ∃ η > (0 : ℝ≥0∞), ∀ V : GField G (S.cubeSystem.cellNum n),
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toHistoryTests.regionTest n ℓ.ord_le
        ((S.cubeSystem.pi n ℓ.ord_le).unionSites X) V ≠ 0 →
      ∀ F : Data G S.cubeSystem.toScales,
        ℓ.IsOldDataNear (𝔇.op n) X (ENNReal.ofReal (𝔇.δ n)) η F →
        ∃ W : Data G S.cubeSystem.toScales,
          (∀ b ∈ ℓ.offBoxBonds (𝔇.op n) X, W n b.1 b.2 = V b.1 b.2) ∧
          (∀ i (_ : i ≤ S.cubeSystem.k), ∀ b : Fin 4 × Site (S.cubeSystem.cellNum i),
            (⟨i, b⟩ : S.cubeSystem.toScales.Bond) ∈ ℓ.dataBonds X →
            .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex (𝔇.op n).toOperationParams X n → i < n →
              W i b.1 b.2 = F i b.1 b.2) ∧
          hX.HasStageRoomAt 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
            (𝔇.op n).depth (3 / 2 * (𝔇.op n).aStar) W := by
  obtain ⟨_, -, hc⟩ := hop.exists_isStageConstant
  have hnum := hc x hx n ℓ.ord_le
  have hβ := hop.hasCoreNumbers.op_β_eq n
  rw [hR.δ_eq]
  exact h.isLastStageRoomConstants n ℓ.ord_le (S.parameterSystem x) S.ref
    (S.isAdmissible_parameterSystem hx) rfl (S.tube.ref_le_gamma _) 𝔇.hL _ hnum.minimiserSetting
    hnum.usesMeanTransports n ℓ (𝔇.op n) X hX (hR.hasSystemNumbers_stageNumbers x n) hβ
    (hβ ▸ hR.κs_eq.symm.trans_le h.κs_le) rfl (hR.depth_eq _) fun i _ ↦ congrFun (hR.δ'_eq _) i

end IsStageRoomNumbers

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} {rG : ℝ} {K : MinimiserConstants G rG L} {hrG : G.IsLogRadius rG}
  {hG : G.LieInput} {eMc : ℕ}

open ParameterConstants.TubeSetting in
/-- **The stages of the operation have room for all small `γ`** (Core `sec:constants`, `eq:a-star`,
`prop:preparatory-tests`, `prop:last-tests`; [WL] `app:constants`), for `𝔤 ≠ 0`: for numbers `K` of
`thm:minimiser`, a block size `M_c` and numbers `b` of the box with the thresholds of
`lem:operation-tests` (`MinimiserConstants.HasOperationTestsThresholds`) and of the room of the
stages (`MinimiserConstants.HasStageRoomThresholds`), which exist beyond some thresholds, there are
`a₁ > 0` and a block size `Mmin` such that for all constants `C` chosen before `γ` with `M ≥ Mmin`,
`p₀ > 0` and `κ_s ≤ ¼ β`, and every `a_⋆ ∈ (0, a₁]`, the run data with these numbers have the
conditions `IsStageRoomNumbers` for all small `γ`, at every tube setting.  The number `a_⋆` is
chosen before `γ`, as in `exists_eventually_isTestedOperationNumbers`. -/
theorem exists_eventually_isStageRoomNumbers [Nontrivial (LieSpace hG)]
    (b : K.BoxConstants hrG hG eMc) (hK : K.HasOperationTestsThresholds hrG hG eMc b.c₉)
    (hroom : K.HasStageRoomThresholds hrG hG eMc) :
    ∃ a₁ > 0, ∃ Mmin : ℕ, ∀ C : PreCouplingConstants L, Mmin ≤ L ^ C.m → 0 < C.p₀ →
      C.κs ≤ wlCascadeBeta / 4 → ∀ (O : OldTestsConstants) {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
          S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
            𝔇.c.HasOperationNumbers (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar →
              𝔇.s = b.smallness ((L ^ C.m : ℕ) : ℝ) → S.IsStageRoomNumbers 𝔇 := by
  obtain ⟨a₁, ha₁, M₁, htest⟩ := exists_eventually_isTestedOperationNumbers b hK
  obtain ⟨a₂, ha₂, hM⟩ := hroom
  obtain ⟨M₂, hM⟩ := eventually_atTop.1 hM
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, max M₁ M₂, fun C hCM hp hκ O aStar ha haa ↦ ?_⟩
  obtain ⟨hCM₁, hCM₂⟩ := max_le_iff.1 hCM
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  -- the thresholds for the constants at one `γ₁`, which serve for the smaller ones
  obtain ⟨γ₀, hγ₀, hstep, hlast⟩ := hM _ hCM₂ aStar ha haa₂
    (C.toParameterConstants γ₁ hγ₁).admissibleConstants hp wlCascadeBeta wlCascadeBeta_pos
  filter_upwards [htest C hCM₁ hp.le hκ O ha haa₁,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hγ₀ hγ₁.γ_pos))]
    with γ htest hγle hγ S 𝔇 hR hnum hop hs
  obtain ⟨hγ₀', hγ₁'⟩ := le_min_iff.1 hγle
  exact
    { htest hγ S 𝔇 hR hnum hop hs with
      nontrivial_lieSpace := ‹Nontrivial (LieSpace hG)›
      isStageRoomStepConstants := fun n _ ↦ by
        rw [(hop n).2]
        exact hnum.transport (p := fun _ hr K' eMc _ ↦ K'.IsStageRoomStepConstants hr _ eMc
          aStar _ wlCascadeBeta _ γ) ((hstep.withGamma hγ.γ_pos hγ₁').mono hγ₀')
      isLastStageRoomConstants := fun n _ ↦ by
        rw [(hop n).2]
        exact hnum.transport (p := fun _ hr K' eMc _ ↦ K'.IsLastStageRoomConstants hr _ eMc
          aStar _ wlCascadeBeta _ γ) ((hlast.withGamma hγ.γ_pos hγ₁').mono hγ₀') }

end PreCouplingConstants

end CoreLean.WilsonLoop
