module

public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.OperationTestsConstants
public import CoreLean.WilsonLoop.Proof.OperationNumbers

/-!
# The numbers of the run at which the sharp tests of the operation equal one

The factors of the operation `𝐑` (Core `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`) contain the characteristic functions `𝟏^{(m+1)}_X` and `χ_Ax` of the fields, and
the functions of the box are `0` where its configurations are not defined.  By `lem:operation-tests`
the characteristic functions equal one and the configurations are defined wherever the listed tests
do not vanish, for constants chosen in the order of `sec:constants`.  This file states the
conditions on the numbers of the run of a tube which this needs, and proves that they hold for all
small `γ`.

## Main definitions

* `RunData.IsTestedBoxNumbers`: the conditions on the numbers of the box at one order.
* `ParameterConstants.TubeSetting.IsTestedOperationNumbers`: the conditions along the run.

## Main statements

* `ParameterConstants.TubeSetting.IsTestedOperationNumbers.operationFactorsEqOne`: with them
  `lem:operation-tests` holds along every history.
* `RunData.IsTestedBoxNumbers.isBoxSmall`: they contain the size conditions of
  `prop:box-background` at the parameters of every history.
* `ParameterConstants.TubeSetting.IsTestedOperationNumbers.exists_boxBackgroundProperty`: with them
  the background of the box exists where its tests do not vanish (`prop:box-background`(i)).
* `PreCouplingConstants.eventually_δ_lt_a₁v`: `δ̄_n < a^v_1` for all small `γ`.
* `PreCouplingConstants.exists_eventually_isTestedOperationNumbers`: they hold for all small `γ`.

## Implementation notes

* `IsOperationNumbers` and `HasRegularHistories` do not contain these conditions: the first bounds
  the densities of the boxes only, and the second has `eq:box-smallness` and `eq:relic-data-room` at
  numbers which are not tied to those of the box.
* `κ_s ≤ ¼ β` is a condition between constants chosen before `γ`; [WL] `app:constants` has
  `κ_s = β/30`.

## References

* Core, `lem:operation-tests`, `prop:preparatory`, `prop:box-background`, `eq:box-smallness`,
  `eq:relic-data-room`, `eq:a-star`, `lem:last-tests-conditions`, `sec:constants`.
* [WL] `app:constants`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The conditions on the numbers `b` of the box at the order `n`** (Core), for a bound `γ` of the
couplings, the constants `a` of `def:admissible` and the reference couplings `ĝ`: `γ` is below a
threshold of `lem:operation-tests`, and the size conditions of `prop:box-background`(i) and
`eq:relic-data-room` hold at `b`. -/
structure RunData.IsTestedBoxNumbers {C : CubeSystem} (𝔇 : RunData C G) (a : AdmissibleConstants)
    (ĝ : ℕ → ℝ) (γ : ℝ) (b : 𝔇.BoxConstants) (n : ℕ) : Prop where
  /-- `γ` is at most a number `γ₀` below which `lem:operation-tests` holds (Core `sec:constants`:
  the bound of the couplings is chosen last). -/
  exists_isOperationTestsConstants : ∃ γ₀, γ ≤ γ₀ ∧
    𝔇.c.minimiser.IsOperationTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc b.c₉ (𝔇.op n).aStar a
      wlCascadeBeta C.M γ₀
  /-- `R_n ≥ 7` (Core `prop:box-background`, `lem:last-tests-conditions`). -/
  seven_le_R : 7 ≤ C.R n
  /-- `M^{16} ε_n ≤ c₁₀` (Core `eq:box-smallness`). -/
  box_smallness_one : (C.M : ℝ) ^ 16 * (𝔇.c.ε n).toReal ≤ b.c₁₀
  /-- `M⁵ R_n ε_n ≤ c₁₀` (Core `eq:box-smallness`). -/
  box_smallness_two : (C.M : ℝ) ^ 5 * C.R n * (𝔇.c.ε n).toReal ≤ b.c₁₀
  /-- `5 B₈ M⁶ + 4 (1 + κ_s) M₀ ≤ 2^{7+r} L² (log ĝ_n⁻²)^{r_F}` (Core `eq:relic-data-room`). -/
  relic_data_room : 5 * b.B₈ * (C.M : ℝ) ^ 6 + 4 * (1 + 𝔇.c.κs) * (𝔇.op n).M₀ ≤
    a.cascadeFactor C.L ĝ n

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

variable {S 𝔇} in
/-- **The size conditions of `prop:box-background` at the parameters of a history** (Core,
`eq:box-smallness`; `ParameterSystem.IsBoxSmall`), from the conditions on the numbers of the box at
the numbers of the run, whose thresholds `ε_n` are those of the parameters. -/
theorem _root_.CoreLean.WilsonLoop.RunData.IsTestedBoxNumbers.isBoxSmall {a : AdmissibleConstants}
    {ĝ : ℕ → ℝ} {γ : ℝ} {b : 𝔇.BoxConstants} {n : ℕ} (h : 𝔇.IsTestedBoxNumbers a ĝ γ b n)
    (hR : S.IsRunData 𝔇) (x : ℕ → ℝ) : (S.parameterSystem x).IsBoxSmall b.c₁₀ n where
  seven_le_R := h.seven_le_R
  pow_sixteen_mul_ε_le := (congrArg _ (hR.toReal_ε n)).symm.trans_le h.box_smallness_one
  pow_five_mul_R_mul_ε_le := (congrArg _ (hR.toReal_ε n)).symm.trans_le h.box_smallness_two

variable {S 𝔇} in
/-- **The numbers of the stages of run data of a tube are those of the parameters of `x`** at every
order (Core, `def:parameters`). -/
theorem IsRunData.hasSystemNumbers_stageNumbers (hR : S.IsRunData 𝔇) (x : ℕ → ℝ) (n : ℕ) :
    StageNumbers.HasSystemNumbers (S := S.parameterSystem x)
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) n where
  κs_eq := hR.κs_eq
  g_eq _ _ := rfl
  ε_eq i _ := hR.ε_eq i
  ϑ_eq i _ := hR.ϑ_eq i

/-- **The conditions on the numbers of the run of a tube with which the sharp tests of the operation
equal one, and the configurations of the boxes are defined, where the other tests do not vanish**
(Core, `lem:operation-tests`, `prop:preparatory`, `prop:box-background`, `eq:relic-data-room`):
`κ_s ≤ ¼ β`; for numbers `b` of the box which give the smallness `s` and the number `M₀` of the run,
the conditions `RunData.IsTestedBoxNumbers` at every order; `δ̄_n ≤ 2 a_⋆`, so that data with
a history are regular with the constant of the operation; and `δ̄_n < a^v_1`, so that they are
inside the domain of the minimisers.

In the Core they follow from the choice of the constants in `sec:constants`: `a_⋆` is small in
terms of the numbers of the minimisers, `M` is large, and `γ` is chosen last
(`PreCouplingConstants.exists_eventually_isTestedOperationNumbers`). -/
structure IsTestedOperationNumbers : Prop where
  /-- `κ_s ≤ ¼ β` (Core `prop:preparatory-tests`; [WL] `app:constants`, stage 0, has
  `κ_s = β/30`). -/
  κs_le : 𝔇.c.κs ≤ wlCascadeBeta / 4
  /-- The conditions on numbers of the box which are those of the run (Core `thm:r-operation`,
  `def:box-weight`: `s = c₉ M^{-10}` and `M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}`). -/
  exists_boxConstants : ∃ b : 𝔇.BoxConstants, 𝔇.s = b.smallness S.cubeSystem.M ∧
    (∀ j, (𝔇.op j).M₀ = b.cutoffScale N S.cubeSystem.M) ∧
      ∀ n ≤ S.k, 𝔇.IsTestedBoxNumbers PC.admissibleConstants S.ref PC.γ b n
  /-- `δ̄_n ≤ 2 a_⋆` (Core, the paragraph after `eq:a-star`: the numbers which are taken small
  against `a_⋆` are thresholds of the couplings, chosen after it). -/
  δ_le : ∀ n ≤ S.k, 𝔇.δ n ≤ 2 * (𝔇.op n).aStar
  /-- `δ̄_n < a^v_1`, with `a^v_1` the constant of regular data in `thm:minimiser` (Core
  `sec:constants`: `a^v_1` is chosen before `γ`, and `δ̄_n → 0` as `γ → 0`).  The conditions of a
  step bound `ε_{n+1}` against `a^v_1`, but not `δ̄_n`. -/
  δ_lt : ∀ n ≤ S.k, 𝔇.δ n < 𝔇.c.a₁v

namespace IsTestedOperationNumbers

variable {S 𝔇} (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
  (hop : S.IsOperationNumbers 𝔇) {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x)

include h hR hop hx

/-- **`lem:operation-tests` holds along every history** (Core), for run data of a tube with the
numbers `IsTestedOperationNumbers`: at every label and small and old component `X`, at the data at
which the tests of `OperationTestsHold` do not vanish, the configurations of the box and of the
stages are defined and the other tests equal one (`OperationFactorsEqOne`). -/
theorem operationFactorsEqOne {n : ℕ} {ℓ : Label S.cubeSystem n}
    {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) {R : SignedPerm (Fin 4)}
    {V : Data G S.cubeSystem.toScales}
    {B : ℓ.StageCoordinates (𝔇.op n).toOperationParams X 𝔇.c.hG}
    {A' : (j : ℕ) → Fin 4 × Site (S.cubeSystem.cellNum j) → LieSpace 𝔇.c.hG}
    (hV : hX.OperationTestsHold 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s V B
      fun j μ y ↦ val (A' j (μ, y))) :
    hX.OperationFactorsEqOne 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
      (PC.admissibleConstants.cascadeThreshold L S.ref) R 𝔇.s V A' := by
  obtain ⟨b, hs, -, hb⟩ := h.exists_boxConstants
  obtain ⟨γ₀, hγ, H⟩ := (hb n ℓ.ord_le).exists_isOperationTestsConstants
  obtain ⟨_, -, hc⟩ := hop.exists_isStageConstant
  have hnum := hc x hx n ℓ.ord_le
  have hβ := hop.hasCoreNumbers.op_β_eq n
  rw [hs] at hV ⊢
  exact H (S.parameterSystem x) S.ref (S.isAdmissible_parameterSystem hx) rfl
    ((S.tube.ref_le_gamma _).trans hγ) 𝔇.hL _ hnum.minimiserSetting hnum.usesMeanTransports n ℓ
    (𝔇.op n) X hX
    (hR.hasSystemNumbers_stageNumbers x n) hβ
    (hβ ▸ hR.κs_eq.symm.trans_le h.κs_le) rfl (hR.depth_eq _) (fun i _ ↦ congrFun (hR.δ'_eq _) i)
    R V B A' hV

/-- **The background of the box exists where the tests of the box do not vanish** (Core,
`prop:box-background`(i)), along every history, for run data of a tube with the numbers
`IsTestedOperationNumbers`: for numbers `b` of the box which give `s` and `M₀`, with the bounds
`5 B₈ M⁶ ε_n`, `C₁₄ M⁷ ε_n` and `5 B₃ B₈ M⁶ ε_n` of the proposition. -/
theorem exists_boxBackgroundProperty :
    ∃ b : 𝔇.BoxConstants, 𝔇.s = b.smallness S.cubeSystem.M ∧
      (∀ j, (𝔇.op j).M₀ = b.cutoffScale N S.cubeSystem.M) ∧
      ∀ {n : ℕ} {ℓ : Label S.cubeSystem n} {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
        {V : GField G (S.cubeSystem.cellNum n)}, ℓ.IsSmallOld (𝔇.op n).toOperationParams X →
        ℓ.IsBoxTested (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V →
        𝔇.c.cubeTest.BoxBackgroundProperty 𝔇.c.𝔱 n ℓ.ord_le
          ((S.cubeSystem.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox (𝔇.op n).toOperationParams X) 𝔇.s V
          (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε n)
          (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7 * (S.parameterSystem x).ε n)
          (5 * 𝔇.c.minimiser.B₃ * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 *
            (S.parameterSystem x).ε n) := by
  obtain ⟨b, hs, hM₀, hb⟩ := h.exists_boxConstants
  refine ⟨b, hs, hM₀, fun {n ℓ X V} hX hV ↦ ?_⟩
  obtain ⟨_, -, hc⟩ := hop.exists_isStageConstant
  have hnum := hc x hx n ℓ.ord_le
  rw [hs]
  exact Label.DenominatorHyp.boxBackgroundProperty_of_isBoxSmall (S := S.parameterSystem x)
    (a := PC.admissibleConstants) (γ₀ := PC.γ) (ĝ := S.ref)
    { hV with
      isAdmissible := S.isAdmissible_parameterSystem hx
      ref_le := S.tube.ref_le_gamma _
      κs_le := hR.κs_eq.symm.trans_le hnum.κs_le
      minimiserSetting := hnum.minimiserSetting
      κs_eq := hR.κs_eq
      g_eq := rfl
      ε_eq := hR.ε_eq n
      isSmallOld := hX } b.isBoxGeneralConstants ((hb n ℓ.ord_le).isBoxSmall hR x)

end IsTestedOperationNumbers

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} {rG : ℝ} {K : MinimiserConstants G rG L} {hrG : G.IsLogRadius rG}
  {hG : G.LieInput} {eMc : ℕ}

/-- **The cascade thresholds lie inside the domain of the minimiser for small couplings**
(Core `eq:cascade-factor`, `sec:constants`). This includes the last order, where no
further step is assumed. -/
theorem eventually_δ_lt_a₁v (C : PreCouplingConstants L) (K : MinimiserConstants G rG L) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
      S.IsRunData 𝔇 → ∀ {eMc O}, 𝔇.HasPreCouplingNumbers K eMc O →
        ∀ n, 𝔇.δ n < 𝔇.c.a₁v := by
  refine (C.eventually_cascadeThreshold_ref (gt_mem_nhds K.a₁v_pos)).mono ?_
  intro γ hγ S ht 𝔇 hR eMc O hnum n
  rw [hR.δ_eq, DensityConstants.a₁v, hnum.a₁v_eq]
  exact ht n

open ParameterConstants.TubeSetting in
/-- **The sharp tests of the operation equal one for all small `γ`** (Core `sec:constants`,
`lem:operation-tests`, `lem:last-tests-conditions`; [WL] `app:constants`): for numbers `K` of
`thm:minimiser`, a block size `M_c` and numbers `b` of the box with which `lem:operation-tests` has
thresholds (`MinimiserConstants.HasOperationTestsThresholds`, which holds for `K` beyond some
thresholds and every large `M_c`) there are `a₁ > 0` and a block size `Mmin` such that for all
constants `C` chosen before `γ` with `M ≥ Mmin`, `p₀ ≥ 0` and `κ_s ≤ ¼ β`, and every
`a_⋆ ∈ (0, a₁]`, the run data with these numbers have the conditions `IsTestedOperationNumbers` for
all small `γ`, at every tube setting.  The number `a_⋆` is chosen before `γ`. -/
theorem exists_eventually_isTestedOperationNumbers (b : K.BoxConstants hrG hG eMc)
    (hK : K.HasOperationTestsThresholds hrG hG eMc b.c₉) :
    ∃ a₁ > 0, ∃ Mmin : ℕ, ∀ C : PreCouplingConstants L, Mmin ≤ L ^ C.m → 0 ≤ C.p₀ →
      C.κs ≤ wlCascadeBeta / 4 → ∀ (O : OldTestsConstants) {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
          S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
            𝔇.c.HasOperationNumbers (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar →
              𝔇.s = b.smallness ((L ^ C.m : ℕ) : ℝ) → S.IsTestedOperationNumbers 𝔇 := by
  obtain ⟨a₁, ha₁, hM⟩ := hK
  obtain ⟨Mmin, hM⟩ := eventually_atTop.1 hM
  refine ⟨a₁, ha₁, Mmin, fun C hCM hp hκ O aStar ha ha' ↦ ?_⟩
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  -- `lem:operation-tests` for the constants at one `γ₁`, which serves for the smaller ones
  obtain ⟨γ₀, hγ₀, hO⟩ := hM _ hCM aStar ha ha'
    (C.toParameterConstants γ₁ hγ₁).admissibleConstants hp wlCascadeBeta wlCascadeBeta_pos
  have hbox := eventually_const_mul_le_nhds_zero (((L ^ C.m : ℕ) : ℝ) ^ 16) b.c₁₀_pos
  filter_upwards [C.eventually_cascadeThreshold_ref
      (eventually_le_nhds (by positivity : 0 < 2 * aStar)), C.eventually_δ_lt_a₁v K,
    ((eventually_le_R 7).and
      (eventually_couplingThreshold_ref C.A₀ C.p₀ hbox)).atConstants C,
    C.eventually_mul_R_mul_couplingThreshold_ref C.p₀ (a := ((L ^ C.m : ℕ) : ℝ) ^ 5)
      (by positivity) C.A₀_pos.le b.c₁₀_pos,
    C.eventually_le_cascadeFactor (5 * b.B₈ * ((L ^ C.m : ℕ) : ℝ) ^ 6 +
      4 * (1 + C.κs) * b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)),
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hγ₀ hγ₁.γ_pos))]
    with γ hδ hδ' hbounds hbox₂ hroom hγle hγ S 𝔇 hR hnum hop hs
  obtain ⟨hR₇, hbox₁⟩ := hbounds hγ S
  -- the numbers of the box, read at the numbers of the run data
  obtain ⟨b', h₁, h₂, h₃, h₄, h₅⟩ : ∃ b' : 𝔇.BoxConstants, b'.c₉ = b.c₉ ∧ b'.B₈ = b.B₈ ∧
      b'.c₁₀ = b.c₁₀ ∧ b'.smallness = b.smallness ∧ b'.cutoffScale = b.cutoffScale :=
    hnum.transport (p := fun _ hr K' eMc _ ↦ ∃ b' : K'.BoxConstants hr hG eMc, b'.c₉ = b.c₉ ∧
      b'.B₈ = b.B₈ ∧ b'.c₁₀ = b.c₁₀ ∧ b'.smallness = b.smallness ∧ b'.cutoffScale = b.cutoffScale)
      ⟨b, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { κs_le := hR.κs_eq.trans_le hκ
      exists_boxConstants := ⟨b', h₄ ▸ hs, fun j ↦ h₅ ▸ (hop j).1, fun n _ ↦
        { exists_isOperationTestsConstants := by
            refine ⟨γ₀, hγle.trans (min_le_left _ _), ?_⟩
            rw [(hop n).2, h₁]
            exact hnum.transport (p := fun _ hr K' eMc _ ↦ K'.IsOperationTestsConstants hr _ eMc
              b.c₉ aStar _ wlCascadeBeta _ γ₀)
              (hO.withGamma hγ.γ_pos (hγle.trans (min_le_right _ _)))
          seven_le_R := by exact_mod_cast hR₇ n
          box_smallness_one := by
            rw [hR.toReal_ε, h₃]
            exact hbox₁ n
          box_smallness_two := by
            rw [hR.toReal_ε, h₃]
            exact hbox₂ hγ S n
          relic_data_room := by
            rw [show 𝔇.c.κs = C.κs from hR.κs_eq, (hop n).1, h₂]
            exact hroom hγ S n }⟩
      δ_le := fun n _ ↦ by
        rw [hR.δ_eq, (hop n).2]
        exact hδ hγ S n
      δ_lt := fun n _ ↦ hδ' hγ S 𝔇 hR hnum n }

end PreCouplingConstants

end CoreLean.WilsonLoop
