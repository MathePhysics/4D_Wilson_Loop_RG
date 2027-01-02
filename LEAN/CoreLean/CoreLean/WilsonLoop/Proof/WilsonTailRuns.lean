module

public import CoreLean.WilsonLoop.Core.WilsonTailTerm
public import CoreLean.WilsonLoop.Proof.BodyCentreNumbers
public import CoreLean.WilsonLoop.Proof.ChainBackgroundPlaquettes
public import CoreLean.WilsonLoop.Proof.HistoryDensityIsDensity
public import CoreLean.WilsonLoop.Proof.OperationTestNumbers
public import CoreLean.WilsonLoop.Proof.WilsonPartRuns

/-!
# The hypotheses of the Wilson tail along the runs

The hypotheses of `lem:wilson-tail` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) hold at the
new background of the terms on which an operation of a run acts, for small couplings: this is
`lem:component-hypotheses`(ii) there.  The numbers are chosen in the order of `sec:constants`, and
no condition on the numbers or on the fields is left but the setting of the run and that the
integrand of the term does not vanish.

## Main definitions

* `ParameterConstants.TubeSetting.HasWilsonTailTerms`: the hypotheses hold at the terms of a run.
* `MinimiserConstants.BoxConstants.HasWilsonTailRuns`: for small couplings there are run data of the
  construction of [WL] with them.
* `MinimiserConstants.BoxConstants.IsWilsonTailThreshold`: a bound of the block size `M` for these
  runs.

## Main statements

* `ParameterConstants.TubeSetting.layerPlaquettesLE_of_isTestedOperationField`: the bounds of the
  plaquettes of the new background at the tested fields after an operation.
* `ParameterConstants.TubeSetting.exists_hasWilsonTailTerms`: at given numbers.
* `PreCouplingConstants.exists_eventually_hasWilsonTailTerms`: for small `a_⋆`, large `M` and then
  small `γ`.
* `ZeroCouplingSetting.exists_eventually_isWilsonTailThreshold`: at the settings of the
  construction there is such a bound, which depends on the numbers of `thm:minimiser`, `M_c` and the
  numbers of the box only.
* `ZeroCouplingSetting.eventually_exists_hasWilsonTailRuns`: all the choices of the constants
  can be made together, with the block size of the setting.
* `ParameterConstants.TubeSetting.HasWilsonPartTerms.exists_hasWilsonTailAtComponents`, `…_smul`:
  with `lem:wilson-part`, in one statement which gives the centres, at the tested fields after an
  operation, and at the fields of the new term.

## Implementation notes

**The numbers.**  The bound of the plaquettes of `prop:history-regular`(ii) is `K_b ε̄_j`, and the
instance needs `L² K_b ε̄_j ≤ a_⋆`; the plaquettes of the background of a box are at most a multiple
of `ε_n`, which has to be at most `2a_⋆`.  Both hold for small `γ`, which is chosen after `a_⋆`.
The bound of the block size `M` is chosen before `a_⋆`
(`MinimiserConstants.HasOperationTestsThresholds`).

**The block size.**  The construction takes the block size `M = L^e` of the setting `P`, so a bound
of `M` must not depend on `P` otherwise than through the numbers which are chosen before `e`.  It is
chosen once for all settings with the same log radius and numbers of `thm:minimiser`, as
`RunFamily.IsWLRun` reads only these (`ParameterConstants.RunFamily.isWLRun_congr`).

## References

* Core, `lem:wilson-tail`, `lem:component-hypotheses`(ii), `lem:wilson-part`, `lem:operation-tests`,
  `prop:history-regular`(ii), `eq:a-star`, `sec:constants`.
* [WL] `def:construction`, `app:constants`.
-/

@[expose] public section

open Filter Finset

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L}

/-- **The hypotheses of `lem:wilson-tail` along a run** (Core, `lem:component-hypotheses`(ii)): at
every history `x` of the tube and every order `n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`,
every choice `ρ` of small and old components, all isometries `R` of the boxes and every field at
which the integrand of `τ_{t,𝒳}` does not vanish, and for all centres `z`, transformations `v` into
the gauge of the boxes and reference data `W₀` with which `prop:chain-regular` holds there, the
hypotheses hold at the new background (`Label.RChoice.IsWilsonTailTerm`).  There are such `z`, `v`
and `W₀`, with a centre of the body and the values of the configurations, by `HasWilsonPartTerms`.
The constants are those of `HasChainRegularTerms`. -/
def HasWilsonTailTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (B₃ Cϑ Cp Cα C₀ : ℝ) : Prop :=
  ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} (hn : n < S.k),
    ∀ t ∈ Set.range (S.historyFresh 𝔇 β x hn).term,
    ∀ {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
      {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
      {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field},
    (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
      𝔇.s T ρ.treated).integrand y ≠ 0 →
    ∀ {z : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
        BoxPairCentre S.cubeSystem (n + 1) G} {v : Site S.cubeSystem.size → G.carrier}
      {W₀ : Data G S.cubeSystem.toScales},
    Label.RChoice.IsChainRegularTerm (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
      R 𝔇.s hρ 𝔇.hL B₃ (Cϑ * (S.parameterSystem x).ε (n + 1))
      (Cp * (S.parameterSystem x).ε (n + 1)) (Cα * (S.parameterSystem x).ε (n + 1))
      (B₃ * (Cp * (S.parameterSystem x).ε (n + 1)))
      (2 * (𝔇.op (n + 1)).aStar) z (t.toBlock y) (t.data y) 𝔇.c.minimiser Kd
      (C₀ * (𝔇.op (n + 1)).aStar) (C₀ * (𝔇.op (n + 1)).aStar) (fun _ ↦ t.outerVariables y) v W₀ →
    Label.RChoice.IsWilsonTailTerm 𝔇.c hρ 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
      𝔇.s z (t.toBlock y) (t.data y) Kd 𝔇.c.minimiser.B₃ v W₀

/-- **The plaquettes of the new background at the tested fields after an operation** (Core,
`eq:layer-plaquettes-all`, as used in `lem:component-hypotheses`(ii)):
`layerPlaquettesLE_of_chainNewMember_fresh` where the test function of the new label does not vanish
by the tests of the term (`CoreTerm.labelTest_newData_ne_zero`), so that no condition is left on the
field `V_n` but that it is a tested field after the operation. -/
theorem layerPlaquettesLE_of_isTestedOperationField {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G} {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hP : S.HasPlaquetteHistories 𝔇 Hc) {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t : CoreTerm S.cubeSystem G (n + 1)} (ht : t ∈ Set.range (S.historyFresh 𝔇 β x hn).term)
    {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
    {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field}
    (hy : (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s T ρ.treated).integrand y ≠ 0)
    {Vn : GField G (S.cubeSystem.cellNum (n + 1))}
    (hVn : ρ.IsTestedOperationField 𝔇.c (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R s
      (t.data y) Vn) {U : GField G S.cubeSystem.size}
    (hU : SupportField.restrict (t.label.chainNewSupport ρ.treated) U =
      ρ.chainNewMember (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL hρ
        (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hr (t.data y)) Vn) :
    (t.label.rLabel ρ (S.cubeSystem.lt_L_mul_R_of_le_L 𝔇.hL (n + 1))).LayerPlaquettesLE U fun j ↦
      Hc.Kb 𝔇.c.minimiser.B₃ *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
  have hy' := hy
  rw [CoreTerm.integrand_rDecompositionTerm] at hy'
  obtain ⟨i, rfl⟩ := ht
  exact layerPlaquettesLE_of_chainNewMember_fresh hR hop hP hx hn hnum ⟨i, rfl⟩ hy hρ
    hVn.eqOffTreatedBoxes hVn.operationTestsPass (CoreTerm.labelTest_newData_ne_zero hρ
      (𝔇.hasAveragedData_term_fresh (f := S.historyForm 𝔇 β x n hn.le) (hk := hn)
        (S.hasAveragedData_historyDensity 𝔇 β x n hn.le) (historyCoeff β x n) i)
      (S.hasHistorySupport_fresh_historyDensity 𝔇 β x hR hop hx hn hnum i)
      ((Density.hasBoxTests_term_stepOpt _ _ i).mulFactor _) (left_ne_zero_of_mul hy')
      hVn.eqOffTreatedBoxes hVn.componentTest_ne_zero _) hU

/-- **The hypotheses of `lem:wilson-tail` along the runs, at given numbers** (Core,
`lem:component-hypotheses`(ii)): there is `c₀ > 0`, depending on `G`, `r_G` and `L`, with the
following property.  Let run data have the numbers of the chain with a factor `C₁`
(`HasChainNumbers`), the bound `C₁a_⋆` of the third link (`HasThirdLinkBounds`), where
`2B₃ ≤ C₀ ≤ C₁`, and the hypotheses of `prop:history-regular`(ii) with the numbers `Hc`
(`HasPlaquetteHistories`), and let `lem:operation-tests` hold for their numbers and couplings.  Let
the smallness of the box measures be `s = c₉M^{-10}` (`prop:free-data`), let `κ_s ≤ ¼β` (the Core's
condition of `prop:preparatory-tests`), and let `L² K_b ε̄_j ≤ a_⋆` and `Cp ε_n ≤ 2a_⋆` at every
order.  Then the hypotheses of the lemma hold at the terms of the run.

The test function `χ_n(Ω'_n)` of the new label does not vanish at the new data by the tests of the
term (`CoreTerm.labelTest_newData_ne_zero`). -/
theorem exists_hasWilsonTailTerms {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {PC : ParameterConstants L} {S : PC.TubeSetting}
      {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {Hc : HistoryPlaquetteConstants} {A c a B₃ Cϑ Cp Cα C₀ C₁ c₉ γ₀ : ℝ}, 𝔇.c.r = r →
      S.IsRunData 𝔇 → S.IsOperationNumbers 𝔇 →
      (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
        𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      S.HasPlaquetteHistories 𝔇 Hc → S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
      2 * 𝔇.c.minimiser.B₃ ≤ C₀ → C₀ ≤ C₁ →
      S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
      𝔇.s = c₉ * (S.cubeSystem.M : ℝ)⁻¹ ^ 10 → PC.κs ≤ wlCascadeBeta / 4 → PC.γ ≤ γ₀ →
      (∀ n ≤ S.k, 𝔇.c.minimiser.IsOperationTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c₉ (𝔇.op n).aStar
        PC.admissibleConstants wlCascadeBeta S.cubeSystem.M γ₀) →
      (∀ n ≤ S.k, ∀ j ≤ n, (L : ℝ) ^ 2 * (Hc.Kb 𝔇.c.minimiser.B₃ *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j) ≤ (𝔇.op n).aStar) →
      (∀ n ≤ S.k, Cp * couplingThreshold PC.A₀ PC.p₀ (S.ref n) ≤ 2 * (𝔇.op n).aStar) →
      S.HasWilsonTailTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ := by
  obtain ⟨c₀, hc₀, H⟩ := Label.RChoice.IsChainRegularTerm.exists_isWilsonTailAt (G := G) hr L
  refine ⟨c₀, hc₀, ?_⟩
  intro PC S 𝔇 Kd Kc Hc A c a B₃ Cϑ Cp Cα C₀ C₁ c₉ γ₀ hr' hR hop hstep hP hN hC₀ hC₁ hthird hs hκ
    hγ hO hρ₀ hCp β x hx n hn t ht ρ hρ R T y hy z v W₀ h Vn hVn X hX U hU ε ε' 𝒵 H𝒵 f H₁ H₂ H₃ HW
  have hstep' := fun j (hj : j ≤ n) ↦ hstep x hx j (hj.trans_lt hn)
  obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
  have hL : (0 : ℝ) < L := by exact_mod_cast 𝔇.c.minimiser.L_pos
  have ha := (𝔇.op (n + 1)).aStar_pos
  have hB₃ := 𝔇.c.minimiser.one_le_B₃
  have hle := mul_le_mul_of_nonneg_right hC₁ ha.le
  have hnum := hN.isStageNumbers x hx (n + 1) hn
  have hy' := hy
  rw [CoreTerm.integrand_rDecompositionTerm] at hy'
  have ht₀ := left_ne_zero_of_mul hy'
  -- the properties of the term before the operation
  obtain ⟨i, rfl⟩ := ht
  have hbox : ((S.historyFresh 𝔇 β x hn).term i).HasBoxTests 𝔇.c
      (𝔇.op (n + 1)).toOperationParams := (Density.hasBoxTests_term_stepOpt _ _ i).mulFactor _
  have havg : ((S.historyFresh 𝔇 β x hn).term i).HasAveragedData 𝔇.c.cubeTest.hr :=
    𝔇.hasAveragedData_term_fresh (f := S.historyForm 𝔇 β x n hn.le) (hk := hn)
      (S.hasAveragedData_historyDensity 𝔇 β x n hn.le) (historyCoeff β x n) i
  have hε : 2 * (𝔇.op (n + 1)).aStar ≤ C₀ * (𝔇.op (n + 1)).aStar :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hsmall := (hN.isChainDataNumbers (n + 1) hn hle hle le_rfl).isSmall
  refine H rfl hr' (by positivity) hε
    (by rw [← mul_assoc, mul_comm _ (2 : ℝ)]; exact mul_le_mul_of_nonneg_right hC₀ ha.le) h
    (hthird β x hx hn _ ⟨i, rfl⟩ hρ hy h) hPN.toIsChainNumbers hnum.toIsStageSetting hsmall
    hVn.toIsOperationField hX hU H𝒵 (fun hW ↦ ?_) (ρ₀ := (𝔇.op (n + 1)).aStar / (L : ℝ) ^ 2)
    (by positivity) (fun j hj ↦ ?_)
    (layerPlaquettesLE_backgroundField_fresh hR hop hP hx hn hstep' ⟨i, rfl⟩ hy)
    (layerPlaquettesLE_of_isTestedOperationField hR hop hP hx hn hstep' ⟨i, rfl⟩ hρ hy hVn hU)
    ?_ (hCp _ hn) (hε.trans (h.chainHyp hsmall hVn.toIsOperationField).ε₁_le_a₁v) HW
  · -- the data of the label are regular with `2a_⋆`, by `lem:operation-tests`
    refine (hO (n + 1) hn).isRegularData_labelSeqOn (S := S.parameterSystem x) (ĝ := S.ref)
      (S.isAdmissible_parameterSystem hx) rfl ((S.tube.ref_le_gamma _).trans hγ)
      ((hR.isSystemConstants x).hasSystemNumbers hn) (hop.hasCoreNumbers.op_β_eq _) ?_ rfl
      (hR.depth_eq _) (fun i _ ↦ congrFun (hR.δ'_eq _) i) hPN.isStageFieldConstant hnum
      (hs ▸ h.isGaugeOfBoxes) hX ?_ ?_ hW
    · exact hκ.trans_eq (by rw [hop.hasCoreNumbers.op_β_eq])
    · exact hs ▸ CoreTerm.operationGaugeProduct_ne_zero_of_operationGaugeFactor_ne_zero (hρ X hX)
        (CoreTerm.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero _ _ 𝔇.hL _ hX
          (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hy')))
    · exact ne_of_eq_of_ne (congrArg _ ((congrFun ((havg.hasAveragedData y).stageData_eq
        (𝔇.op (n + 1)).toOperationParams X _) _).trans (havg.data_self y)))
        (hbox.testProduct_ne_zero ht₀ (hρ X hX))
  · rw [le_div_iff₀' (by positivity)]
    exact hρ₀ _ hn j hj
  · exact (mul_div_cancel₀ _ (pow_pos hL 2).ne').le

/-! ### The two lemmas in one statement -/

section Combined

variable {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers}
  {Kc : CriticalExpansionNumbers} {B₃ Cϑ Cp Cα C₀ : ℝ} {α₁ : ℕ → ℝ}

/-- **The Wilson part and the hypotheses of its tail along a run** (Core,
`lem:component-hypotheses`(ii), `lem:wilson-part`): at a run with `HasWilsonPartTerms` and
`HasWilsonTailTerms`, at every history of the tube, for every term `t` on which an operation acts
and every field `y` at which the integrand of `τ_{t,𝒳}` does not vanish, there are centres `z` of
the boxes, a transformation `v` into their gauge and reference data `W₀`, such that at every field
`V_n` after the operation at which its tests pass and in every treated component there is a centre
of the body, at which the configurations have their values and the hypotheses of `lem:wilson-tail`
hold, for the forms of `prop:chain-real` (`Label.RChoice.HasWilsonTailAtComponents`). -/
theorem HasWilsonPartTerms.exists_hasWilsonTailAtComponents
    (H : S.HasWilsonPartTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁)
    (H' : S.HasWilsonTailTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀) (β : ℕ → (ℕ → ℝ) → ℝ) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    {t : CoreTerm S.cubeSystem G (n + 1)} (ht : t ∈ Set.range (S.historyFresh 𝔇 β x hn).term)
    {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
    {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
    {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field}
    (hy : (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s T ρ.treated).integrand y ≠ 0) :
    ∃ (z : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
        BoxPairCentre S.cubeSystem (n + 1) G) (v : Site S.cubeSystem.size → G.carrier)
      (W₀ : Data G S.cubeSystem.toScales) (ε ε' : ℝ),
      Kd.Cd' * ε ≤ 𝔇.c.minimiser.a₁v ∧ Kd.Cd' * ε' ≤ 𝔇.c.minimiser.a₁v ∧
      ∀ Vn, ρ.IsTestedOperationField 𝔇.c (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s
        (t.data y) Vn →
      Label.RChoice.HasWilsonTailAtComponents hρ 𝔇.hL
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) Kd
        Kc 𝔇.c.minimiser.B₃ (C₀ * (𝔇.op (n + 1)).aStar)
        (α₁ (n + 1)) ε ε' v W₀ Vn := by
  obtain ⟨z, v, W₀, h, ε, ε', hε, hε', -, hpart⟩ := H β x hx hn t ht hρ hy
  exact ⟨z, v, W₀, ε, ε', hε, hε', fun Vn hVn ↦
    Label.RChoice.IsWilsonPartTerm.hasWilsonTailAtComponents (hpart 0)
      (H' β x hx hn t ht hρ hy h) hVn⟩

/-- **The Wilson part and the hypotheses of its tail at the fields of the new term** (Core,
`lem:component-hypotheses`(ii): "the restriction of the new background to `Y` at fields at which the
factors `Π^Θ_X` do not vanish"; `eq:r-term`).  Let `y` be a field of the term which the operation
makes of `t`, and `b` coordinates of the integrals over the components of the first class, at which
the integrand of `t`, the factors of the operation and the densities do not vanish.  Then the
conclusion of `HasWilsonPartTerms.exists_hasWilsonTailAtComponents` holds for the data of the old
field at `y` and `b` and for the field `u • V_n`, where `V_n` is the block field of `y` and `u` the
transformation into the gauges of the boxes of the first class
(`DensityTerm.ComponentForm.ROperationData.isTestedOperationField_smul`). -/
theorem HasWilsonPartTerms.exists_hasWilsonTailAtComponents_smul
    (H : S.HasWilsonPartTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁)
    (H' : S.HasWilsonTailTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀) (β : ℕ → (ℕ → ℝ) → ℝ) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    {t : CoreTerm S.cubeSystem G (n + 1)} (ht : t ∈ Set.range (S.historyFresh 𝔇 β x hn).term)
    {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
    {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
    {f : t.ComponentForm} {D : f.ROperationData (𝔇.op (n + 1))}
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    {y : f.RSpace (𝔇.op (n + 1)) 𝔇.hL ρ} {b : D.RCoord ρ}
    (ht₀ : t.integrand (D.oldPoint y b) ≠ 0)
    (hy : D.rFactor 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s y b ≠ 0)
    (hb : D.density (D.rBlock y) b ≠ 0) :
    ∃ (z : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
        BoxPairCentre S.cubeSystem (n + 1) G) (v : Site S.cubeSystem.size → G.carrier)
      (W₀ : Data G S.cubeSystem.toScales) (ε ε' : ℝ),
      Kd.Cd' * ε ≤ 𝔇.c.minimiser.a₁v ∧ Kd.Cd' * ε' ≤ 𝔇.c.minimiser.a₁v ∧
      Label.RChoice.HasWilsonTailAtComponents hρ 𝔇.hL
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock (D.oldPoint y b))
        (t.data (D.oldPoint y b)) Kd Kc 𝔇.c.minimiser.B₃
        (C₀ * (𝔇.op (n + 1)).aStar) (α₁ (n + 1)) ε ε' v W₀
        (ρ.firstBoxGauge (𝔇.op (n + 1)) R (D.rBlock y) • D.rBlock y) := by
  have hint : (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s ρ.treatable ρ.treated).integrand
        (D.oldPoint y b) ≠ 0 := by
    rw [CoreTerm.integrand_rDecompositionTerm]
    exact mul_ne_zero ht₀ (Complex.ofReal_ne_zero.2 (right_ne_zero_of_mul hy))
  obtain ⟨z, v, W₀, ε, ε', hε, hε', h⟩ := H.exists_hasWilsonTailAtComponents H' β hx hn ht hρ hint
  refine ⟨z, v, W₀, ε, ε', hε, hε', h _ ?_⟩
  obtain ⟨i, rfl⟩ := ht
  exact DensityTerm.ComponentForm.ROperationData.isTestedOperationField_smul rfl hρ hD
    (𝔇.hasAveragedData_term_fresh (f := S.historyForm 𝔇 β x n hn.le) (hk := hn)
      (S.hasAveragedData_historyDensity 𝔇 β x n hn.le) (historyCoeff β x n) i) hy hb

end Combined

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

open ParameterConstants.TubeSetting

/-- **The hypotheses of `lem:wilson-tail` along the runs for small couplings** (Core,
`lem:component-hypotheses`(ii), `eq:a-star`, `sec:constants`): there is `c₀ > 0`, depending on `G`,
`r_G` and `L`, with the following property.  Let `K` be numbers of `thm:minimiser`, `M_c = L^{eMc}`
and `b` numbers of the box at which there are numbers with which `lem:operation-tests` holds
(`HasOperationTestsThresholds`).  There are `a₁ > 0` and a bound `Mmin` of the block size `M`, such
that for constants `C` chosen before `γ` with `M ≥ Mmin`, `p₀ ≥ 0` and `κ_s ≤ ¼β`, every
`a_⋆ ∈ (0, a₁]` and all other numbers, for all small `γ` the hypotheses hold at the terms of the
runs with these numbers which have those of `exists_hasWilsonTailTerms` on the chain, on the third
link and on `prop:history-regular`(ii). -/
theorem exists_eventually_hasWilsonTailTerms {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} (b : K.BoxConstants hr hG eMc),
      K.HasOperationTestsThresholds hr hG eMc b.c₉ →
      ∃ a₁ > 0, ∃ Mmin : ℕ, ∀ (C : PreCouplingConstants L), Mmin ≤ L ^ C.m → 0 ≤ C.p₀ →
        C.κs ≤ wlCascadeBeta / 4 → ∀ (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
        (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
        (M₀ A c a Cϑ Cp Cα C₁ : ℝ) {C₀ : ℝ}, 2 * K.B₃ ≤ C₀ → C₀ ≤ C₁ →
        ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
          C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
            S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O → 𝔇.c.HasOperationNumbers M₀ aStar →
            S.IsOperationNumbers 𝔇 → (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
              𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
            S.HasPlaquetteHistories 𝔇 Hc → 𝔇.s = b.smallness S.cubeSystem.M →
            S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
            S.HasThirdLinkBounds 𝔇 Kd K.B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
              S.HasWilsonTailTerms 𝔇 Kd K.B₃ Cϑ Cp Cα C₀ := by
  obtain ⟨c₀, hc₀, H⟩ := exists_hasWilsonTailTerms (G := G) hr L
  refine ⟨c₀, hc₀, fun {K eMc} b ⟨a₁, ha₁, hM⟩ ↦ ?_⟩
  obtain ⟨Mmin, hM⟩ := eventually_atTop.1 hM
  refine ⟨a₁, ha₁, Mmin, ?_⟩
  intro C hCM hp hκ O Hc Kd Kc M₀ A c a Cϑ Cp Cα C₁ C₀ hC₀ hC₁ aStar ha ha'
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  -- `lem:operation-tests` for the constants at one `γ₁`, which serves for the smaller ones
  obtain ⟨γ₀, hγ₀, hO⟩ := hM _ hCM aStar ha ha'
    (C.toParameterConstants γ₁ hγ₁).admissibleConstants hp wlCascadeBeta wlCascadeBeta_pos
  have hbg : ∀ᶠ e in 𝓝 (0 : ℝ), (L : ℝ) ^ 2 * (Hc.Kb K.B₃ * e) ≤ aStar :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const ha
  have hbox : ∀ᶠ e in 𝓝 (0 : ℝ), Cp * e ≤ 2 * aStar :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const (by positivity)
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref hbg,
    (eventually_couplingThreshold_ref C.A₀ C.p₀ hbox).atConstants C,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hγ₀ hγ₁.γ_pos))]
    with γ hbg hbox hγle hγ S 𝔇 hR hnum hopn hop hstep hP hs hN hthird
  have hB₃ : 𝔇.c.minimiser.B₃ = K.B₃ :=
    hnum.transport (p := fun _ _ K' _ _ ↦ K'.B₃ = K.B₃) (hr := hr) rfl
  refine H hnum.r_eq hR hop hstep hP hN (hB₃ ▸ hC₀) hC₁ hthird hs hκ
    (hγle.trans (min_le_left _ _)) (fun n _ ↦ ?_) (fun n _ j _ ↦ ?_) fun n _ ↦ ?_
  · rw [(hopn n).2]
    exact hnum.transport (p := fun _ hr K' eMc _ ↦ K'.IsOperationTestsConstants hr _ eMc b.c₉ aStar
      _ wlCascadeBeta _ γ₀) (hO.withGamma hγ.γ_pos (hγle.trans (min_le_right _ _)))
  · rw [(hopn n).2, hB₃]
    exact hbg hγ S j
  · rw [(hopn n).2]
    exact hbox hγ S n

end PreCouplingConstants

/-- **Being run data of the construction depends on the setting only through the log radius and the
numbers of `thm:minimiser`** ([WL] `def:construction`): the block size and the separation of the
setting are not read by `RunFamily.IsWLRun`. -/
theorem ParameterConstants.RunFamily.isWLRun_congr {PC : ParameterConstants L}
    {𝔇 : PC.RunFamily G} {P P' : ZeroCouplingSetting G L}
    (h : (⟨P.r, P.K⟩ : Σ r, MinimiserConstants G r L) = ⟨P'.r, P'.K⟩) :
    𝔇.IsWLRun P ↔ 𝔇.IsWLRun P' :=
  ⟨fun H ↦ { H with minimiser_eq := fun S ↦ (H.minimiser_eq S).trans h },
    fun H ↦ { H with minimiser_eq := fun S ↦ (H.minimiser_eq S).trans h.symm }⟩

namespace MinimiserConstants.BoxConstants

variable {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

/-- **For small couplings there are run data of the construction with `lem:wilson-part` and the
hypotheses of `lem:wilson-tail` at their terms** ([WL] `def:construction`; Core,
`lem:component-hypotheses`(ii)), at the numbers `K` of `thm:minimiser`, the block size
`M_c = L^{eMc}`, numbers `b` of the box, constants `C` chosen before `γ`, numbers `O` of
`lem:old-tests`, `Kd`, `Kc`, `C₂₄`, `C₀`, `C₁` of the chain, and `a_⋆`: for all small `γ`, all
constants `T` of the terms and all other numbers `R` of the run there are run data

* of the construction at every setting with the log radius `r` and the numbers `K`
  (`RunFamily.IsWLRun`), with the bounds of `T`;
* with the numbers which are given, `M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` and `s = c₉ M^{-10}`;
* with the numbers `Kd`, `Kc`, `c₀`, `A`, `c`, `a` of the chain for the factor `C₁`
  (`TubeSetting.HasChainNumbers`) and the bound `C₁a_⋆` of the third link
  (`TubeSetting.HasThirdLinkBounds`), from which other properties of the chain at the terms follow;
* at whose terms the two properties hold on the tori which admit the step `k`
  (`TubeSetting.HasWilsonPartTerms`, `TubeSetting.HasWilsonTailTerms`).

There is no hypothesis on the fields but that the integrand of the term `τ_{t,𝒳}` does not
vanish. -/
def HasWilsonTailRuns (b : K.BoxConstants hr hG eMc) (C : PreCouplingConstants L)
    (O : OldTestsConstants) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ A c a C₂₄ C₀ C₁ aStar : ℝ) : Prop :=
  ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
    (R : (C.toParameterConstants γ hγ).TubeSetting → RunNumbers),
    ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G,
      (∀ P : ZeroCouplingSetting G L,
        (⟨P.r, P.K⟩ : Σ r, MinimiserConstants G r L) = ⟨r, K⟩ → 𝔇.IsWLRun P) ∧
      𝔇.HasTermBounds T ∧
      ∀ S, (𝔇.runData S).HasPreCouplingNumbers K eMc O ∧
        (𝔇.runData S).HasRunNumbers (R S) ∧
        (𝔇.runData S).c.HasOperationNumbers (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ∧
        (𝔇.runData S).s = b.smallness ((L ^ C.m : ℕ) : ℝ) ∧
        S.HasChainNumbers (𝔇.runData S) Kd Kc c₀ A c a C₁ ∧
        S.HasThirdLinkBounds (𝔇.runData S) Kd K.B₃
          (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
          (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀ (fun n ↦ C₁ * ((𝔇.runData S).op n).aStar) ∧
        (S.Admits →
          S.HasWilsonPartTerms (𝔇.runData S) Kd Kc K.B₃
            (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
            (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀ (fun n ↦ C₁ * ((𝔇.runData S).op n).aStar) ∧
          S.HasWilsonTailTerms (𝔇.runData S) Kd K.B₃
            (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
            (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀)

/-- **`Mmin` is a bound of the block size `M` for the runs with the Wilson tail** (Core,
`sec:constants`, `eq:a-star`), at numbers `b` of the box, a bound `δ₂` of the rate of
`lem:old-tests`, and constants `c₀` and `A(Kd)` which are asked of the numbers of the chain: there
are

* numbers `Kd` of `thm:background-field` with `C'_d ≥ 15N`, `Kc` of `lem:critical-expansion`,
  `c > 0` and `a` of the chain, for `c₀` and the factor `A(Kd)`, and factors `C₂₄`, `C₀`, `C₁`;
* a bound `a_∘ > 0` of `a_⋆`

with the following property.  Let `Q` be numbers of a step with the rate `Q.O.δ₂ ≤ δ₂`, and let `C`
be constants chosen before `γ` which fit `Q`, with `p₀ > 0`, `κ_s ≤ ¼β` (the Core's condition of
`prop:preparatory-tests`) and `M ≥ Mmin`.  Then for `0 < a_⋆ ≤ a_∘` there are run data as in
`HasWilsonTailRuns` for all small `γ`, with the smallness `s = c₉M^{-10}` of the box measures. -/
def IsWilsonTailThreshold (b : K.BoxConstants hr hG eMc) (c₀ : ℝ) (A : BackgroundFieldNumbers → ℝ)
    (δ₂ : ℝ) (Mmin : ℕ) : Prop :=
  ∃ (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (c a C₂₄ C₀ C₁ : ℝ),
    0 < c ∧ 15 * N ≤ Kd.Cd' ∧ 1 ≤ C₂₄ ∧ 2 * K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ ∃ aCirc > 0,
    ∀ Q, K.IsStepConstants hr hG eMc Q → Q.O.δ₂ ≤ δ₂ →
      ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q → 0 < C.p₀ →
      C.κs ≤ wlCascadeBeta / 4 → Mmin ≤ L ^ C.m → ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
        b.HasWilsonTailRuns C Q.O Kd Kc c₀ (A Kd) c a C₂₄ C₀ C₁ aStar

end MinimiserConstants.BoxConstants

/-- **The numbers of `prop:history-regular`(ii) at the settings of the construction** (Core,
`sec:constants`): there are functions `f` and `δ > 0` of the log radius and of the numbers of
`thm:minimiser`, such that at the settings `P`, for every block size `M_c = L^{eMc}` with `eMc ≥ f`
the numbers exist for the rate `δ` (`MinimiserConstants.HasPlaquetteHistoryNumbers`). -/
theorem ZeroCouplingSetting.exists_eventually_hasPlaquetteHistoryNumbers (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∃ (f : (Σ r, MinimiserConstants G r L) → ℕ) (δ : (Σ r, MinimiserConstants G r L) → ℝ),
      (∀ σ, 0 < δ σ) ∧ ∀ᶠ P in wlRegime G L, ∀ eMc ≥ f ⟨P.r, P.K⟩,
        P.K.HasPlaquetteHistoryNumbers P.isLogRadius G.lieInput_of_compactSpace eMc
          (δ ⟨P.r, P.K⟩) := by
  obtain ⟨δe, hδe, H⟩ := exists_eventually_of_orbitRegime_exists_mem
    (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ) (Q := fun r hr K (δe : ℝ × ℕ) ↦ ∀ eMc ≥ δe.2,
      K.HasPlaquetteHistoryNumbers hr G.lieInput_of_compactSpace eMc δe.1)
    ⟨(1, 0), Set.mk_mem_prod (Set.mem_Ioi.2 one_pos) trivial⟩ fun _ hr ↦
      (PreCouplingConstants.eventually_hasPlaquetteHistories hr G.lieInput_of_compactSpace
        hL).mono fun _ ⟨δ, hδ, hK⟩ ↦
          let ⟨e, he⟩ := eventually_atTop.1 hK
          ⟨(δ, e), Set.mk_mem_prod hδ trivial, he⟩
  exact ⟨fun σ ↦ (δe σ).2, fun σ ↦ (δe σ).1, fun σ ↦ (hδe σ).1, H⟩

/-- **Run data of the construction exist with the hypotheses of `lem:wilson-tail` at their terms**
([WL] `def:construction`, `app:constants`; Core, `lem:component-hypotheses`(ii), `lem:wilson-part`,
`sec:constants`), at the settings `P` of the construction (`wlRegime`), with no other hypothesis on
the numbers than the order in which they are chosen, `κ_s ≤ ¼β` (the Core's condition of
`prop:preparatory-tests`) and `p₀ > 0` (`IsWilsonTailThreshold`); the smallness of the box measures
is `s = c₉M^{-10}`.  There are functions
`f` and `δ > 0` of the log radius and of the numbers of `thm:minimiser`, and a function `Mmin` of
these, of the block size `M_c` and of the numbers `b` of the box, such that for every
`M_c = L^{eMc}` with `eMc ≥ f` there are numbers of the box, and for all of them `Mmin` is a bound
of the block size `M` for these runs, with the rate `δ`.  The runs have numbers of the chain for any
given constants `c₀ > 0` and `A > 0`, functions of the log radius, where `A` can depend on the
numbers of `thm:background-field`.

The run data have room in the stages of the operation (`RunFamily.IsWLRun`), which needs `𝔤 ≠ 0`.

The block size of `P` is not among the arguments of `Mmin`, so it can be chosen beyond `Mmin`
(`ZeroCouplingSetting.eventually_le_blockExp`); `eventually_exists_hasWilsonTailRuns` makes all the
choices together. -/
theorem ZeroCouplingSetting.exists_eventually_isWilsonTailThreshold (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)] (L : ℕ) {c₀ : ℝ → ℝ}
    {A₀ : ℝ → BackgroundFieldNumbers → ℝ} (hc₀ : ∀ r, G.IsLogRadius r → 0 < c₀ r)
    (hA₀ : ∀ r, G.IsLogRadius r → ∀ Kd, 0 < A₀ r Kd) :
    ∃ (f : (Σ r, MinimiserConstants G r L) → ℕ) (δ : (Σ r, MinimiserConstants G r L) → ℝ)
      (Mmin : ∀ (σ : Σ r, MinimiserConstants G r L) (hr : G.IsLogRadius σ.1) (eMc : ℕ),
        σ.2.BoxConstants hr G.lieInput_of_compactSpace eMc → ℕ),
      (∀ σ, 0 < δ σ) ∧ ∀ᶠ P in wlRegime G L, ∀ eMc ≥ f ⟨P.r, P.K⟩,
      Nonempty (P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) ∧
      ∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
        b.IsWilsonTailThreshold (c₀ P.r) (A₀ P.r) (δ ⟨P.r, P.K⟩)
          (Mmin ⟨P.r, P.K⟩ P.isLogRadius eMc b) := by
  classical
  by_cases hL : 28 ≤ L
  swap
  · exact ⟨0, 1, fun _ _ _ _ ↦ 0, fun _ ↦ one_pos, .of_forall fun P ↦ absurd P.twentyEight_le_L hL⟩
  -- the constants of the chain and of the tail, as functions of the log radius
  choose c₁ A hc₁ hA Hrun using fun r : {r // G.IsLogRadius r} ↦
    PreCouplingConstants.exists_eventually_exists_isWLRun_hasWilsonPartTerms (G := G) r.2 L
  choose c₂ hc₂ Htail using fun r : {r // G.IsLogRadius r} ↦
    PreCouplingConstants.exists_eventually_hasWilsonTailTerms r.2 G.lieInput_of_compactSpace L
  obtain ⟨f, hf⟩ := exists_eventually_chainRunConstants G L
    (c₀ := fun r ↦ if hr : G.IsLogRadius r then min (min (c₁ ⟨r, hr⟩) (c₂ ⟨r, hr⟩)) (c₀ r) else 1)
    (A := fun _ ↦ 1)
    (fun r ↦ by split_ifs; exacts [lt_min (lt_min (hc₁ _) (hc₂ _)) (hc₀ r ‹_›), one_pos])
    (fun _ ↦ one_pos) (15 * N)
  -- the rate `δ₂` of `lem:old-tests` for `prop:history-regular`(ii), as a function of `K`
  obtain ⟨fe, δe, hδe, hHc⟩ := exists_eventually_hasPlaquetteHistoryNumbers G hL
  obtain ⟨f', hf'⟩ := exists_eventually_of_orbitRegime fun r hr ↦
    MinimiserConstants.eventually_exists_isOperationTestsConstants (L := L) hr
      G.lieInput_of_compactSpace hL
  obtain ⟨fr, hfr⟩ := exists_eventually_of_orbitRegime fun r hr ↦
    MinimiserConstants.eventually_hasStageRoomThresholds (L := L) hr G.lieInput_of_compactSpace hL
  -- a bound of `M`, chosen for the numbers of `thm:minimiser`, wherever there is one
  choose Mmin hMmin using fun (σ : Σ r, MinimiserConstants G r L) (hr : G.IsLogRadius σ.1)
      (eMc : ℕ) (b : σ.2.BoxConstants hr G.lieInput_of_compactSpace eMc) ↦
    show ∃ m, (∃ m', b.IsWilsonTailThreshold (c₀ σ.1) (A₀ σ.1) (δe σ) m') →
        b.IsWilsonTailThreshold (c₀ σ.1) (A₀ σ.1) (δe σ) m by
      by_cases h : ∃ m', b.IsWilsonTailThreshold (c₀ σ.1) (A₀ σ.1) (δe σ) m'
      · exact h.imp fun _ h _ ↦ h
      · exact ⟨0, fun h' ↦ (h h').elim⟩
  refine ⟨fun σ ↦ max (max (f σ) (f' σ)) (max (fr σ) (fe σ)), δe, Mmin, hδe, ?_⟩
  filter_upwards [hf, hHc, hf', hfr] with P ⟨⟨PN, Kd, Kc, c', a, hN, hCd⟩, ⟨Cu, a₂, ha₂, hCu⟩, hf⟩
    hHc hf' hfr eMc he
  have he₁ := (le_max_left _ _).trans ((le_max_left _ _).trans he)
  obtain ⟨hb, hH, hbox⟩ := hf eMc he₁
  refine ⟨hb, fun b ↦ hMmin ⟨P.r, P.K⟩ P.isLogRadius eMc b ?_⟩
  rw [dite_eq_left P.isLogRadius] at hN
  -- the numbers of the chain for the factor which is asked, with a smaller number of the stages
  obtain ⟨c, hc, -, hN⟩ := hN.exists_isChainCentreNumbers_factor
    (lt_max_of_lt_left (one_pos.trans_le (hA ⟨P.r, P.isLogRadius⟩)) :
      0 < max (A ⟨P.r, P.isLogRadius⟩) (A₀ P.r Kd))
  have htest := (hf' eMc ((le_max_right _ _).trans ((le_max_left _ _).trans he))).2
  have hroom := hfr eMc ((le_max_left _ _).trans ((le_max_right _ _).trans he))
  obtain ⟨C₂₄, hC₂₄, C₀, -, hC₀, C₁, hC₁, a₃, ha₃, M₁, H⟩ := Hrun ⟨P.r, P.isLogRadius⟩
    ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) P rfl hN hCd hH hbox htest hroom
      ha₂ (hCu eMc he₁) b
  obtain ⟨a₄, ha₄, M₂, Htail⟩ := Htail ⟨P.r, P.isLogRadius⟩ b (htest b)
  obtain ⟨a₅, ha₅, hHc⟩ := hHc eMc ((le_max_right _ _).trans ((le_max_right _ _).trans he))
  refine ⟨max M₁ M₂, Kd, Kc, c, a, C₂₄, C₀, C₁, hc, hCd, hC₂₄, hC₀, hC₁, min (min a₃ a₄) a₅,
    by positivity, fun Q hQ hQδ C hC hp hκ hM aStar ha ha' ↦ ?_⟩
  obtain ⟨Hc, -, hHc⟩ := hHc Q hQ hQδ
  simp only [le_min_iff] at ha'
  filter_upwards [(H Q hQ).2 C hC hp hκ aStar ((le_max_left _ _).trans hM) ha ha'.1.1,
    Htail C ((le_max_right _ _).trans hM) hp.le hκ Q.O Hc Kd Kc
      (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) (A ⟨P.r, P.isLogRadius⟩) c a
      (5 * C₂₄ * ((L ^ C.m : ℕ) : ℝ) ^ 7) (5 * b.B₈ * ((L ^ C.m : ℕ) : ℝ) ^ 6)
      (b.C₁₄ * ((L ^ C.m : ℕ) : ℝ) ^ 7) C₁ hC₀ hC₁ ha ha'.1.2,
    hHc C hC (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ha ha'.2] with γ H Htail hHc hγ T R
  obtain ⟨𝔇, hWL, hT, hS⟩ := H hγ T R
  refine ⟨𝔇, fun P' h ↦ (𝔇.isWLRun_congr h).2 hWL, hT, fun S ↦ ?_⟩
  obtain ⟨hnum, hrun, hop, hs, hch, hthird, hpart⟩ := hS S
  exact ⟨hnum, hrun, hop, hs, hch.mono (min_le_right _ _) (hA₀ _ P.isLogRadius _).le
    (le_max_right _ _), hthird, fun hAd ↦ ⟨hpart hAd, Htail hγ S _ (𝔇.isRunData S) hnum hop
    (hWL.isOperationNumbers S hAd) (hWL.isStepNumbers S)
    (hHc hγ S _ (𝔇.isRunData S) hnum hop) hs
      (hch.mono ((min_le_left _ _).trans (min_le_right _ _)) (zero_le_one.trans (hA _))
        (le_max_left _ _)) hthird⟩⟩

/-- **All the choices of the constants for the runs with the Wilson tail can be made together**
([WL] `app:constants`; Core, `sec:constants`): for a simple group, at the settings `P` of the
construction there are a block size `M_c`, numbers `Q` of a step, numbers `b` of the box and of the
chain, and a bound `a_∘ > 0` of `a_⋆`, and then constants `C` chosen before `γ` with all the
properties of `ZeroCouplingSetting.eventually_exists_fitsStepConstants`, among them the block size
`M = L^e` of `P` and `κ_s = β/30 ≤ ¼β` (the Core's condition of `prop:preparatory-tests`), such that
for `0 < a_⋆ ≤ a_∘` and all small `γ` there are run data of the construction, with the smallness
`s = c₉M^{-10}` of the box measures, at whose terms `lem:wilson-part` and the hypotheses of
`lem:wilson-tail` hold
(`MinimiserConstants.BoxConstants.HasWilsonTailRuns`).  The runs have numbers of the chain for any
given constants `c₀ > 0` and `A > 0`, as in `exists_eventually_isWilsonTailThreshold`.  The block
size `M_c` is beyond any given bound `f₀`, and the rate of `lem:old-tests` is below any given
`δ₀ > 0`, functions of the numbers of `thm:minimiser`, so that other results on these numbers can be
used with them. -/
theorem ZeroCouplingSetting.eventually_exists_hasWilsonTailRuns (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) {c₀ : ℝ → ℝ}
    {A₀ : ℝ → BackgroundFieldNumbers → ℝ} (hc₀ : ∀ r, G.IsLogRadius r → 0 < c₀ r)
    (hA₀ : ∀ r, G.IsLogRadius r → ∀ Kd, 0 < A₀ r Kd) (f₀ : (Σ r, MinimiserConstants G r L) → ℕ)
    {δ₀ : (Σ r, MinimiserConstants G r L) → ℝ} (hδ₀ : ∀ σ, 0 < δ₀ σ) :
    ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (c a C₂₄ C₀ C₁ : ℝ),
      f₀ ⟨P.r, P.K⟩ ≤ eMc ∧ Q.O.δ₂ ≤ δ₀ ⟨P.r, P.K⟩ ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧ 1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ ∃ aCirc > 0,
      ∀ CW : ℝ, 0 ≤ CW → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ a₀ a₁ aα lam : ℝ, 1 ≤ lam →
        ∃ C : PreCouplingConstants L, C.toConstructionExponents = .wl ∧
          C.toConstructionExponents.IsStageZero ∧
          C.A = 2 * G.oneLoopCoefficient * Real.log L ∧ C.δ = C.A / 5 ∧ C.m = P.e ∧ C.eM₂ = eM₂ ∧
          C.κs = wlCascadeBeta / 30 ∧ C.CW = CW ∧ a₀ ≤ C.A₀ ∧ a₁ ≤ C.A₁ ∧ C.A₁ ≤ ρ₀ * C.A₀ ∧
          aα ≤ C.Cα₀ ∧ C.Cα₁ = lam * C.Cα₀ ∧ C.FitsStepConstants eMc Q ∧
          ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
            b.HasWilsonTailRuns C Q.O Kd Kc (c₀ P.r) (A₀ P.r Kd) c a C₂₄ C₀ C₁ aStar := by
  classical
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  obtain ⟨f, δ, Mmin, hδ, H⟩ := exists_eventually_isWilsonTailThreshold G L hc₀ hA₀
  -- numbers of the box, wherever there are some, and the bound of `M` for them
  let B (σ : Σ r, MinimiserConstants G r L) (eMc : ℕ) : ℕ :=
    if h : ∃ hr : G.IsLogRadius σ.1, Nonempty
      (σ.2.BoxConstants hr G.lieInput_of_compactSpace eMc) then Mmin σ h.fst eMc h.snd.some else 0
  filter_upwards [H, eventually_exists_fitsStepConstants G hsimple L (fun σ ↦ max (f σ) (f₀ σ))
    (fun σ ↦ min (δ σ) (δ₀ σ)) (fun σ ↦ lt_min (hδ σ) (hδ₀ σ)) (fun _ _ _ ↦ 0)
    fun σ eMc _ _ ↦ B σ eMc] with P H ⟨eMc, eM₂, Q, hf, _, hB, hQ, hQδ, hC⟩
  obtain ⟨hb, H⟩ := H eMc ((le_max_left _ _).trans hf)
  have hex : ∃ hr : G.IsLogRadius P.r, Nonempty
    (P.K.BoxConstants hr G.lieInput_of_compactSpace eMc) := ⟨P.isLogRadius, hb⟩
  obtain ⟨Kd, Kc, c, a, C₂₄, C₀, C₁, hc, hCd, hC₂₄, hC₀, hC₁, aCirc, ha, H⟩ := H hex.snd.some
  refine ⟨eMc, eM₂, Q, hex.snd.some, Kd, Kc, c, a, C₂₄, C₀, C₁, (le_max_right _ _).trans hf,
    hQδ.trans (min_le_right _ _), hQ, hc, hCd, hC₂₄, hC₀, hC₁, aCirc, ha, ?_⟩
  intro CW hCW ρ₀ hρ₀ a₀ a₁ aα lam hlam
  obtain ⟨C, hwl, h₀, hA, hCδ, hm, h₂, hκ, hCW', hA₀, hA₁, hρ, hα₀, hα₁, hfit⟩ :=
    hC CW hCW ρ₀ hρ₀ a₀ a₁ aα lam hlam
  refine ⟨C, hwl, h₀, hA, hCδ, hm, h₂, hκ, hCW', hA₀, hA₁, hρ, hα₀, hα₁, hfit,
    H Q hQ (hQδ.trans (min_le_left _ _)) C hfit ?_ ?_ ?_⟩
  · rw [hwl]
    norm_num [ConstructionExponents.wl]
  · rw [hκ]
    linarith [wlCascadeBeta_pos]
  · rw [hm]
    refine le_trans ?_ (Nat.lt_pow_self (by have := P.three_le_L; omega)).le
    simpa only [B, dite_eq_left hex] using hB

end CoreLean.WilsonLoop
