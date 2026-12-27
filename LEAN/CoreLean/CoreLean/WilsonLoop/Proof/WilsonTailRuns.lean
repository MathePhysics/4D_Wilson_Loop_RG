module

public import CoreLean.WilsonLoop.Core.WilsonTailTerm
public import CoreLean.WilsonLoop.Proof.ChainBackgroundPlaquettes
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

## Main statements

* `ParameterConstants.TubeSetting.exists_hasWilsonTailTerms`: at given numbers.
* `PreCouplingConstants.exists_eventually_hasWilsonTailTerms`: for small `a_⋆`, large `M` and then
  small `γ`.
* `ZeroCouplingSetting.exists_eventually_exists_isWLRun_hasWilsonTailTerms`: the run data of the
  construction of [WL] exist with them, at the settings of the construction.

## Implementation notes

**The numbers.**  The bound of the plaquettes of `prop:history-regular`(ii) is `K_b ε̄_j`, and the
instance needs `L² K_b ε̄_j ≤ a_⋆`; the plaquettes of the background of a box are at most a multiple
of `ε_n`, which has to be at most `2a_⋆`.  Both hold for small `γ`, which is chosen after `a_⋆`.
The bound of the block size `M` is chosen before `a_⋆`
(`MinimiserConstants.HasOperationTestsThresholds`).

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

omit [NeZero N] in
/-- The numbers of the stages of run data of a tube are those of the system of parameters of the
tube, at every history (Core, `def:parameters`). -/
theorem IsRunData.hasSystemNumbers [NeZero N] {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    (hR : S.IsRunData 𝔇) (x : ℕ → ℝ) (n : ℕ) :
    StageNumbers.HasSystemNumbers (S := S.parameterSystem x)
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) n where
  κs_eq := hR.κs_eq
  g_eq _ _ := rfl
  ε_eq i _ := hR.ε_eq i
  ϑ_eq i _ := hR.ϑ_eq i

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

/-- **The hypotheses of `lem:wilson-tail` along the runs, at given numbers** (Core,
`lem:component-hypotheses`(ii)): there is `c₀ > 0`, depending on `G`, `r_G` and `L`, with the
following property.  Let run data have the numbers of the chain with a factor `C₁`
(`HasChainNumbers`), the bound `C₁a_⋆` of the third link (`HasThirdLinkBounds`), where
`2B₃ ≤ C₀ ≤ C₁`, and the hypotheses of `prop:history-regular`(ii) with the numbers `Hc`
(`HasPlaquetteHistories`), and let `lem:operation-tests` hold for their numbers and couplings.  Let
`L² K_b ε̄_j ≤ a_⋆` and `Cp ε_n ≤ 2a_⋆` at every order.  Then the hypotheses of the lemma hold at
the terms of the run.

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
  have hsupp := S.hasHistorySupport_fresh_historyDensity 𝔇 β x hR hop hx hn hstep' i
  have hbox : ((S.historyFresh 𝔇 β x hn).term i).HasBoxTests 𝔇.c
      (𝔇.op (n + 1)).toOperationParams := (Density.hasBoxTests_term_stepOpt _ _ i).mulFactor _
  have havg : ((S.historyFresh 𝔇 β x hn).term i).HasAveragedData 𝔇.c.cubeTest.hr :=
    Density.hasAveragedData_term_mulFactor_stepOpt
      (S.hasAveragedData_historyDensity 𝔇 β x n hn.le) _ _ i
  have hε : 2 * (𝔇.op (n + 1)).aStar ≤ C₀ * (𝔇.op (n + 1)).aStar :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hsmall := (hN.isChainDataNumbers (n + 1) hn hle hle le_rfl).isSmall
  refine H rfl hr' (by positivity) hε
    (by rw [← mul_assoc, mul_comm _ (2 : ℝ)]; exact mul_le_mul_of_nonneg_right hC₀ ha.le) h
    (hthird β x hx hn _ ⟨i, rfl⟩ hρ hy h) hPN.toIsChainNumbers hnum.toIsStageSetting hsmall
    hVn.toIsOperationField hX hU H𝒵 (fun hW ↦ ?_) (ρ₀ := (𝔇.op (n + 1)).aStar / (L : ℝ) ^ 2)
    (by positivity) (fun j hj ↦ ?_)
    (layerPlaquettesLE_backgroundField_fresh hR hop hP hx hn hstep' ⟨i, rfl⟩ hy)
    (layerPlaquettesLE_of_chainNewMember_fresh hR hop hP hx hn hstep' ⟨i, rfl⟩ hy hρ
      hVn.eqOffTreatedBoxes hVn.operationTestsPass
      (CoreTerm.labelTest_newData_ne_zero hρ havg hsupp hbox ht₀ hVn.eqOffTreatedBoxes
        hVn.componentTest_ne_zero _) hU)
    ?_ (hCp _ hn) (hε.trans (h.chainHyp hsmall hVn.toIsOperationField).ε₁_le_a₁v) HW
  · -- the data of the label are regular with `2a_⋆`, by `lem:operation-tests`
    refine (hO (n + 1) hn).isRegularData_labelSeqOn (S := S.parameterSystem x) (ĝ := S.ref)
      (S.isAdmissible_parameterSystem hx) rfl ((S.tube.ref_le_gamma _).trans hγ)
      (hR.hasSystemNumbers x _) (hop.hasCoreNumbers.op_β_eq _) ?_ rfl (hR.depth_eq _)
      (fun i _ ↦ congrFun (hR.δ'_eq _) i) hPN.isStageFieldConstant hnum (hs ▸ h.isGaugeOfBoxes) hX
      ?_ ?_ hW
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

end ParameterConstants.TubeSetting

/-- **There are numbers `Hc` of `prop:history-regular`(ii)** (Core, `sec:constants`), at the numbers
`K` of `thm:minimiser` and the block size `M_c = L^{eMc}`: there is `a_∘ > 0`, such that for all
numbers `Q` of a step with the rate `Q.O.δ₂ ≤ δ₂` there are numbers `Hc` with the hypotheses of the
part (ii) at the runs of the construction, for every `a_⋆ ≤ a_∘` and then for small couplings.  This
is the conclusion of `PreCouplingConstants.eventually_hasPlaquetteHistories` at one `eMc`. -/
def MinimiserConstants.HasPlaquetteHistoryNumbers {r : ℝ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (δ₂ : ℝ) : Prop :=
  ∃ aCirc : ℝ, 0 < aCirc ∧ ∀ Q, K.IsStepConstants hr hG eMc Q → Q.O.δ₂ ≤ δ₂ →
    ∃ Hc : HistoryPlaquetteConstants, Hc.aCirc = aCirc ∧
      ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q →
        ∀ M₀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
          C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
            S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
              𝔇.c.HasOperationNumbers M₀ aStar → S.HasPlaquetteHistories 𝔇 Hc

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

/-- **Run data of the construction exist with the hypotheses of `lem:wilson-tail` at their terms**
([WL] `def:construction`, `app:constants`; Core, `lem:component-hypotheses`(ii), `lem:wilson-part`,
`sec:constants`), at the settings `P` of the construction (`wlRegime`), with no other hypothesis on
the numbers than the order in which they are chosen.  There are functions `f` and `δ > 0` of the
log radius and of the numbers of `thm:minimiser`, such that for every block size `M_c = L^{eMc}`
with `eMc ≥ f` and all numbers `b` of the box, which exist, there are

* numbers `Kd`, `Kc` of `thm:background-field` and `lem:critical-expansion` and factors `C₂₄`, `C₀`,
  `C₁` of the chain;
* a bound `a_∘ > 0` of `a_⋆` and a bound `Mmin` of the block size `M`

with the following property.  Let `Q` be numbers of a step with the rate `Q.O.δ₂ ≤ δ`, and let `C`
be constants chosen before `γ` which fit `Q`, with `p₀ > 0`, `κ_s ≤ ¼β` and `M ≥ Mmin`; those of
`ZeroCouplingSetting.eventually_exists_fitsStepConstants` have `κ_s = β/30`.  Then for
`0 < a_⋆ ≤ a_∘` and all small `γ` there are run data as in
`exists_eventually_exists_isWLRun_hasWilsonPartTerms`, at whose terms `lem:wilson-part` and the
hypotheses of `lem:wilson-tail` hold (`TubeSetting.HasWilsonPartTerms`,
`TubeSetting.HasWilsonTailTerms`).  There is no hypothesis on the fields but that the integrand of
the term `τ_{t,𝒳}` does not vanish.

As in `PreCouplingConstants.eventually_exists_isWLRun`, the bound `Mmin` is given for each setting
`P`; the statement does not say that it depends on the numbers of `thm:minimiser` alone. -/
theorem ZeroCouplingSetting.exists_eventually_exists_isWLRun_hasWilsonTailTerms (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ (f : (Σ r, MinimiserConstants G r L) → ℕ) (δ : (Σ r, MinimiserConstants G r L) → ℝ),
      (∀ σ, 0 < δ σ) ∧ ∀ᶠ P in wlRegime G L, ∀ eMc ≥ f ⟨P.r, P.K⟩,
      Nonempty (P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) ∧
      ∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
      ∃ (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (C₂₄ C₀ C₁ : ℝ),
        1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧ ∃ aCirc > 0, ∃ Mmin : ℕ,
        ∀ Q, P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q →
          Q.O.δ₂ ≤ δ ⟨P.r, P.K⟩ → ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q →
          0 < C.p₀ → C.κs ≤ wlCascadeBeta / 4 → Mmin ≤ L ^ C.m →
          ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
            ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
              (R : (C.toParameterConstants γ hγ).TubeSetting → RunNumbers),
              ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G, 𝔇.IsWLRun P ∧ 𝔇.HasTermBounds T ∧
                ∀ S, (𝔇.runData S).HasPreCouplingNumbers P.K eMc Q.O ∧
                  (𝔇.runData S).HasRunNumbers (R S) ∧
                  (𝔇.runData S).c.HasOperationNumbers
                    (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ∧
                  (𝔇.runData S).s = b.smallness ((L ^ C.m : ℕ) : ℝ) ∧
                  (S.Admits →
                    S.HasWilsonPartTerms (𝔇.runData S) Kd Kc P.K.B₃
                      (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
                      (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀
                      (fun n ↦ C₁ * ((𝔇.runData S).op n).aStar) ∧
                    S.HasWilsonTailTerms (𝔇.runData S) Kd P.K.B₃
                      (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
                      (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀) := by
  classical
  by_cases hL : 28 ≤ L
  swap
  · exact ⟨0, 1, fun _ ↦ one_pos, .of_forall fun P ↦ absurd P.twentyEight_le_L hL⟩
  -- the constants of the chain and of the tail, as functions of the log radius
  choose c₁ A hc₁ hA Hrun using fun r : {r // G.IsLogRadius r} ↦
    PreCouplingConstants.exists_eventually_exists_isWLRun_hasWilsonPartTerms (G := G) r.2 L
  choose c₂ hc₂ Htail using fun r : {r // G.IsLogRadius r} ↦
    PreCouplingConstants.exists_eventually_hasWilsonTailTerms r.2 G.lieInput_of_compactSpace L
  obtain ⟨f, hf⟩ := exists_eventually_chainRunConstants G L
    (c₀ := fun r ↦ if hr : G.IsLogRadius r then min (c₁ ⟨r, hr⟩) (c₂ ⟨r, hr⟩) else 1)
    (A := fun r ↦ if hr : G.IsLogRadius r then A ⟨r, hr⟩ else 1)
    (fun r ↦ by split_ifs; exacts [lt_min (hc₁ _) (hc₂ _), one_pos])
    (fun r ↦ by split_ifs; exacts [one_pos.trans_le (hA _), one_pos]) (15 * N)
  -- the rate `δ₂` of `lem:old-tests` for `prop:history-regular`(ii), as a function of `K`
  obtain ⟨δe, hδe, hHc⟩ := exists_eventually_of_orbitRegime_exists_mem
    (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ) (Q := fun r hr K (δe : ℝ × ℕ) ↦ ∀ eMc ≥ δe.2,
      K.HasPlaquetteHistoryNumbers hr G.lieInput_of_compactSpace eMc δe.1)
    ⟨(1, 0), Set.mk_mem_prod (Set.mem_Ioi.2 one_pos) trivial⟩ fun _ hr ↦
      (PreCouplingConstants.eventually_hasPlaquetteHistories hr G.lieInput_of_compactSpace
        hL).mono fun _ ⟨δ, hδ, hK⟩ ↦
          let ⟨e, he⟩ := eventually_atTop.1 hK
          ⟨(δ, e), Set.mk_mem_prod hδ trivial, he⟩
  obtain ⟨f', hf'⟩ := exists_eventually_of_orbitRegime fun r hr ↦
    MinimiserConstants.eventually_exists_isOperationTestsConstants (L := L) hr
      G.lieInput_of_compactSpace hL
  refine ⟨fun σ ↦ max (max (f σ) (f' σ)) (δe σ).2, fun σ ↦ (δe σ).1, fun σ ↦ (hδe σ).1, ?_⟩
  filter_upwards [hf, hHc, hf'] with P ⟨⟨PN, Kd, Kc, c, a, hN, hCd⟩, ⟨Cu, a₂, ha₂, hCu⟩, hf⟩ hHc hf'
    eMc he
  have he₁ := (le_max_left _ _).trans ((le_max_left _ _).trans he)
  obtain ⟨hb, hH, hbox⟩ := hf eMc he₁
  refine ⟨hb, fun b ↦ ?_⟩
  rw [dite_eq_left P.isLogRadius, dite_eq_left P.isLogRadius] at hN
  obtain ⟨C₂₄, hC₂₄, C₀, -, hC₀, C₁, hC₁, a₃, ha₃, Mmin, H⟩ := Hrun ⟨P.r, P.isLogRadius⟩
    (min_le_left _ _) le_rfl P rfl hN hCd hH hbox ha₂ (hCu eMc he₁) b
  obtain ⟨a₄, ha₄, Mmin', Htail⟩ := Htail ⟨P.r, P.isLogRadius⟩ b
    ((hf' eMc ((le_max_right _ _).trans ((le_max_left _ _).trans he))).2 b)
  obtain ⟨a₅, ha₅, hHc⟩ := hHc eMc ((le_max_right _ _).trans he)
  refine ⟨Kd, Kc, C₂₄, C₀, C₁, hC₂₄, hC₀, hC₁, min (min a₃ a₄) a₅, by positivity, max Mmin Mmin',
    fun Q hQ hQδ C hC hp hκ hM aStar ha ha' ↦ ?_⟩
  obtain ⟨Hc, -, hHc⟩ := hHc Q hQ hQδ
  simp only [le_min_iff] at ha'
  filter_upwards [(H Q hQ).2 C hC hp aStar ((le_max_left _ _).trans hM) ha ha'.1.1,
    Htail C ((le_max_right _ _).trans hM) hp.le hκ Q.O Hc Kd Kc
      (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) (A ⟨P.r, P.isLogRadius⟩) c a
      (5 * C₂₄ * ((L ^ C.m : ℕ) : ℝ) ^ 7) (5 * b.B₈ * ((L ^ C.m : ℕ) : ℝ) ^ 6)
      (b.C₁₄ * ((L ^ C.m : ℕ) : ℝ) ^ 7) C₁ hC₀ hC₁ ha ha'.1.2,
    hHc C hC (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ha ha'.2] with γ H Htail hHc hγ T R
  obtain ⟨𝔇, hWL, hT, hS⟩ := H hγ T R
  refine ⟨𝔇, hWL, hT, fun S ↦ ?_⟩
  obtain ⟨hnum, hrun, hop, hs, hch, hthird, hpart⟩ := hS S
  exact ⟨hnum, hrun, hop, hs, fun hAd ↦ ⟨hpart hAd, Htail hγ S _ (𝔇.isRunData S) hnum hop
    (hWL.isOperationNumbers S hAd) (hWL.isStepNumbers S)
    (hHc hγ S _ (𝔇.isRunData S) hnum hop) hs (hch.mono (min_le_right _ _)
      (zero_le_one.trans (hA _)) le_rfl) hthird⟩⟩

end CoreLean.WilsonLoop
