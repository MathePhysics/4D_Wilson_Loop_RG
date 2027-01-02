module

public import CoreLean.WilsonLoop.Core.ChainCutRegular
public import CoreLean.WilsonLoop.Core.ChainOperationField
public import CoreLean.WilsonLoop.Proof.ChainRunNumbers
public import CoreLean.WilsonLoop.Proof.TermDataRuns

/-!
# `prop:chain-regular` along the runs

The regularity of the chain (Core `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:chain-regular`)
is a statement on the fields of the terms on which an operation of a run acts.  Here it is proved
for all the terms `t` of the densities `F_{n+1} T ϱ_n` of a run and all the choices of treated
components, with no hypothesis on the fields but that the integrand of the term `τ_{t,𝒳}` does not
vanish, and for every field after the operation.  The numbers `a_⋆` and then `γ` are small, in the
order of `sec:constants`.

## Main definitions

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HasChainRegularTerms`: `prop:chain-regular`
  holds at the terms of a run.

## Main statements

* `CoreLean.WilsonLoop.PreCouplingConstants.exists_eventually_hasChainRegularTerms`: it holds for
  run data with the numbers of `thm:minimiser`, for small `a_⋆` and then small `γ`.
* `CoreLean.WilsonLoop.PreCouplingConstants.eventually_exists_isWLRun_hasChainRegularTerms`: the run
  data of the construction of [WL] exist with this property and with the numbers of the chain.

## Implementation notes

* **The constants.**  `ε₁ = α₀ = C₀a_⋆`, with a factor `C₀` which depends on `L`, `G` and the
  numbers of `thm:minimiser`, `thm:background-field` and `M_c`.  The errors of the boxes are
  multiples of `ε_{n+1}`, with factors which can depend on `M`.
* **The bound `α₁`** of (H3) is that of the third link, which is not a part of these statements
  (see `Proof/ThirdLinkRuns.lean`).
  The range `b₁` of `α₁` in `eq:critical-expansion-smallness` is chosen before `a_⋆`.

## References

* Core, `prop:chain-regular`, `lem:term-data`, `eq:chain-constants`, `eq:a-star`,
  `eq:chain-regular-smallness`, `prop:box-pair`, `prop:box-background`, `sec:constants`.
* [WL] `def:construction`, `app:constants`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **`prop:chain-regular` along a run** (Core): at every history `x` of the tube and every order
`n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`, every choice `ρ` of small and old components of
its label, all isometries `R` of the boxes and every field at which the integrand of `τ_{t,𝒳}` does
not vanish, there are centres `z` of the boxes, a gauge transformation `v` into the gauge of the
boxes and reference data `W₀`, with which the statements of the proposition hold
(`Label.RChoice.IsChainRegularTerm`): the data of the label and the data `V''`, `𝖵^c`, `𝖵^Λ`, `𝖵^n`
of the chain are regular with `2a_⋆`, and `ε₁ = α₀ = C₀a_⋆`.  The bounds of the boxes are
`Cϑ ε_{n+1}` (`prop:box-pair`), and `Cp ε_{n+1}`, `Cα ε_{n+1}`, `B₃ Cp ε_{n+1}`
(`prop:box-background`(i)). -/
def HasChainRegularTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (B₃ Cϑ Cp Cα C₀ : ℝ) : Prop :=
  ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} (hn : n < S.k),
    ∀ t ∈ Set.range (S.historyFresh 𝔇 β x hn).term,
    ∀ {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
      {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
      {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field},
    (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
      𝔇.s T ρ.treated).integrand y ≠ 0 →
    ∃ (z : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
        BoxPairCentre S.cubeSystem (n + 1) G) (v : Site S.cubeSystem.size → G.carrier)
      (W₀ : Data G S.cubeSystem.toScales),
      Label.RChoice.IsChainRegularTerm (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
        R 𝔇.s hρ 𝔇.hL B₃ (Cϑ * (S.parameterSystem x).ε (n + 1))
        (Cp * (S.parameterSystem x).ε (n + 1)) (Cα * (S.parameterSystem x).ε (n + 1))
        (B₃ * (Cp * (S.parameterSystem x).ε (n + 1)))
        (2 * (𝔇.op (n + 1)).aStar) z (t.toBlock y) (t.data y) 𝔇.c.minimiser Kd
        (C₀ * (𝔇.op (n + 1)).aStar) (C₀ * (𝔇.op (n + 1)).aStar) (fun _ ↦ t.outerVariables y) v W₀

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

open ParameterConstants.TubeSetting Label.RChoice

variable {L : ℕ} {rG : ℝ} {K : MinimiserConstants G rG L} {hrG : G.IsLogRadius rG} {hG : G.LieInput}

/-- **`prop:chain-regular` along the runs, for small `a_⋆` and small `γ`** (Core): let `K` be
numbers of `thm:minimiser`, `Kd` numbers of `lem:support-moved-minimiser`, `Kc` numbers of
`lem:critical-expansion`, `M_c = L^{eMc} ≥ L R₂ M₁`, `b` numbers of the box, and `C_u`, `a₂` numbers
of `U_{1,2}`.  There are `C₂₄ ≥ 1`, a factor `C₀ ≥ 2B₃`, a bound `a₁` of `a_⋆` and a bound `b₁` of
`α₁` such that

* `eq:critical-expansion-smallness` holds for `α₀ = C₀a_⋆`, `a_⋆ ≤ a₁`, and every `α₁ ≤ b₁`;
* for constants `C` chosen before `γ`, every `a_⋆ ∈ (0, a₁]` and every number `M₀` of the operation,
  for all small `γ`, `prop:chain-regular` holds at the terms of the runs (`HasChainRegularTerms`),
  for run data with these numbers which satisfy the hypotheses of the steps, of the operation and of
  `prop:history-regular`(i) on the numbers. -/
theorem exists_eventually_hasChainRegularTerms (hL : 28 ≤ L) (hK : K.IsMinimalOrbit hrG hG)
    {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hrG hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (b : K.BoxConstants hrG hG eMc) {Cu a₂ : ℝ} (ha₂ : 0 < a₂)
    (hCu : K.IsCutConstant hrG hG Cu a₂ eMc) {Kc : CriticalExpansionNumbers} (hKc : Kc.IsPos) :
    ∃ C₂₄ : ℝ, 1 ≤ C₂₄ ∧ ∃ C₀ > 0, 2 * K.B₃ ≤ C₀ ∧ ∃ a₁ > 0, ∃ b₁ > 0,
      (∀ aStar, 0 < aStar → aStar ≤ a₁ → ∀ α₁ ≤ b₁, Kc.IsSmall L (L ^ eMc) K.M₁ (C₀ * aStar) α₁) ∧
      ∀ (C : PreCouplingConstants L) (O : OldTestsConstants) {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
      ∀ M₀ : ℝ, C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
        S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O → 𝔇.c.HasOperationNumbers M₀ aStar →
        S.IsOperationNumbers 𝔇 → S.HasRegularHistories 𝔇 →
        (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
          𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
        𝔇.s = b.smallness S.cubeSystem.M →
          S.HasChainRegularTerms 𝔇 Kd K.B₃ (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7)
            (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6) (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀ := by
  obtain ⟨C₂₄, hC₂₄, Hbox⟩ := exists_eventually_isInGaugeOfBoxes hL hK hS hMc b
  obtain ⟨Cs, -, cs, hcs, Hterm⟩ := exists_isChainRegularTerm hrG hG
  obtain ⟨C₀, hC₀, a₁, ha₁, b₁, hb₁, Hsmall⟩ :=
    K.exists_isChainRegularSmall (Kd := Kd) (eMc := eMc) hrG hKc Cs Cu hcs ha₂
  refine ⟨C₂₄, hC₂₄, C₀, hC₀, ?_, a₁, ha₁, b₁, hb₁, fun aStar ha ha' α₁ hα₁ ↦
    (Hsmall ha ha' le_rfl le_rfl le_rfl (by simpa using ha.le) hα₁).isSmall,
    fun C O aStar ha ha' M₀ ↦ ?_⟩
  · have h := (Hsmall ha₁ le_rfl le_rfl le_rfl le_rfl (by simpa using ha₁.le) le_rfl).mul_le_ε₁
    rw [← mul_assoc] at h
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_of_le_left ?_) K.B₃_pos.le)
      (le_of_mul_le_mul_right h ha₁)
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 K.L_pos
    nlinarith
  -- the errors of the boxes are multiples of `ε_{n+1}`, and small against `a_⋆` with `γ`
  have hsmall : ∀ᶠ e in 𝓝 (0 : ℝ), 5 * b.B₈ * ((L ^ C.m : ℕ) : ℝ) ^ 6 * e +
      8 * (5 * C₂₄ * ((L ^ C.m : ℕ) : ℝ) ^ 7 * e) + 4 * ((1 + C.κs) * (M₀ * e)) ≤ aStar := by
    refine Tendsto.eventually_le_const (v := 0) ha ?_
    exact (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
  filter_upwards [Hbox C O ha,
    C.eventually_cascadeThreshold_ref (eventually_le_nhds (b := 2 * aStar) (by positivity)),
    (eventually_couplingThreshold_ref C.A₀ C.p₀ hsmall).atConstants C]
    with γ hγbox hγδ hγsmall hγ S 𝔇 hR hnum hopn hop hreg hstep hs β x hx n hn
  rintro _ ⟨i, rfl⟩ ρ hρ R T y hy
  obtain ⟨-, z, v, hv, hV⟩ := hγbox hγ S 𝔇 hR hnum hop hreg hs β x hx hn
    (fun j hj ↦ hstep x hx j (hj.trans_lt hn)) (hopn _).2 _ ⟨i, rfl⟩ hρ hy
  obtain ⟨c₀, -, hc⟩ := hop.exists_isStageConstant
  have haS := (hopn (n + 1)).2
  have hε : (𝔇.c.ε (n + 1)).toReal = (S.parameterSystem x).ε (n + 1) := hR.toReal_ε (n + 1)
  have hε₀ : 0 < (S.parameterSystem x).ε (n + 1) := S.couplingThreshold_ref_pos C.A₀_pos _ (n + 1)
  have hB₈ := b.one_le_B₈
  have hN : 𝔇.c.minimiser.IsChainRegularSmall Kd Kc 𝔇.c.eMc Cs cs Cu a₂ (𝔇.op (n + 1)).aStar
      (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7 * (S.parameterSystem x).ε (n + 1))
      (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε (n + 1))
      ((1 + 𝔇.c.κs) * ((𝔇.op (n + 1)).M₀ * (𝔇.c.ε (n + 1)).toReal))
      (C₀ * (𝔇.op (n + 1)).aStar) (C₀ * (𝔇.op (n + 1)).aStar) b₁ := by
    have hκ : 0 < 𝔇.c.κs := (hc x hx (n + 1) hn).κs_pos
    refine hnum.transport (p := fun _ _ K eMc _ ↦ K.IsChainRegularSmall Kd Kc eMc Cs cs Cu a₂ _ _ _
      _ _ _ b₁) (hr := hrG) (haS.symm ▸ Hsmall ha ha' (by positivity) (by positivity) ?_ ?_ le_rfl)
    · exact mul_nonneg (by linarith) (mul_nonneg (𝔇.op (n + 1)).M₀_pos.le ENNReal.toReal_nonneg)
    · rw [hε, (hopn _).1, hR.κs_eq]
      exact hγsmall hγ S (n + 1)
  rw [← haS, show 5 * K.B₃ * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε (n + 1) =
    K.B₃ * (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε (n + 1)) by ring] at hV
  obtain ⟨W₀, h⟩ := Hterm hρ 𝔇.hL (𝔫 := 𝔇.c.stageNumbers (S.parameterSystem x).coupling) hnum.r_eq
    (hε.symm ▸ hε₀) (hc x hx (n + 1) hn).toIsStageSetting 𝔇.c.isOfMinimiser_boundaryParams
    (hnum.transport (p := fun _ hr K eMc _ ↦ K.IsCutConstant hr hG Cu a₂ eMc) hCu) hN hv hV
    ((CoreTerm.isRegularData_data_of_rDecompositionTerm
      (S.hasHistorySupport_fresh_historyDensity 𝔇 β x hR hop hx hn
        (fun j hj ↦ hstep x hx j (hj.trans_lt hn)) i)
      (S.dataRegular_fresh_historyDensity 𝔇 β x hR hreg hn i) 𝔇.hL hy).mono
        ((hR.δ_eq _).trans_le ((hγδ hγ S _).trans_eq (congrArg (2 * ·) haS.symm))))
  exact ⟨z, v, W₀, h⟩

/-- **Run data of the construction exist with `prop:chain-regular` at their terms** ([WL]
`def:construction`; Core, `prop:chain-regular`, `sec:constants`):
`eventually_exists_isWLRun_hasChainNumbers`, for the factor `C₀` of
`exists_eventually_hasChainRegularTerms`, and every factor `C₁` of the numbers of the chain.  The
factor `C₁` is chosen after `C₀` and before `a_⋆`: for `C₁ ≥ C₀` the constants `ε₁ = α₀ = C₀a_⋆` of
the terms have the bounds of the chain, and `C₁` can be so large that `C₁a_⋆` is a bound `α₁` of the
third link (`TubeSetting.exists_hasThirdLinkBounds`).  The hypotheses on the setting `P` and on
`M_c` are given by `ZeroCouplingSetting.exists_eventually_chainRunConstants`,
`MinimiserConstants.eventually_exists_isOperationTestsConstants` and
`MinimiserConstants.eventually_hasStageRoomThresholds`.

The property is stated on the tori which admit the step `k` (`TubeSetting.Admits`), since the run
data satisfy the hypotheses of the operation there only (`RunFamily.IsWLRun`). -/
theorem eventually_exists_isWLRun_hasChainRegularTerms [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)]
    (P : ZeroCouplingSetting G L)
    {PN : PropagatorNumbers L P.K.R₂} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
    {c₀ A c a : ℝ}
    (hN : P.K.IsChainCentreNumbers P.isLogRadius G.lieInput_of_compactSpace PN Kd Kc c₀ A c a)
    {eMc : ℕ} (hH : P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
    (hbox : P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc)
    (htest : ∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
      P.K.HasOperationTestsThresholds P.isLogRadius G.lieInput_of_compactSpace eMc b.c₉)
    (hroom : P.K.HasStageRoomThresholds P.isLogRadius G.lieInput_of_compactSpace eMc)
    {Cu a₂ : ℝ} (ha₂ : 0 < a₂)
    (hCu : P.K.IsCutConstant P.isLogRadius G.lieInput_of_compactSpace Cu a₂ eMc)
    (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) :
    ∃ C₂₄ : ℝ, 1 ≤ C₂₄ ∧ ∃ C₀ > 0, 2 * P.K.B₃ ≤ C₀ ∧ ∀ C₁ : ℝ,
      ∃ aCirc > 0, ∃ Mmin : ℕ,
      ∀ Q, P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q →
      P.K.IsHistoryThreshold P.isLogRadius G.lieInput_of_compactSpace eMc aCirc ∧
        ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q → 0 < C.p₀ →
          C.κs ≤ wlCascadeBeta / 4 → ∀ aStar : ℝ,
          Mmin ≤ L ^ C.m → 0 < aStar → aStar ≤ aCirc →
            ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
              (R : (C.toParameterConstants γ hγ).TubeSetting → RunNumbers),
              ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G, 𝔇.IsWLRun P ∧ 𝔇.HasTermBounds T ∧
                ∀ S, (𝔇.runData S).HasPreCouplingNumbers P.K eMc Q.O ∧
                  (𝔇.runData S).HasRunNumbers (R S) ∧
                  (𝔇.runData S).c.HasOperationNumbers
                    (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ∧
                  (𝔇.runData S).s = b.smallness ((L ^ C.m : ℕ) : ℝ) ∧
                  S.HasChainNumbers (𝔇.runData S) Kd Kc c₀ A c a C₁ ∧
                  (S.Admits → S.HasChainRegularTerms (𝔇.runData S) Kd P.K.B₃
                    (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
                    (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀) := by
  by_cases hMc : L * P.K.R₂ * P.K.M₁ ≤ L ^ eMc
  swap
  · refine ⟨1, le_rfl, 2 * P.K.B₃, mul_pos two_pos P.K.B₃_pos, le_rfl, fun _ ↦ ⟨1, one_pos, 0,
      fun Q hQ ↦ (hMc ?_).elim⟩⟩
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans
      hQ.L_mul_R₂_add_one_mul_M₁_le
  obtain ⟨C₂₄, hC₂₄, C₀, hC₀, hB₃, a₁, ha₁, -, -, -, hterms⟩ :=
    exists_eventually_hasChainRegularTerms P.twentyEight_le_L P.isMinimalOrbit
      hN.hasSupportMovedMinimiser hMc b ha₂ hCu hN.isPos
  refine ⟨C₂₄, hC₂₄, C₀, hC₀, hB₃, fun C₁ ↦ ?_⟩
  obtain ⟨a₀, ha₀, a₃, Mmin, ha₃, hrun⟩ :=
    eventually_exists_isWLRun_hasChainNumbers P hN hH hbox htest hroom C₁
  refine ⟨min (min a₀ (a₃ b)) a₁, lt_min (lt_min ha₀ (ha₃ b)) ha₁, Mmin b, fun Q hQ ↦ ?_⟩
  obtain ⟨ht, hrun⟩ := hrun Q hQ
  refine ⟨ht.of_le (lt_min (lt_min ha₀ (ha₃ b)) ha₁) ((min_le_left _ _).trans (min_le_left _ _)),
    fun C hC hp hκ aStar hM ha ha' ↦ ?_⟩
  have ha'' := ha'.trans (min_le_left _ _)
  filter_upwards [hrun C hC hp hκ b aStar hM ha (ha''.trans (min_le_left _ _))
      (ha''.trans (min_le_right _ _)),
    hterms C Q.O ha (ha'.trans (min_le_right _ _)) (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ))]
    with γ h h' hγ T R
  obtain ⟨𝔇, hWL, hT, hS⟩ := h hγ T R
  exact ⟨𝔇, hWL, hT, fun S ↦ ⟨(hS S).1, (hS S).2.1, (hS S).2.2.1, (hS S).2.2.2.1, (hS S).2.2.2.2,
    fun hA ↦ h' hγ S _ (𝔇.isRunData S) (hS S).1 (hS S).2.2.1 (hWL.isOperationNumbers S hA)
      (hWL.hasRegularHistories S) (hWL.isStepNumbers S) (hS S).2.2.2.1⟩⟩

end PreCouplingConstants

end CoreLean.WilsonLoop
