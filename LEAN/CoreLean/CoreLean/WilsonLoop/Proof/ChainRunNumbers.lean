module

public import CoreLean.WilsonLoop.Core.ChainCutRegular
public import CoreLean.WilsonLoop.Core.ChainNumbers
public import CoreLean.WilsonLoop.Proof.RunFamily

/-!
# The numbers of the chain along a run

The chain at the new background (Core `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:chain-real`)
is used in a step of the construction.  So the numbers of the chain
(`MinimiserConstants.IsChainCentreNumbers`) and those of a run (`RunFamily.IsWLRun`) are needed at
the same numbers `K` of `thm:minimiser`.  This file chooses them together, in the order of
`sec:constants`.

## Main definitions

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HasChainNumbers`: the run data have the
  numbers of the chain, at every step of every history.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_eventually_chainRunConstants`: one `K` for the
  chain and for the run.
* `CoreLean.WilsonLoop.PreCouplingConstants.eventually_hasChainNumbers`: run data have the numbers
  of the chain for small `a_⋆` and then for small `γ`.
* `CoreLean.WilsonLoop.PreCouplingConstants.eventually_exists_isWLRun_hasChainNumbers`: the run data
  of the construction of [WL] exist with them.

## Implementation notes

**The order of the choices** (Core, `sec:constants`, `eq:a-star`, `eq:chain-constants`):
1. the constants `c₀`, `A` of `prop:chain-real`, which depend on `G`, `r_G` and `L`;
2. the numbers `K` of `thm:minimiser`, beyond the thresholds of all the results;
3. the numbers `Kd` of `thm:background-field` with a large `C'_d`, and the number `c` of the stages;
4. the block size `M_c`, large, and the numbers `Q` and `b` of the steps and of the boxes;
5. the block size `M`, with the other constants `C` which come before `γ`;
6. a factor `C₀`, which can depend on `K`, `Kd` and `M_c`, and then `a_⋆`, so small that `C₀a_⋆` is
   small against `ε_⋆` and the numbers of `eq:critical-expansion-smallness`, and `2a_⋆ ≤ c`;
7. `γ`, small against all of them.

**There is no circle.**  The number `a_⋆` is bounded from above only, by `a_∘` and by the numbers of
the chain; the only bound from below is `a_⋆ > 0`.  What the Core takes small against `a_⋆` are the
thresholds `ε_j`, `δ'_j` (`eq:chain-regular-smallness`), which are small with `γ`.  The other
numbers of the operation, `M₀` and the smallness `s` of the box measures, depend on `b` and `M` and
not on `a_⋆`.

## References

* Core, `prop:chain-real`, `prop:chain-regular`, `eq:chain-constants`, `eq:a-star`,
  `eq:critical-expansion-smallness`, `lem:stage-coordinates`, `sec:constants`.
* [WL] `app:constants`, `def:construction`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **One choice of the numbers of `thm:minimiser` for the chain and for the run** (Core,
`prop:chain-real`, `sec:constants`; [WL] `app:constants`, stage 2): for functions `c₀`, `A > 0` of
the log radius (the constants of `Label.RChoice.ChainHyp.exists_chainConfig_eq`) and every `t`, at
the settings `P` of the construction

* there are numbers of the chain at the numbers `P.K` of `thm:minimiser`, with `C'_d ≥ t`
  (`t = 15 N` in the use);
* there are numbers `C_u` and `a₂ > 0` of `U_{1,2}` at `P.K`
  (`MinimiserConstants.IsCutConstant`), the same for every block size `M_c` beyond one function of
  `r_G` and `P.K`;
* for every such `M_c` there are the numbers of the box, those of `prop:history-regular`, and the
  thresholds of the densities of the boxes, which `PreCouplingConstants.eventually_exists_isWLRun`
  asks besides those of `lem:operation-tests`
  (`MinimiserConstants.eventually_exists_isOperationTestsConstants`). -/
theorem ZeroCouplingSetting.exists_eventually_chainRunConstants (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) {c₀ A : ℝ → ℝ}
    (hc₀ : ∀ r, 0 < c₀ r) (hA : ∀ r, 0 < A r) (t : ℝ) :
    ∃ f : (Σ r, MinimiserConstants G r L) → ℕ, ∀ᶠ P in wlRegime G L,
      (∃ (PN : PropagatorNumbers L P.K.R₂) (Kd : BackgroundFieldNumbers)
        (Kc : CriticalExpansionNumbers) (c a : ℝ),
        P.K.IsChainCentreNumbers P.isLogRadius G.lieInput_of_compactSpace PN Kd Kc (c₀ P.r) (A P.r)
          c a ∧ t ≤ Kd.Cd') ∧
      (∃ Cu a₂ : ℝ, 0 < a₂ ∧ ∀ eMc ≥ f ⟨P.r, P.K⟩,
        P.K.IsCutConstant P.isLogRadius G.lieInput_of_compactSpace Cu a₂ eMc) ∧
      ∀ eMc ≥ f ⟨P.r, P.K⟩,
        Nonempty (P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) ∧
          P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc ∧
            P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc := by
  obtain ⟨f, hf⟩ := exists_eventually_runConstants G L
  obtain ⟨f', hf'⟩ := exists_eventually_of_orbitRegime_exists (G := G) (L := L)
    (Q := fun r hr K (q : (ℝ × ℝ) × ℕ) ↦ 0 < q.1.2 ∧ ∀ eMc ≥ q.2,
      K.IsCutConstant hr G.lieInput_of_compactSpace q.1.1 q.1.2 eMc) fun r hr ↦ by
    obtain ⟨Q, hQ⟩ := MinimiserConstants.exists_forall_eventually_isCutConstant L hr
      G.lieInput_of_compactSpace
    refine MinimiserConstants.eventually_isMinimalOrbit.mono fun K hK ↦ ?_
    obtain ⟨Cs, -, a₂, ha₂, -, h⟩ := hQ K hK
    obtain ⟨e, he⟩ := eventually_atTop.1 h
    exact ⟨((K.cutFactor Q Cs, a₂), e), ha₂, he⟩
  refine ⟨fun σ ↦ max (f σ) (f' σ).2, .and ?_ (.and (hf'.mono fun P ⟨h₁, h₂⟩ ↦
    ⟨_, _, h₁, fun eMc h ↦ h₂ eMc (le_of_max_le_right h)⟩)
      (hf.mono fun P h eMc he ↦ h eMc (le_of_max_le_left he)))⟩
  by_cases hL : 3 ≤ L
  · exact eventually_of_orbitRegime (Q := fun r hr K ↦ ∃ (PN : PropagatorNumbers L K.R₂)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (c a : ℝ),
      K.IsChainCentreNumbers hr G.lieInput_of_compactSpace PN Kd Kc (c₀ r) (A r) c a ∧ t ≤ Kd.Cd')
      fun r hr ↦ MinimiserConstants.eventually_exists_isChainCentreNumbers hr _ hL (hc₀ r) (hA r) t
  · exact .of_forall fun P ↦ absurd ((by norm_num : 3 ≤ 28).trans P.twentyEight_le_L) hL

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **The run data of a tube setting have the numbers of the chain** (Core, `prop:chain-real`,
`prop:chain-regular`, `sec:constants`), for numbers `Kd`, `Kc`, `c`, `a` and the constants `c₀`, `A`
of `prop:chain-real`:

* the numbers of `thm:minimiser` of the run data are numbers of the chain with these;
* `2a_⋆ ≤ c`, and `δ'_j ≤ c` at the stages, with the other hypotheses of `lem:stage-coordinates` on
  the numbers, at every step of every history;
* the constants `ε₁, α₀, α₁ ≤ Cna_⋆` have the bounds of (H1) and (H3), and there is an `ε` for the
  centres of the links.

The factor `Cn` stands for those of `eq:chain-constants`.  It is chosen before `a_⋆`, and `a_⋆`
before `γ`; it depends on `L`, `G`, `r_G` and the numbers of `thm:minimiser` and
`thm:background-field`.
* For `ε₁ = max{4L², 5C_s}B₃a_⋆` it is at least `max{4L², 5C_s}B₃`, where `C_s` depends on `G` and
  `r_G` only (the bound `5C_sB₃a_⋆` of `B_1`).
* For `α₀ = 4C_hC_sB₃a_⋆` it is at least `4C_hC_sB₃`; with the member `U_{1,2}` in the set `𝔘(C a)`
  for data regular with `a = 2a_⋆`, `C = MinimiserConstants.cutFactor`, it is at least `2C`.
* For the bound `α₁` of the third link it is at least `A'(1 + B₆)((B₃ + 1)C + 1)`, with the factor
  `C` of `ε₁` and `α₀` (`TubeSetting.exists_hasThirdLinkBounds`).  The Core has
  `α₁ = C(L, G)(1 + C'₃)C₁₄M⁷ε_n`, with the threshold `ε_n` of the coupling.  Such an `α₁` is
  allowed here as well, since `ε_n` is small against `a_⋆` for small `γ`.

The name `α₁` stands for two numbers in the Core.  The one here is the bound of the third link in
(H3).  The proof of `lem:last-test-background`(i) uses the same letter for the bound
`(1 + C'₃)C₁₄M⁷ε_n` of the reference field `V₀` (`eq:reference-averages`), and there the order `ε_n`
is needed.  So a formalisation of that lemma has to take the bound of `V₀` as a number of its own,
not from this structure. -/
structure HasChainNumbers (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (c₀ A c a Cn : ℝ) :
    Prop where
  /-- The numbers of `thm:minimiser` of the run data are numbers of the chain. -/
  exists_isChainCentreNumbers : ∃ PN : PropagatorNumbers L 𝔇.c.minimiser.R₂,
    𝔇.c.minimiser.IsChainCentreNumbers 𝔇.c.hr 𝔇.c.hG PN Kd Kc c₀ A c a
  /-- The numbers of the stages at `c`, at every step of every history; `IsStageSetting` is a part
  of it. -/
  isStageNumbers : ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
    𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op n) n
  /-- The constants of the data have the bounds which the chain asks. -/
  isChainDataNumbers : ∀ n ≤ S.k, ∀ {ε₁ α₀ α₁ : ℝ}, ε₁ ≤ Cn * (𝔇.op n).aStar →
    α₀ ≤ Cn * (𝔇.op n).aStar → α₁ ≤ Cn * (𝔇.op n).aStar →
      𝔇.c.minimiser.IsChainDataNumbers Kd Kc 𝔇.c.eMc A c ε₁ α₀ α₁

/-- The numbers of the chain for a bound `c₀` of `B₃a^v_1` and a factor `A` are numbers for every
larger bound and every smaller factor. -/
theorem HasChainNumbers.mono {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers} {c₀ c₀' A A' c a Cn : ℝ}
    (h : S.HasChainNumbers 𝔇 Kd Kc c₀ A c a Cn) (hc : c₀ ≤ c₀') (hA' : 0 ≤ A') (hA : A' ≤ A) :
    S.HasChainNumbers 𝔇 Kd Kc c₀' A' c a Cn :=
  { h with
    exists_isChainCentreNumbers := h.exists_isChainCentreNumbers.imp fun _ h ↦ h.mono hc hA' hA
    isChainDataNumbers := fun n hn _ _ _ h₁ h₂ h₃ ↦
      (h.isChainDataNumbers n hn h₁ h₂ h₃).mono hA' hA }

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} {rG : ℝ} {K : MinimiserConstants G rG L} {hrG : G.IsLogRadius rG} {hG : G.LieInput}

open ParameterConstants.TubeSetting in
/-- **Run data have the numbers of the chain for small `a_⋆` and small `γ`** (Core, `eq:a-star`,
`prop:chain-regular`), if the numbers `K` of `thm:minimiser` are numbers of the chain: for every
block size `M_c` and every factor `C₀` there is `a₁ > 0` such that for all constants `C` before `γ`,
and every `a_⋆ ∈ (0, a₁]`, for all small `γ` all run data of the tubes with these numbers have the
numbers of the chain (`TubeSetting.HasChainNumbers`).  Here `C₀` is the factor of `ε₁`, `α₀` and
`α₁` against `a_⋆`. -/
theorem eventually_hasChainNumbers (hK : K.IsMinimalOrbit hrG hG)
    {PN : PropagatorNumbers L K.R₂} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
    {c₀ A c a : ℝ} (hN : K.IsChainCentreNumbers hrG hG PN Kd Kc c₀ A c a) (eMc : ℕ) (C₀ : ℝ) :
    ∃ a₁ > 0, ∀ {Q : StepConstants} {C : PreCouplingConstants L}, C.FitsStepConstants eMc Q →
      ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ → ∀ M₀ : ℝ,
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
          S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O → 𝔇.c.HasOperationNumbers M₀ aStar →
            S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₀ := by
  obtain ⟨b, hb, hdata⟩ := hN.exists_isChainDataNumbers eMc
  have hC₀ : 0 < |C₀| + 1 := by positivity
  refine ⟨min (c / 2) (b / (|C₀| + 1)), lt_min (half_pos hN.c_pos) (by positivity),
    fun {Q C} hC {aStar} ha₀ ha M₀ ↦ ?_⟩
  have hb' : C₀ * aStar ≤ b := by
    have h := (le_div_iff₀' hC₀).1 (ha.trans (min_le_right _ _))
    nlinarith [le_abs_self C₀]
  have hstage := eventually_isStageNumbers hK hC hN.c_pos
    ((le_div_iff₀' two_pos).1 (ha.trans (min_le_left _ _))) M₀
  filter_upwards [hstage] with γ hγs hγ S 𝔇 h𝔇 hnum hop
  exact
    { exists_isChainCentreNumbers := hnum.transport (p := fun _ hr K _ _ ↦
        ∃ PN, K.IsChainCentreNumbers hr hG PN Kd Kc c₀ A c a) ⟨PN, hN⟩
      isStageNumbers := hγs hγ S 𝔇 h𝔇 hnum hop
      isChainDataNumbers := fun n _ {ε₁ α₀ α₁} h₁ h₂ h₃ ↦
        hnum.transport (p := fun _ _ K eMc _ ↦ K.IsChainDataNumbers Kd Kc eMc A c ε₁ α₀ α₁)
          (hr := hrG) (hdata (h₁.trans ((hop n).2.symm ▸ hb')) (h₂.trans ((hop n).2.symm ▸ hb'))
            (h₃.trans ((hop n).2.symm ▸ hb'))) }

/-- **Run data of the construction exist with the numbers of the chain** ([WL] `def:construction`;
Core, `prop:chain-real`, `prop:chain-regular`, `sec:constants`): `eventually_exists_isWLRun`, for a
setting `P` whose numbers `P.K` are numbers of the chain
(`ZeroCouplingSetting.exists_eventually_chainRunConstants` gives `hH` and `hbox`, and
`MinimiserConstants.eventually_exists_isOperationTestsConstants` gives `htest`,
`MinimiserConstants.eventually_hasStageRoomThresholds` gives `hroom`).  For every factor
`C₀` there is a threshold of `a_⋆` such that for all small `γ` the run data moreover have the
numbers of the chain on every tube setting (`TubeSetting.HasChainNumbers`), at every step of every
history: `2a_⋆ ≤ c`, `δ'_j ≤ c`, and the bounds of (H1) and (H3) for `ε₁, α₀, α₁ ≤ C₀a_⋆`. -/
theorem eventually_exists_isWLRun_hasChainNumbers [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)]
    (P : ZeroCouplingSetting G L)
    {PN : PropagatorNumbers L P.K.R₂} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
    {c₀ A c a : ℝ}
    (hN : P.K.IsChainCentreNumbers P.isLogRadius G.lieInput_of_compactSpace PN Kd Kc c₀ A c a)
    {eMc : ℕ} (hH : P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
    (hbox : P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc)
    (htest : ∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
      P.K.HasOperationTestsThresholds P.isLogRadius G.lieInput_of_compactSpace eMc b.c₉)
    (hroom : P.K.HasStageRoomThresholds P.isLogRadius G.lieInput_of_compactSpace eMc) (C₀ : ℝ) :
    ∃ aCirc > 0, ∃ (a₁ : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc → ℝ)
      (Mmin : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc → ℕ), (∀ b, 0 < a₁ b) ∧
      ∀ Q, P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q →
      P.K.IsHistoryThreshold P.isLogRadius G.lieInput_of_compactSpace eMc aCirc ∧
        ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q → 0 < C.p₀ →
          C.κs ≤ wlCascadeBeta / 4 →
          ∀ (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) (aStar : ℝ),
            Mmin b ≤ L ^ C.m → 0 < aStar → aStar ≤ aCirc → aStar ≤ a₁ b →
              ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
                (R : (C.toParameterConstants γ hγ).TubeSetting → RunNumbers),
                ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G, 𝔇.IsWLRun P ∧ 𝔇.HasTermBounds T ∧
                  ∀ S, (𝔇.runData S).HasPreCouplingNumbers P.K eMc Q.O ∧
                    (𝔇.runData S).HasRunNumbers (R S) ∧
                    (𝔇.runData S).c.HasOperationNumbers
                      (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ∧
                    (𝔇.runData S).s = b.smallness ((L ^ C.m : ℕ) : ℝ) ∧
                    S.HasChainNumbers (𝔇.runData S) Kd Kc c₀ A c a C₀ := by
  obtain ⟨a₀, ha₀, a₂, Mmin, ha₂, hrun⟩ := eventually_exists_isWLRun P hH hbox htest hroom
  obtain ⟨a₁, ha₁, hchain⟩ := eventually_hasChainNumbers P.isMinimalOrbit hN eMc C₀
  refine ⟨min a₀ a₁, lt_min ha₀ ha₁, a₂, Mmin, ha₂, fun Q hQ ↦ ?_⟩
  obtain ⟨ht, hrun⟩ := hrun Q hQ
  refine ⟨ht.of_le (lt_min ha₀ ha₁) (min_le_left _ _), fun C hC hp hκ b aStar hM ha ha' ha₂' ↦ ?_⟩
  filter_upwards [hrun C hC hp hκ b aStar hM ha (ha'.trans (min_le_left _ _)) ha₂',
    hchain hC ha (ha'.trans (min_le_right _ _)) (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ))]
    with γ h h' hγ T R
  obtain ⟨𝔇, hWL, hT, hS⟩ := h hγ T R
  exact ⟨𝔇, hWL, hT, fun S ↦ ⟨(hS S).1, (hS S).2.1, (hS S).2.2.1, (hS S).2.2.2,
    h' hγ S _ (𝔇.isRunData S) (hS S).1 (hS S).2.2.1⟩⟩

end PreCouplingConstants

end CoreLean.WilsonLoop
