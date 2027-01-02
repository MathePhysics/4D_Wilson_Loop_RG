module

public import CoreLean.WilsonLoop.Core.WilsonPartReal
public import CoreLean.WilsonLoop.Proof.ThirdLinkRuns

/-!
# The Wilson part along the runs

The second statement of `lem:wilson-part` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) at
the terms on which an operation of a run acts.  Its hypotheses are those of `prop:chain-real`, which
the runs of the construction have at their terms (`TubeSetting.HasChainRealTerms`), so that there is
no hypothesis on the fields but that the integrand of the term does not vanish.

## Main definitions

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HasWilsonPartTerms`: the statement holds at
  the terms of a run.

## Main statements

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.exists_hasWilsonPartTerms`: it holds where
  `prop:chain-real` does, at the numbers of the chain.
* `CoreLean.WilsonLoop.PreCouplingConstants.exists_eventually_exists_isWLRun_hasWilsonPartTerms`:
  there are run data of the construction with it.

## References

* Core, `lem:wilson-part`, `def:wilson-part`, `prop:chain-real`, `prop:chain-regular`,
  `sec:constants`.
-/

@[expose] public section

open Filter Finset

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L}

/-- **The value of the Wilson part along a run** (Core, `lem:wilson-part`, the second statement): at
every history `x` of the tube and every order `n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`,
every choice `ρ` of small and old components, all isometries `R` of the boxes and every field at
which the integrand of `τ_{t,𝒳}` does not vanish, there are centres `z` of the boxes, a
transformation `v` into the gauge of the boxes and reference data `W₀`, with which
`prop:chain-regular` and `prop:chain-real` hold, and with them the value of the Wilson part of every
treated component at the new background, for all cutoffs `φ` of the coupling function
(`Label.RChoice.IsWilsonPartTerm`).  The constants are those of `HasChainRealTerms`, and the two
minimisers of `def:wilson-part` have centres of a radius `C_dε'` with `C'_dε' ≤ a^v_1`. -/
def HasWilsonPartTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (B₃ Cϑ Cp Cα C₀ : ℝ)
    (α₁ : ℕ → ℝ) : Prop :=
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
        (C₀ * (𝔇.op (n + 1)).aStar) (C₀ * (𝔇.op (n + 1)).aStar) (fun _ ↦ t.outerVariables y) v
        W₀ ∧
      ∃ ε ε' : ℝ, Kd.Cd' * ε ≤ 𝔇.c.minimiser.a₁v ∧ Kd.Cd' * ε' ≤ 𝔇.c.minimiser.a₁v ∧
        Label.RChoice.IsChainRealTerm hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) Kd Kc
          (C₀ * (𝔇.op (n + 1)).aStar) (α₁ (n + 1)) ε v W₀ ∧
        ∀ φ : ℕ → Site S.cubeSystem.size → ℝ, Label.RChoice.IsWilsonPartTerm hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) φ
          Kd Kc (C₀ * (𝔇.op (n + 1)).aStar) (α₁ (n + 1)) ε ε' v W₀

/-- **The value of the Wilson part along the runs** (Core, `lem:wilson-part`, the second statement):
there are `c₀ > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`, with the following property.  Let
run data have the numbers of the chain for these constants (`HasChainNumbers`), and let
`prop:chain-real` hold at the terms of the run (`HasChainRealTerms`) with a factor `C₀ ≥ 0` and a
bound `α₁ ≥ 0` which have the bounds of (H1) and (H3) at every order.  Then the Wilson part has its
value at the terms. -/
theorem exists_hasWilsonPartTerms {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 1 ≤ A ∧ ∀ {PC : ParameterConstants L} {S : PC.TubeSetting}
      {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c a B₃ Cϑ Cp Cα C₀ C₁ : ℝ} {α₁ : ℕ → ℝ}, 𝔇.c.r = r → 0 ≤ C₀ →
      S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ → (∀ n ≤ S.k, 0 ≤ α₁ n) →
      (∀ n ≤ S.k, 𝔇.c.minimiser.IsChainDataNumbers Kd Kc 𝔇.c.eMc A c (C₀ * (𝔇.op n).aStar)
        (C₀ * (𝔇.op n).aStar) (α₁ n)) →
      S.HasChainRealTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁ →
      S.HasWilsonPartTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁ := by
  obtain ⟨c₀, A, hc₀, hA, H⟩ := Label.RChoice.exists_isWilsonPartTerm hr L
  refine ⟨c₀, A, hc₀, hA, ?_⟩
  intro PC S 𝔇 Kd Kc c a B₃ Cϑ Cp Cα C₀ C₁ α₁ hr' hC₀ hN hα₁ hnum hreal β x hx n hn t
    ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, h, ε, hε, hreal⟩ := hreal β x hx hn t ht hρ hy
  obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
  obtain ⟨ε', hAε, hε'⟩ := (hnum (n + 1) hn).exists_ε
  refine ⟨z, v, W₀, h, ε, ε', hε, hε', hreal, H rfl hr' h hPN.toIsChainNumbers
    (hN.isStageNumbers x hx (n + 1) hn).toIsStageSetting (hnum (n + 1) hn).isSmall
    (le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA)) hAε) hε' hreal⟩
  -- the bound of the chain has `B₃ε₁` as one of its terms
  have ha := (𝔇.op (n + 1)).aStar_pos
  have hB₃ := 𝔇.c.minimiser.B₃_nonneg
  have hB₆ := Kd.B₆_nonneg
  have hCd := zero_le_one.trans Kd.one_le_Cd
  have hB₂ := hPN.isPos.B₂_nonneg
  have hCpf := hPN.isPos.Cpf_nonneg
  have hc := hPN.c_pos
  have hα := hα₁ _ hn
  have h₁ : 0 ≤ Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2 * (C₀ * (𝔇.op (n + 1)).aStar) := by positivity
  have h₂ : 0 ≤ C₀ * (𝔇.op (n + 1)).aStar := by positivity
  have h₃ : 0 ≤ Kc.B₂ * (Kc.Cpf * (C₀ * (𝔇.op (n + 1)).aStar) + α₁ (n + 1)) := by positivity
  have h₄ : 0 ≤ (𝔇.c.minimiser.B₃ + 4) * c := by positivity
  rw [add_mul]
  linarith

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

/-- **Run data of the construction exist with the value of the Wilson part at their terms** ([WL]
`def:construction`; Core, `lem:wilson-part`, `prop:chain-real`, `sec:constants`): the run data of
`exists_eventually_exists_isWLRun_hasChainRealTerms`, for numbers of the chain with a smaller bound
`c₀` of `B₃a^v_1` and a larger factor `A`, which depend on `G`, `r_G` and `L` as well.  There is no
hypothesis on the fields but that the integrand of the term `τ_{t,𝒳}` does not vanish. -/
theorem exists_eventually_exists_isWLRun_hasWilsonPartTerms [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)] {r : ℝ}
    (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 1 ≤ A ∧ ∀ {c₀' A₁ : ℝ}, c₀' ≤ c₀ → A ≤ A₁ →
      ∀ (P : ZeroCouplingSetting G L), P.r = r →
      ∀ {PN : PropagatorNumbers L P.K.R₂} {Kd : BackgroundFieldNumbers}
        {Kc : CriticalExpansionNumbers} {c a : ℝ},
      P.K.IsChainCentreNumbers P.isLogRadius G.lieInput_of_compactSpace PN Kd Kc c₀' A₁ c a →
      15 * N ≤ Kd.Cd' →
      ∀ {eMc : ℕ}, P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc →
      P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc →
      (∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
        P.K.HasOperationTestsThresholds P.isLogRadius G.lieInput_of_compactSpace eMc b.c₉) →
      P.K.HasStageRoomThresholds P.isLogRadius G.lieInput_of_compactSpace eMc →
      ∀ {Cu a₂ : ℝ}, 0 < a₂ →
      P.K.IsCutConstant P.isLogRadius G.lieInput_of_compactSpace Cu a₂ eMc →
      ∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
      ∃ C₂₄ : ℝ, 1 ≤ C₂₄ ∧ ∃ C₀ > 0, 2 * P.K.B₃ ≤ C₀ ∧ ∃ C₁ ≥ C₀, ∃ aCirc > 0, ∃ Mmin : ℕ,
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
                    S.HasChainNumbers (𝔇.runData S) Kd Kc c₀' A₁ c a C₁ ∧
                    S.HasThirdLinkBounds (𝔇.runData S) Kd P.K.B₃
                      (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
                      (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀
                      (fun n ↦ C₁ * ((𝔇.runData S).op n).aStar) ∧
                    (S.Admits → S.HasWilsonPartTerms (𝔇.runData S) Kd Kc P.K.B₃
                      (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
                      (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀
                      fun n ↦ C₁ * ((𝔇.runData S).op n).aStar) := by
  obtain ⟨c₁, A₁, hc₁, hA₁, Hreal⟩ :=
    exists_eventually_exists_isWLRun_hasChainRealTerms (G := G) hr L
  obtain ⟨c₂, A₂, hc₂, hA₂, Hwilson⟩ :=
    ParameterConstants.TubeSetting.exists_hasWilsonPartTerms (G := G) hr L
  refine ⟨min c₁ c₂, max A₁ A₂, lt_min hc₁ hc₂, le_max_of_le_left hA₁, ?_⟩
  intro c₀ A hc₀ hA P hP PN Kd Kc c a hN hCd eMc hH hbox htest hroom Cu a₂ ha₂ hCu b
  have hA₂' : 0 ≤ A₂ := zero_le_one.trans hA₂
  have hA₂'' := (le_max_right A₁ A₂).trans hA
  obtain ⟨C₂₄, hC₂₄, C₀, hC₀, hB₃, C₁, hC₁, aCirc, haC, Mmin, H⟩ :=
    Hreal (hc₀.trans (min_le_left _ _)) ((le_max_left _ _).trans hA) P hP hN hCd hH hbox htest
      hroom ha₂ hCu b
  refine ⟨C₂₄, hC₂₄, C₀, hC₀, hB₃, C₁, hC₁, aCirc, haC, Mmin, fun Q hQ ↦
    ⟨(H Q hQ).1, fun C hC hp hκ aStar hM ha ha' ↦ ?_⟩⟩
  filter_upwards [(H Q hQ).2 C hC hp hκ aStar hM ha ha'] with γ h hγ T R
  obtain ⟨𝔇, hWL, hT, hS⟩ := h hγ T R
  refine ⟨𝔇, hWL, hT, fun S ↦ ?_⟩
  obtain ⟨hnum, hrun, hop, hs, hch, hthird, hreal⟩ := hS S
  have ha₀ (n : ℕ) := ((𝔇.runData S).op n).aStar_pos.le
  have hle (n : ℕ) : C₀ * ((𝔇.runData S).op n).aStar ≤ C₁ * ((𝔇.runData S).op n).aStar :=
    mul_le_mul_of_nonneg_right hC₁ (ha₀ n)
  exact ⟨hnum, hrun, hop, hs, hch, hthird, fun hAd ↦ Hwilson (hnum.r_eq.trans hP) hC₀.le
    (hch.mono (hc₀.trans (min_le_right _ _)) hA₂' hA₂'')
    (fun n _ ↦ mul_nonneg (hC₀.le.trans hC₁) (ha₀ n))
    (fun n hn ↦ (hch.isChainDataNumbers n hn (hle n) (hle n) le_rfl).mono hA₂' hA₂'') (hreal hAd)⟩

end PreCouplingConstants

end CoreLean.WilsonLoop
