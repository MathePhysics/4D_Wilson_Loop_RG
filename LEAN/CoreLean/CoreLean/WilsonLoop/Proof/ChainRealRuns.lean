module

public import CoreLean.WilsonLoop.Core.ChainRealTerm
public import CoreLean.WilsonLoop.Proof.ChainRegularRuns

/-!
# `prop:chain-real` along the runs

The equality of the backgrounds along the chain (Core `Continuum Limit Drafts/BALABAN_CORE.tex`,
`prop:chain-real`) at the terms on which an operation of a run acts.  `prop:chain-regular` along the
runs (`TubeSetting.HasChainRegularTerms`) gives all its hypotheses on the fields but one, the bound
`α₁` of the third link in (H3).  That one is a property of the run here
(`TubeSetting.HasThirdLinkBounds`).

## Main definitions

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HasThirdLinkBounds`: the data of the terms of
  a run are within `α₁` of the averages of `U_{1,2}`, in the gauge of the boxes.
* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HasChainRealTerms`: `prop:chain-real` holds at
  the terms of a run.

## Main statements

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.exists_hasChainRealTerms`: it holds for run
  data with the numbers of the chain, where `prop:chain-regular` and the bound `α₁` hold.

## Implementation notes

* **The bound `α₁`** can depend on the order.  It is asked to satisfy the inequalities of (H1) and
  (H3) at the numbers of the run (`IsChainDataNumbers`), and no order of its size is fixed here.
  The bound of order `a_⋆` in `Proof/ThirdLinkRuns.lean` satisfies them, and there the run data of
  the construction have `prop:chain-real` at their terms with no hypothesis on the fields.
* **The bound is asked at all transformations and reference data** with which `prop:chain-regular`
  holds at the term, since that proposition gives them by an existence statement.

## References

* Core, `prop:chain-real`, `prop:chain-regular`, `lem:third-link-identity`, `eq:chain-constants`,
  `sec:constants`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L}

/-- **The bound `α₁` of the third link along a run** (Core, `lem:third-link-identity`, (H3)): at
every history `x` of the tube and every order `n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`,
every choice `ρ` of small and old components, all isometries `R` of the boxes and every field at
which the integrand of `τ_{t,𝒳}` does not vanish, and for all centres `z`, transformations `v` into
the gauge of the boxes and reference data `W₀` with which `prop:chain-regular` holds there: the data
of the term are within `α₁` of the averages of `U_{1,2}` in this gauge
(`Label.RChoice.HasThirdLinkBound`).  Both are in the gauge `v` of the boxes, `U_{1,2}` formed at
`V''^v` and the data as `V^v`; where the bound is used at the fields of the term, it has to be
carried back. -/
def HasThirdLinkBounds (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (B₃ Cϑ Cp Cα C₀ : ℝ) (α₁ : ℕ → ℝ) : Prop :=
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
    Label.RChoice.HasThirdLinkBound hρ
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toBoundaryParams 𝔇.hL
      ((t.label.chainOldData (𝔇.op (n + 1)).toOperationParams ρ.treated 𝔇.c.hr (t.data y)).gauge v)
      W₀ ((t.data y).gauge v) (α₁ (n + 1))

/-- **`prop:chain-real` along a run** (Core): at every history `x` of the tube and every order
`n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`, every choice `ρ` of small and old components, all
isometries `R` of the boxes and every field at which the integrand of `τ_{t,𝒳}` does not vanish,
there are centres `z` of the boxes, a transformation `v` into the gauge of the boxes and reference
data `W₀`, with which `prop:chain-regular` holds, and with it the conclusion of `prop:chain-real` at
every field after the operation (`Label.RChoice.IsChainRealTerm`): there is a centre of the chain at
the new background, where the first configuration of the chain is `U_{n,Λ}` and the last one the
transform of the background of the term.  The constants are `ε₁ = α₀ = C₀a_⋆` and `α₁`, and the
links have a radius `C_dε` with `C'_dε ≤ a^v_1`. -/
def HasChainRealTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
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
      ∃ ε : ℝ, Kd.Cd' * ε ≤ 𝔇.c.minimiser.a₁v ∧
        Label.RChoice.IsChainRealTerm hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) Kd Kc
          (C₀ * (𝔇.op (n + 1)).aStar) (α₁ (n + 1)) ε v W₀

/-- **`prop:chain-real` along the runs, for the bound `α₁` of the third link** (Core): there are
`c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`, with the following property.  Let run data
have the numbers of the chain for these constants (`HasChainNumbers`), with `C'_d ≥ 15N`, and let
`prop:chain-regular` hold at the terms of the run with a factor `C₀ ≥ 2B₃`
(`PreCouplingConstants.eventually_exists_isWLRun_hasChainRegularTerms` gives such run data).  Then
`prop:chain-real` holds at the terms for every bound `α₁ ≥ 0` of the third link which has the bounds
of (H3) at every order.  The bound itself (`HasThirdLinkBounds`) is the one hypothesis on the fields
which is not a part of `prop:chain-regular`; it is `exists_hasThirdLinkBounds`. -/
theorem exists_hasChainRealTerms {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 1 ≤ A ∧ ∀ {PC : ParameterConstants L} {S : PC.TubeSetting}
      {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c a B₃ Cϑ Cp Cα C₀ C₁ : ℝ} {α₁ : ℕ → ℝ}, 𝔇.c.r = r → 15 * N ≤ Kd.Cd' →
      2 * 𝔇.c.minimiser.B₃ ≤ C₀ → S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
      S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ →
      (∀ n ≤ S.k, 0 ≤ α₁ n) →
      (∀ n ≤ S.k, 𝔇.c.minimiser.IsChainDataNumbers Kd Kc 𝔇.c.eMc A c (C₀ * (𝔇.op n).aStar)
        (C₀ * (𝔇.op n).aStar) (α₁ n)) →
      S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ α₁ →
      S.HasChainRealTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁ := by
  obtain ⟨c₀, A, hc₀, hA, H⟩ := Label.RChoice.exists_isChainRealTerm hr L
  refine ⟨c₀, A, hc₀, hA, ?_⟩
  intro PC S 𝔇 Kd Kc c a B₃ Cϑ Cp Cα C₀ C₁ α₁ hr' hCd hC₀ hN hreg hα₁ hnum hthird β x hx n hn t ht ρ
    hρ R T y hy
  obtain ⟨z, v, W₀, h⟩ := hreg β x hx hn t ht hρ hy
  obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
  obtain ⟨ε, hAε, hε⟩ := (hnum (n + 1) hn).exists_ε
  have ha := (𝔇.op (n + 1)).aStar_pos
  have hB₃ := 𝔇.c.minimiser.one_le_B₃
  refine ⟨z, v, W₀, h, ε, hε, ?_⟩
  exact H rfl hr' n.succ_ne_zero (mul_pos two_pos ha)
    (mul_le_mul_of_nonneg_right (by linarith) ha.le)
    (by rw [← mul_assoc, mul_comm _ (2 : ℝ)]; exact mul_le_mul_of_nonneg_right hC₀ ha.le)
    (hα₁ _ hn) h (hthird β x hx hn t ht hρ hy h) hPN.toIsChainNumbers hCd
    (hN.isStageNumbers x hx (n + 1) hn).toIsStageSetting (hnum (n + 1) hn).isSmall hAε hε

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
