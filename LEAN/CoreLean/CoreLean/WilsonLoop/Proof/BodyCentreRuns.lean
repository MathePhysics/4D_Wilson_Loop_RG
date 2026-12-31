module

public import CoreLean.WilsonLoop.Core.LocalReferenceProof
public import CoreLean.WilsonLoop.Core.TreatedBoxFrame
public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground
public import CoreLean.WilsonLoop.Proof.WilsonTailRuns

/-!
# The centres of a component along the runs

The hypotheses of `prop:first-configuration` and `prop:second-configuration` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) on the reference field and the centres hold at the new
background of the terms on which an operation of a run acts, with the value of the Wilson part of
`lem:wilson-part` at the same centres.  `lem:local-reference`(i) enters through its numbers: at
given numbers of the run it is a hypothesis, and at the settings of the construction it is
`MinimiserConstants.eventually_exists_isLocalReferenceConstants`.

## Main definitions

* `Label.RChoice.IsBodyCentreTerm`: the hypotheses at the fields of a term, for given centres of the
  boxes, a given radius of the links and a given bound of the regularity of the new background.
* `Label.RChoice.IsThirdLinkRegularTerm`: the data of the third link are regular at the centres of
  `prop:chain-real`, at the fields of a term.
* `ParameterConstants.TubeSetting.HasBodyCentreTerms`: they hold at the terms of a run, where the
  Wilson part has its value.
* `PreCouplingConstants.ExistsChoice`: there are constants chosen before `γ` with the prescriptions
  of [WL] `app:constants` and a given property.
* `MinimiserConstants.BoxConstants.HasBodyCentreRuns`: there are the runs with the hypotheses of
  `lem:wilson-tail` (`MinimiserConstants.BoxConstants.HasWilsonTailRuns`), and these centres at
  their terms.

## Main statements

* `ParameterConstants.TubeSetting.exists_hasBodyCentreTerms`: at given numbers of the run.
* `ZeroCouplingSetting.exists_eventually_hasBodyCentreRuns`: at the settings of the construction,
  where `a_⋆` is chosen after `M`.

## Implementation notes

The radius `C_dε` of the links is one for the three configurations of the chain.  The value of the
Wilson part needs it large against the constants of the data, and the first two configurations need
`B₆C_dε` small.  Both are possible with the numbers of the chain for the factor `(1 + B₆)A`
(`MinimiserConstants.IsChainDataNumbers.exists_ε_le`).

This `ε` belongs to the centres, at the new background.  It is not the bound of the plaquettes of a
pair (`2ρ_{0,n}` in `lem:component-hypotheses`), which enters the error `η_c` of
`prop:wilson-local-complex`.

The constants `t` and `t_Λ` of the reference field are multiples of `α'` and `Mα'` for every number
`α' ≤ B₃ε₁` with `U_n ∈ 𝔘(α')`.  At `α' = B₃ε₁`, which is a multiple of `a_⋆`, they do not tend to
zero with `γ`.  They are summands of the number `ς` of `eq:second-smallness`, and
`lem:component-hypotheses`(ii) needs `Mς` small against `a_⋆`.  In the Core this is so because the
plaquettes of `U_n` have the bound (E1) of `def:evaluation-pairs`, with which one can take
`α' = 2L²B₃ρ` (`Label.RChoice.ChainHyp.restrict_mem_regularFields_of_plaqDev_le`), and along the
runs the bounds `A_j(U_n) ≤ K_b ε̄_j` of `prop:history-regular`(ii)
(`ParameterConstants.TubeSetting.layerPlaquettesLE_of_chainNewMember_fresh`, with
`Label.RChoice.ChainHyp.restrict_mem_regularFields_of_layerPlaquettesLE`).

## References

* Core, `prop:first-configuration`, `prop:second-configuration`, `lem:box-gauge`,
  `lem:local-reference`, `lem:wilson-part`, `prop:chain-real`, `lem:component-hypotheses`(ii),
  `sec:constants`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### At the fields of a term -/

/-- **The hypotheses of the first two configurations on the reference field hold at the new
background, at the fields of a term** (Core, `prop:first-configuration`,
`prop:second-configuration`), for the data `V` of the label, the block field `Vt`, centres `z` of
the boxes, a transformation `v` into the gauge of the boxes and reference data `W₀`, as in
`RChoice.IsWilsonPartTerm`, the radius `C_dε` of the links, and a number `α`.

Let `V_n` be a field after the operation, `X` a treated component, and `𝒵` a centre of the body with
the centres `z` of the boxes and a chain formed at the new background (`IsNewBackgroundCentre`), as
the centres of `lem:wilson-part` are (`IsNewBackgroundBodyCentre`).  Then `U_n ∈ 𝔘(α)`, and at the
chain with any fields `f` of the component, on the domains `𝖻_X^{∼2}`, `𝖻_X^{∼1}` of the body, with
the centre `(M(U_n), U_n)` of the reference field and numbers `ν` with the bound `B₆` and a radius
of at most `C_dε`:

* for every `α' ≤ α` with `U_n ∈ 𝔘(α')` the hypotheses of `prop:first-configuration` hold with the
  constant `t = C_Rα'`, and those of `prop:second-configuration` with `t` and
  `t_Λ = B_Λ((1 + β_d)/2) M α'`;
* the numbers of the centres are at most `aᵥ` (`ChainCentre.HasSmallNumbers`). -/
def Label.RChoice.IsBodyCentreTerm {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (Kd : BackgroundFieldNumbers) (ε α CR : ℝ) (BΛ : ℝ → ℝ) (aᵥ : ℝ)
    (v : Site C.size → G.carrier) (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
  ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated →
  ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}, 𝒵.box = z →
  ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε
    ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
    (ρ.boxesBackground 𝔫 R s P Vt) Vn (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) 𝒵.chain →
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) 𝒵.chain.base ∈ regularFields
    (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α ∧
  ∀ (f : ComponentFields C n P.toOperationParams G) {ν : FlowNumbers},
  ν.a₀v = 𝔫.cubeTest.a₀v → ν.a₁v = 𝔫.cubeTest.a₁v → ν.radius ≤ Kd.Cd * ε → ν.bound = Kd.B₆ →
  -1 < ν.βd → ν.βd < 1 →
  (∀ {α' : ℝ}, 0 ≤ α' → α' ≤ α →
    SupportField.restrict (ℓ.chainNewSupport ρ.treated) 𝒵.chain.base ∈ regularFields
      (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α' →
    hρ.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box
      ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩ (𝒵.chainAt f)
        (CR * α') ∧
    hρ.IsSecondCentre hL 𝔫 R s ν (ℓ.bodyCubes X 1) 𝒵.box
      ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩ (𝒵.chainAt f)
        (CR * α') (BΛ ((1 + ν.βd) / 2) * (C.M * α'))) ∧
  (𝒵.chainAt f).HasSmallNumbers
    ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩ ν.a₀v aᵥ

/-- **The data of the third link are regular at the centres of the body over the new background, at
the fields of a term** (Core, `def:chain-pair`(v), `prop:chain-real`), with the number `ε` of the
links, for the data and the centres of `IsBodyCentreTerm`: at every field `V_n` after the operation,
every treated component `X`, every continuation of the new background and every centre `𝒵` of the
body there (`IsNewBackgroundBodyCentre`).  So `ε` can be the number `ε_⋆` of the configuration `c₁`
in `lem:component-hypotheses`(ii). -/
def Label.RChoice.IsThirdLinkRegularTerm {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (Kd : BackgroundFieldNumbers) (ε ε' : ℝ) (v : Site C.size → G.carrier)
    (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
  ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated → ∀ {U : GField G C.size}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
  IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε'
    ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
    (ρ.boxesBackground 𝔫 R s P Vt) Vn U X 𝒵 →
  IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
    (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
    (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams (ℓ.bodyDomain X 0) 𝒵.chain).data ε

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-! ### Along a run -/

/-- **`lem:wilson-part` along a run gives `prop:chain-regular`** (Core): the terms at which the
Wilson part has its value are terms at which the chain is regular. -/
theorem HasWilsonPartTerms.hasChainRegularTerms {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers} {B₃ Cϑ Cp Cα C₀ : ℝ}
    {α₁ : ℕ → ℝ} (H : S.HasWilsonPartTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁) :
    S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ := by
  intro β x hx n hn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, h, -⟩ := H β x hx hn t ht hρ hy
  exact ⟨z, v, W₀, h⟩

/-- **The hypotheses of the first two configurations on the reference field along a run** (Core,
`prop:first-configuration`, `prop:second-configuration`, `lem:wilson-part`): at every history `x` of
the tube and every order `n < k`, for every term `t` of `F_{n+1} T ϱ^h_n`, every choice `ρ` of small
and old components, all isometries `R` of the boxes and every field at which the integrand of
`τ_{t,𝒳}` does not vanish, there are centres `z` of the boxes, a transformation `v` into the gauge
of the boxes, reference data `W₀` and radii `ε ≥ ε₀`, `ε'` with `C'_dε, C'_dε' ≤ a^v_1`, with which

* `prop:chain-regular` holds, with `ε₁ = α₀ = C₀a_⋆`;
* the Wilson part of every treated component has its value at the new background, for all cutoffs
  `φ` of the coupling function (`Label.RChoice.IsWilsonPartTerm`);
* the data of the third link are regular with `ε` at the centres of the body
  (`Label.RChoice.IsThirdLinkRegularTerm`);
* the new background is in `𝔘(B₃ε₁)`, and the hypotheses of the two propositions on the reference
  field hold at it, with the constants `t = C_Rα'` and `t_Λ = B_Λ((1 + β_d)/2) M α'` for every
  `α' ≤ B₃ε₁` for which it is in `𝔘(α')` (`Label.RChoice.IsBodyCentreTerm`).

So they hold at one centre of the body, that of `lem:wilson-part`.  The bound `ε₀` does not depend
on the history, the order, the term or the fields, so that with `ν.radius ≤ C_dε₀` the numbers `ν`
can be the same everywhere. -/
def HasBodyCentreTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (B₃ Cϑ Cp Cα C₀ : ℝ)
    (α₁ : ℕ → ℝ) (CR : ℝ) (BΛ : ℝ → ℝ) (aᵥ ε₀ : ℝ) : Prop :=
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
      ∃ ε ε' : ℝ, ε₀ ≤ ε ∧ Kd.Cd' * ε ≤ 𝔇.c.minimiser.a₁v ∧ Kd.Cd' * ε' ≤ 𝔇.c.minimiser.a₁v ∧
        (∀ φ : ℕ → Site S.cubeSystem.size → ℝ, Label.RChoice.IsWilsonPartTerm hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) φ
          Kd Kc (C₀ * (𝔇.op (n + 1)).aStar) (α₁ (n + 1)) ε ε' v W₀) ∧
        Label.RChoice.IsThirdLinkRegularTerm hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) Kd ε
          ε' v W₀ ∧
        Label.RChoice.IsBodyCentreTerm hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) Kd ε
          (𝔇.c.minimiser.B₃ * (C₀ * (𝔇.op (n + 1)).aStar)) CR BΛ aᵥ v W₀

/-- **The hypotheses of the first two configurations on the reference field along the runs, at given
numbers** (Core, `prop:first-configuration`, `prop:second-configuration`, `lem:box-gauge`): there
are `m₀`, `c₀ > 0`, `A ≥ 1`, `c_Λ > 0` and `B_Λ`, depending on `G`, `r_G` and `L`, with the
following property.  Let run data have the numbers of the chain for `c₀`, the factor `(1 + B₆)A` and
a factor `C₁ ≥ C₀ ≥ 2B₃` (`HasChainNumbers`), with `C'_d ≥ 15N`, and the numbers for the centres of
a component (`HasBodyCentreNumbers`) with `c_R` and `C_R` those of `lem:local-reference`(i), and
let `prop:chain-regular` and the bound `C₁a_⋆` of the third link hold at its terms.  Then the
hypotheses of the two propositions hold at the terms, with the value of the Wilson part, and the
number `c` of the chain is a lower bound of the radii `ε`. -/
theorem exists_hasBodyCentreTerms [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c₀ A cΛ : ℝ) (BΛ : ℝ → ℝ), 0 < c₀ ∧ 1 ≤ A ∧ 0 < cΛ ∧ (∀ β, 0 ≤ BΛ β) ∧
      ∀ {PC : ParameterConstants L} {S : PC.TubeSetting}
      {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {c a B₃ Cϑ Cp Cα C₀ C₁ cR CR aᵥ : ℝ}, 𝔇.c.r = r → 15 * N ≤ Kd.Cd' →
      2 * 𝔇.c.minimiser.B₃ ≤ C₀ → C₀ ≤ C₁ →
      S.HasChainNumbers 𝔇 Kd Kc c₀ ((1 + Kd.B₆) * A) c a C₁ →
      S.HasBodyCentreNumbers 𝔇 m₀ cΛ cR aᵥ C₀ →
      𝔇.c.minimiser.IsLocalReferenceConstants 𝔇.c.hG 𝔇.c.eMc cR CR →
      S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ →
      S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
      S.HasBodyCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) CR BΛ aᵥ c := by
  obtain ⟨c₁, A₁, hc₁, hA₁, Hreal⟩ := Label.RChoice.exists_isChainRealTerm (G := G) hr L
  obtain ⟨c₂, A₂, hc₂, hA₂, Hpart⟩ := Label.RChoice.exists_isWilsonPartTerm (G := G) hr L
  obtain ⟨m₀, c₃, A₃, cΛ, BΛ, hc₃, hA₃, hcΛ, hBΛ, Hcentre⟩ :=
    Label.RChoice.exists_isFirstCentre_isSecondCentre_of_boxGauge (G := G) hr
      G.lieInput_of_compactSpace hL
  obtain ⟨c₄, A₄, hc₄, hA₄, Hlink⟩ :=
    Label.RChoice.IsChainRegularTerm.exists_isRegularData_thirdLink (G := G) hr L
  refine ⟨m₀, min (min (min c₁ c₂) c₃) c₄, max (max (max A₁ A₂) A₃) A₄, cΛ, BΛ, by positivity,
    le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hA₁)), hcΛ, hBΛ, ?_⟩
  intro PC S 𝔇 Kd Kc c a B₃ Cϑ Cp Cα C₀ C₁ cR CR aᵥ hr' hCd hC₀ hC₁ hN hS hR hreg hthird β x hx n hn
    t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, h⟩ := hreg β x hx hn t ht hρ hy
  obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
  have ha := (𝔇.op (n + 1)).aStar_pos
  have hB₃ := 𝔇.c.minimiser.one_le_B₃
  have hle := mul_le_mul_of_nonneg_right hC₁ ha.le
  have hdata := hN.isChainDataNumbers (n + 1) hn hle hle le_rfl
  obtain ⟨ε, hAε, hε, hε₁, hε₂⟩ := hdata.exists_ε_le hS.a₀v_le
  have hstage := (hN.isStageNumbers x hx (n + 1) hn).toIsStageSetting
  -- the terms of the bound of the chain
  have hC₀' : 0 ≤ C₀ := by linarith
  have hC₁' : 0 ≤ C₁ := hC₀'.trans hC₁
  have hB₆ := Kd.B₆_nonneg
  have hCd₀ := Kd.Cd_nonneg
  have hB₂ := hPN.isPos.B₂_nonneg
  have hCpf := hPN.isPos.Cpf_nonneg
  have hc := hPN.c_pos
  have h₂ : 0 ≤ C₀ * (𝔇.op (n + 1)).aStar := by positivity
  have h₃ : 0 ≤ Kc.B₂ * (Kc.Cpf * (C₀ * (𝔇.op (n + 1)).aStar) + C₁ * (𝔇.op (n + 1)).aStar) := by
    positivity
  have h₄ : 0 ≤ (𝔇.c.minimiser.B₃ + 4) * c := by positivity
  have h₅ : 0 ≤ Kd.B₆ * Kd.Cd * (1 + Kd.B₆) * (C₀ * (𝔇.op (n + 1)).aStar) := by positivity
  have h₆ : Kd.B₆ * Kd.Cd * (1 + Kd.B₆) * (C₀ * (𝔇.op (n + 1)).aStar) ≤
      Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2 * (C₀ * (𝔇.op (n + 1)).aStar) := by
    gcongr
    exact le_self_pow₀ (by linarith) two_ne_zero
  have hB₃ε : 0 ≤ 𝔇.c.minimiser.B₃ * (C₀ * (𝔇.op (n + 1)).aStar) := by positivity
  have hbound {A' q : ℝ} (hA' : A' ≤ max (max (max A₁ A₂) A₃) A₄) (hA₀ : 1 ≤ A') (hq : q ≤
      (𝔇.c.minimiser.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * (C₀ * (𝔇.op (n + 1)).aStar) +
        C₀ * (𝔇.op (n + 1)).aStar +
        Kc.B₂ * (Kc.Cpf * (C₀ * (𝔇.op (n + 1)).aStar) + C₁ * (𝔇.op (n + 1)).aStar) +
        (𝔇.c.minimiser.B₃ + 4) * c) : A' * q ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_left hq (by linarith))
      ((mul_le_mul_of_nonneg_right hA' ?_).trans hAε)
    rw [add_mul]
    linarith
  have hN₁ : 𝔇.c.minimiser.B₃ * 𝔇.c.minimiser.a₁v ≤ min c₁ c₂ :=
    hPN.B₃_mul_a₁v_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hA₁₂ : max A₁ A₂ ≤ max (max (max A₁ A₂) A₃) A₄ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hreal : Label.RChoice.IsChainRealTerm hρ 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) Kd Kc
      (C₀ * (𝔇.op (n + 1)).aStar) (C₁ * (𝔇.op (n + 1)).aStar) ε v W₀ :=
    Hreal rfl hr' n.succ_ne_zero (mul_pos two_pos ha)
    (mul_le_mul_of_nonneg_right (by linarith) ha.le)
    (by rw [← mul_assoc, mul_comm _ (2 : ℝ)]; exact mul_le_mul_of_nonneg_right hC₀ ha.le)
    (by positivity) h (hthird β x hx hn t ht hρ hy h)
    (hPN.toIsChainNumbers.of_B₃_mul_a₁v_le
      (hN₁.trans (min_le_left _ _))) hstage hdata.isSmall
    (hbound ((le_max_left _ _).trans hA₁₂) hA₁ le_rfl) hε
  have hε₀ : c ≤ ε := (le_mul_of_one_le_left hc.le hA₁).trans
    (hbound ((le_max_left _ _).trans hA₁₂) hA₁ (by
      have h₇ : 0 ≤ (𝔇.c.minimiser.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) *
        (C₀ * (𝔇.op (n + 1)).aStar) := by positivity
      nlinarith))
  have hlink : Label.RChoice.IsThirdLinkRegularTerm hρ 𝔇.hL
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.toBlock y) (t.data y) Kd ε ε v
      W₀ := fun hVn _ hX _ _ H𝒵 ↦
    Hlink rfl hr' n.succ_ne_zero (mul_pos two_pos ha)
      (mul_le_mul_of_nonneg_right (by linarith) ha.le)
      (by rw [← mul_assoc, mul_comm _ (2 : ℝ)]; exact mul_le_mul_of_nonneg_right hC₀ ha.le)
      (by positivity) h (hthird β x hx hn t ht hρ hy h)
      (hPN.toIsChainNumbers.of_B₃_mul_a₁v_le (hPN.B₃_mul_a₁v_le.trans (min_le_right _ _))) hCd
      hstage hdata.isSmall (hbound (le_max_right _ _) hA₄ le_rfl) hε hVn hX H𝒵
  refine ⟨z, v, W₀, h, ε, ε, hε₀, hε, hε, Hpart rfl hr' h (hPN.toIsChainNumbers.of_B₃_mul_a₁v_le
    (hN₁.trans (min_le_right _ _))) hstage hdata.isSmall
      (hbound ((le_max_right _ _).trans hA₁₂) hA₂ (by rw [add_mul]; linarith)) hε hreal, hlink, ?_⟩
  intro Vn hVn X hX 𝒵 hbox hchain
  have hmin := (h.chainHyp hdata.isSmall hVn).isOfMinimiser
  refine ⟨(h.chainHyp hdata.isSmall hVn).restrict_mem_regularFields_of_eq_chainNewMember
    hstage.minimiserSetting.isMinimalOrbit hchain.restrict_base,
    fun f {ν} hν₀ hν₁ hνr hνb hβ hβ₁ ↦ ?_⟩
  have ha₀ : ν.a₀v = 𝔇.c.minimiser.a₀v := hν₀.trans hmin.a₀v_eq
  obtain ⟨-, H⟩ := Hcentre rfl hS.le_eM (hS.L_le_R _ hn) hr' h
    (hPN.toIsChainNumbers.of_B₃_mul_a₁v_le
      (hPN.B₃_mul_a₁v_le.trans ((min_le_left _ _).trans (min_le_right _ _)))) hCd hstage
    hdata.isSmall hR (hbound ((le_max_right _ _).trans (le_max_left _ _)) hA₃
      (by rw [add_mul, add_mul]; linarith)) hε ha₀
    (hν₁.trans hmin.a₁v_eq) hνr hνb hβ hβ₁ hVn hX hbox hchain
  exact ⟨fun hα hα' ↦ (H f).1 hα (hα'.trans (hS.B₃_mul_le _ hn))
    ((mul_le_mul_of_nonneg_left hα' (Nat.cast_nonneg _)).trans (hS.M_mul_le _ hn)),
    (H f).2 hS.a₀v_le hε₁ hε₂⟩

end ParameterConstants.TubeSetting

/-! ### The choice of the constants -/

variable (G) in
/-- **There are constants chosen before `γ` with the prescriptions of [WL] `app:constants` and a
property `p`** (Core, `sec:constants`): for the exponents `M = L^e` and `M₂ = L^{eM₂}` of the block
sizes and the numbers `M_c = L^{eMc}` and `Q` of a step, for every `C_W ≥ 0`, every bound `ρ₀ > 0`
of `A₁/A₀`, all lower bounds of `A₀`, `A₁` and `C^α_0` and every ratio `λ ≥ 1` of `C^α_1` and
`C^α_0`.  These are the prescriptions of `ZeroCouplingSetting.eventually_exists_fitsStepConstants`,
which says that they can be met. -/
def PreCouplingConstants.ExistsChoice {L : ℕ} (e eM₂ eMc : ℕ) (Q : StepConstants)
    (p : PreCouplingConstants L → Prop) : Prop :=
  ∀ CW : ℝ, 0 ≤ CW → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ a₀ a₁ aα lam : ℝ, 1 ≤ lam →
    ∃ C : PreCouplingConstants L, C.toConstructionExponents = .wl ∧
      C.toConstructionExponents.IsStageZero ∧
      C.A = 2 * G.oneLoopCoefficient * Real.log L ∧ C.δ = C.A / 5 ∧ C.m = e ∧ C.eM₂ = eM₂ ∧
      C.κs = wlCascadeBeta / 30 ∧ C.CW = CW ∧ a₀ ≤ C.A₀ ∧ a₁ ≤ C.A₁ ∧ C.A₁ ≤ ρ₀ * C.A₀ ∧
      aα ≤ C.Cα₀ ∧ C.Cα₁ = lam * C.Cα₀ ∧ C.FitsStepConstants eMc Q ∧ p C

omit [NeZero N] in
/-- A property of the constants chosen before `γ` which follows from another one for the constants
which have the block size `M = L^e` and fit the numbers of a step. -/
theorem PreCouplingConstants.ExistsChoice.mono {L e eM₂ eMc : ℕ} {Q : StepConstants}
    {p q : PreCouplingConstants L → Prop} (h : ExistsChoice G e eM₂ eMc Q p)
    (hpq : ∀ C, C.m = e → C.FitsStepConstants eMc Q → p C → q C) :
    ExistsChoice G e eM₂ eMc Q q := by
  intro CW hCW ρ₀ hρ₀ a₀ a₁ aα lam hlam
  obtain ⟨C, hwl, h₀, hCA, hCδ, hm, h₂, hκ, hCW', hA₀, hA₁, hρ, hα₀, hα₁, hfit, hp⟩ :=
    h CW hCW ρ₀ hρ₀ a₀ a₁ aα lam hlam
  exact ⟨C, hwl, h₀, hCA, hCδ, hm, h₂, hκ, hCW', hA₀, hA₁, hρ, hα₀, hα₁, hfit, hpq C hm hfit hp⟩

/-- **The runs with the centres of a component** (Core, `sec:constants`,
`prop:first-configuration`, `prop:second-configuration`, `lem:box-gauge`; [WL] `app:constants`), for
the exponents `e` and `eM₂` of the block sizes `M` and `M₂`, numbers `Q` of a step, numbers of the
box and of the chain, and the constants `C_R`, `B_Λ` and `aᵥ` of the reference field: there is
`a_∘ > 0`, and then constants `C` chosen before `γ` (`PreCouplingConstants.ExistsChoice`), such that
for `0 < a_⋆ ≤ a_∘` and all small `γ`

* there are run data of the construction with the hypotheses of `lem:wilson-tail` at their terms
  (`MinimiserConstants.BoxConstants.HasWilsonTailRuns`);
* at the terms of all run data with these numbers, and so of the former, the hypotheses of the first
  two configurations on the reference field hold (`TubeSetting.HasBodyCentreTerms`), on the tori
  which admit the step `k`, with the bound `aᵥ` of the numbers of the centres. -/
def MinimiserConstants.BoxConstants.HasBodyCentreRuns {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (b : K.BoxConstants hr hG eMc) (e eM₂ : ℕ)
    (Q : StepConstants) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ A c a C₂₄ C₀ C₁ CR : ℝ) (BΛ : ℝ → ℝ) (aᵥ : ℝ) : Prop :=
  ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
    ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
      b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G) {M₀ : ℝ}
        {B₃ Cϑ Cp Cα : ℝ}, 𝔇.HasPreCouplingNumbers K eMc Q.O →
        𝔇.c.HasOperationNumbers M₀ aStar → S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
        S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
        S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ →
          S.HasBodyCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) CR BΛ aᵥ c

/-- **The numbers of `lem:local-reference`(i) exist at the settings of the construction** (Core,
`sec:constants`): at the settings `P`, for every block size `M_c` with the first condition of
`eq:layer-condition`, which the numbers of a step satisfy. -/
theorem ZeroCouplingSetting.eventually_exists_isLocalReferenceConstants (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) :
    ∀ᶠ P in wlRegime G L, ∀ eMc : ℕ, L * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ eMc →
      ∃ cR CR : ℝ, P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR := by
  by_cases hL : 28 ≤ L
  · exact eventually_of_orbitRegime (Q := fun _ _ K ↦ ∀ eMc : ℕ, L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc →
      ∃ cR CR : ℝ, K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR) fun _ hr ↦
      (MinimiserConstants.eventually_exists_isLocalReferenceConstants hr
        G.lieInput_of_compactSpace hL).mono
          fun _ ⟨_, _, _, _, _, _, h⟩ eMc heMc ↦ ⟨_, _, h eMc heMc⟩
  · -- a setting has `L ≥ 49`
    exact .of_forall fun P ↦ absurd P.twentyEight_le_L hL

/-- **All the choices of the constants for the centres of a component can be made together** (Core,
`sec:constants`, `prop:first-configuration`, `prop:second-configuration`, `lem:box-gauge`; [WL]
`app:constants`): the choices of `ZeroCouplingSetting.eventually_exists_hasWilsonTailRuns`, where
the bound `a_∘` of `a_⋆` is chosen after the block size `M = L^e` of the setting and the numbers
`c_R`, `C_R` of `lem:local-reference`(i).  For a simple group there is a function `B_Λ(r_G, β)`
such that for every function `aᵥ > 0` of the log radius, at the settings `P` of the construction,
there are the runs with the centres of a component
(`MinimiserConstants.BoxConstants.HasBodyCentreRuns`)

* for some `C_R ≥ 0`, by `lem:local-reference`(i)
  (`MinimiserConstants.eventually_exists_isLocalReferenceConstants`);
* for the number `C_R` of any numbers with which `lem:local-reference`(i) holds.

So the conditions `M ≥ L^{m₀}`, `R_n ≥ L` and `M B₃ε₁ ≤ c_Λ` of `lem:box-gauge` are met by the
choice of the constants.  The constant `c₀` of the chain and the rate of `lem:old-tests` are below
any given positive bounds `cMax` and `δ₀`, and the block size `M_c` is beyond any given bound `f₀`,
so that other results on these numbers can be used with them. -/
theorem ZeroCouplingSetting.exists_eventually_hasBodyCentreRuns (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) :
    ∃ BΛ : ℝ → ℝ → ℝ, (∀ r, G.IsLogRadius r → ∀ β, 0 ≤ BΛ r β) ∧
    ∀ {aᵥ : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < aᵥ r) →
    ∀ {cMax : ℝ → ℝ}, (∀ r, G.IsLogRadius r → 0 < cMax r) →
    ∀ (f₀ : (Σ r, MinimiserConstants G r L) → ℕ) {δ₀ : (Σ r, MinimiserConstants G r L) → ℝ},
    (∀ σ, 0 < δ₀ σ) → ∀ᶠ P in wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants)
      (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
      (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (c₀ A c a C₂₄ C₀ C₁ : ℝ),
      c₀ ≤ cMax P.r ∧ f₀ ⟨P.r, P.K⟩ ≤ eMc ∧ Q.O.δ₂ ≤ δ₀ ⟨P.r, P.K⟩ ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧ 0 < c ∧
      15 * N ≤ Kd.Cd' ∧ 1 ≤ C₂₄ ∧ 2 * P.K.B₃ ≤ C₀ ∧ C₀ ≤ C₁ ∧
      (∃ CR : ℝ, 0 ≤ CR ∧
        b.HasBodyCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r) (aᵥ P.r)) ∧
      ∀ {cR CR : ℝ}, P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR →
        b.HasBodyCentreRuns P.e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR (BΛ P.r) (aᵥ P.r) := by
  by_cases hL : 5 ≤ L
  swap
  · exact ⟨0, fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ .of_forall fun P ↦
      absurd ((by norm_num : 5 ≤ 28).trans P.twentyEight_le_L) hL⟩
  choose! m₀ c₀ A cΛ BΛ hc₀ hA hcΛ hBΛ Hterms using fun r (hr : G.IsLogRadius r) ↦
    ParameterConstants.TubeSetting.exists_hasBodyCentreTerms (G := G) hr hL
  refine ⟨BΛ, hBΛ, fun {aᵥ} haᵥ {cMax} hcMax f₀ {δ₀} hδ₀ ↦ ?_⟩
  filter_upwards [eventually_exists_hasWilsonTailRuns G hsimple L
      (c₀ := fun r ↦ min (c₀ r) (cMax r)) (fun r hr ↦ lt_min (hc₀ r hr) (hcMax r hr))
      (A₀ := fun r Kd ↦ (1 + Kd.B₆) * A r) (fun r hr Kd ↦
        mul_pos (by linarith [Kd.B₆_nonneg]) (one_pos.trans_le (hA r hr))) f₀ hδ₀,
    eventually_hasBodyCentreNumbers (G := G) (L := L) m₀ hcΛ haᵥ,
    eventually_exists_isLocalReferenceConstants G L]
    with P ⟨eMc, eM₂, Q, b, Kd, Kc, c, a, C₂₄, C₀, C₁, hf, hδ, hQ, hc, hCd, hC₂₄, hC₀, hC₁, aCirc,
      ha, H⟩ Hnum Href
  have H' {cR CR : ℝ} (hR : P.K.IsLocalReferenceConstants G.lieInput_of_compactSpace eMc cR CR) :
      b.HasBodyCentreRuns P.e eM₂ Q Kd Kc (min (c₀ P.r) (cMax P.r)) ((1 + Kd.B₆) * A P.r) c a C₂₄
        C₀ C₁ CR (BΛ P.r) (aᵥ P.r) := by
    -- `a_⋆` is small after `M` and `c_R`
    obtain ⟨a₂, ha₂, Hnum⟩ := Hnum C₀ hR.pos
    refine ⟨min aCirc a₂, lt_min ha ha₂, PreCouplingConstants.ExistsChoice.mono H
      fun C hm _ H aStar ha₀ ha' ↦ ⟨H aStar ha₀ (ha'.trans (min_le_left _ _)), ?_⟩⟩
    filter_upwards [Hnum C hm (eMc := eMc) (O := Q.O) ha₀ (ha'.trans (min_le_right _ _))]
      with γ Hγ hγ S 𝔇 M₀ B₃ Cϑ Cp Cα hnum hop hch hthird hreg
    have hS := Hγ hγ S 𝔇 hnum hop
    refine Hterms P.r P.isLogRadius hnum.r_eq hCd ?_ hC₁ (hch.mono (min_le_left _ _)
      (mul_nonneg (by linarith [Kd.B₆_nonneg]) (one_pos.trans_le (hA _ P.isLogRadius)).le) le_rfl)
        hS ?_ hreg hthird
    · exact hnum.transport (p := fun _ _ K _ _ ↦ 2 * K.B₃ ≤ C₀) (hr := P.isLogRadius) hC₀
    · exact hnum.transport (p := fun _ _ K eMc _ ↦ K.IsLocalReferenceConstants _ eMc cR CR)
        (hr := P.isLogRadius) hR
  obtain ⟨cR, CR, hR⟩ := Href eMc hQ.L_mul_R₂_add_one_mul_M₁_le
  exact ⟨eMc, eM₂, Q, b, Kd, Kc, min (c₀ P.r) (cMax P.r), (1 + Kd.B₆) * A P.r, c, a, C₂₄, C₀, C₁,
    min_le_right _ _, hf, hδ, hQ, hc, hCd, hC₂₄, hC₀, hC₁, ⟨CR, hR.nonneg, H' hR⟩, H'⟩

end CoreLean.WilsonLoop
