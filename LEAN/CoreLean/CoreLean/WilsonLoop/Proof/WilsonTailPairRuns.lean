module

public import CoreLean.WilsonLoop.Core.WilsonTailAtConstructionPairs
public import CoreLean.WilsonLoop.Proof.WilsonTailCentreRuns

/-!
# The Wilson tail at the real pairs over the new background, along the runs

`lem:component-hypotheses`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the
hypotheses of `lem:wilson-tail` hold at the real pairs of `𝔈_n(Y; θρ)`.
`MinimiserConstants.IsWilsonTailBound` has this for the pairs over a gauge field `U` at which there
are centres of the body with the conditions `Label.AreSmallOld.IsWilsonTailCentreAt`, and
`ParameterConstants.TubeSetting.HasWilsonTailCentreTerms` gives such centres at the new background
`U_n` of the terms on which an operation of a run acts.  This file joins the two, for the pairs
whose base has the gauge field `U_n`.

## Main definitions

* `Label.RChoice.IsWilsonTailPairTerm`: there are centres with which they hold at the pairs over the
  new background, at the fields of a term.
* `ParameterConstants.TubeSetting.HasWilsonTailPairTerms`: so at the terms of a run.

## Main statements

* `Label.RChoice.IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_restrict`: they hold at the
  pairs over the restriction of the new background continued by `1`.
* `IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_bodyDomain`: the restriction of the
  new background itself to the Core's `𝖻_X^{∼3}`.
* `MinimiserConstants.IsWilsonTailConstants.exists_eventually_hasWilsonTailPairTerms`: from the
  centres at the terms of the runs, for small `γ`, at given numbers.
* `MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns.exists_hasWilsonTailPairRuns`: for the
  runs of `ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns`.

## Implementation notes

* **The base of the pair.**  A pair on `Y ⊇ 𝖻_X^{∼2}` has a gauge field `U` on the bonds of `Y`.
  The chain of the body is formed at the new background on its whole support `W⁺ ∪ 𝒵`
  (`Label.chainNewSupport`), which `Y` need not contain.  So the centres are formed at a gauge field
  `U₀` of the torus which is `U` on the bonds of `Y` and `U_n` on this support.  The pair, and the
  averages which the Wilson part takes of it, read `U₀` in `Y` only.  For the restriction of `U_n`
  to the Core's `Y = 𝖻_X^{∼3}`, `U₀` is `U_n` continued by `1`
  (`Label.RChoice.IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_restrict`).
* **The numbers.**  The numbers `Kd`, `ν`, `ϑ₁`, `aᵥ`, `c₉` and `B₈` are the same in the two parts.
  `aᵥ` depends on `G`, `r_G` and `L` only and comes first; `ν` and `ϑ₁` are chosen after the numbers
  of the chain, and the centres exist for all of them with a radius of at most `C_dc` and
  `|β_d| < 1`.
* **What is assumed of the pair** beyond the conditions of `𝔈_n(Y; θρ)` is
  `Label.AreSmallOld.IsWilsonTailArgumentAt`, by `prop:membership-operation` and
  `lem:argument-admissible` in the Core.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-tail`, `def:evaluation-pairs`,
  `lem:argument-admissible`, `prop:membership-operation`, `sec:constants`.
-/

@[expose] public section

open Filter Finset

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### At the fields of a term -/

/-- **The hypotheses of `lem:wilson-tail` hold at the real pairs over the new background, at the
fields of a term** (Core, `lem:component-hypotheses`(ii)), for the data `V` of the label, centres
`z` of the boxes, a transformation `v` into the gauge of the boxes and the numbers of
`RChoice.IsWilsonTailCentreTerm`, with `C₂₄`, `C₃`, `c` and the bound `β` of the plaquettes.

At every field `V_n` after the operation at which its tests pass, every treated component `X`, every
`Y ⊇ 𝖻_X^{∼2}`, every gauge field `U₀` which is the new background `U_n` on the support `W⁺ ∪ 𝒵` of
the chain, and the fields `f` of the component there, there is a centre `𝒵` of the body with the
conditions `Label.AreSmallOld.IsWilsonTailCentreAt` at `U₀`, with which these hypotheses hold at the
real pairs over the restriction `U` of `U₀` to `Y` (`Label.AreSmallOld.HasWilsonTailAtRealPairs`).

The Core takes the pairs on `Y = 𝖻_X^{∼3}`, over the restriction of `U_n`
(`IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_restrict`). -/
def Label.RChoice.IsWilsonTailPairTerm {r : ℝ} {L : ℕ} {S : ParameterSystem} {n : ℕ}
    {ℓ : Label S.toCubeSystem n} (c' : DensityConstants S.toCubeSystem G) {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld (c'.op n).toOperationParams) (hL : 28 ≤ S.L)
    (𝔫 : StageNumbers S.toCubeSystem G)
    (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (c₉ B₈ : ℝ)
    (z : Finset (S.pi n ℓ.ord_le).Idx → BoxPairCentre S.toCubeSystem n G)
    (V : Data G S.toScales) (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (Kd : BackgroundFieldNumbers) (ν : FlowNumbers) (C₂₄ C₃ ϑ₁ aᵥ c ε εs α CR β : ℝ) (BΛ : ℝ → ℝ)
    (v : Site S.size → G.carrier) : Prop :=
  ∀ {Vn : GField G (S.cellNum n)},
  ρ.IsTestedOperationField c' 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V Vn →
  ∀ {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {Y : Finset (Site S.size)},
  ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G S.size} {U : SupportField G Y},
  SupportField.restrict Y U₀ = U →
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData (c'.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  ∀ {f : Finset (S.pi n ℓ.ord_le).Idx →
    ComponentFields S.toCubeSystem n (c'.op n).toOperationParams G},
  f X = (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v) U₀ →
  ∃ 𝒵 : ℓ.BodyCentre (c'.op n).toOperationParams G 𝔫.cubeTest.hG,
    hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs (CR * α)
      (BΛ ((1 + ν.βd) / 2) * (S.M * α)) ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩
      ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩ U₀ ∧
    hρ.HasWilsonTailAtRealPairs hL 𝔫 R X 𝒵 f K hr Kd ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c ε (CR * α)
      (BΛ ((1 + ν.βd) / 2) * (S.M * α)) β ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩
      ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩ U

/-- **The hypotheses of `lem:wilson-tail` hold at the real pairs over the restriction of the new
background** (Core, `lem:component-hypotheses`(ii)): the property
`Label.RChoice.IsWilsonTailPairTerm` for the restriction to `Y ⊇ 𝖻_X^{∼2}` of `U_n` continued by `1`
off `W⁺ ∪ 𝒵`. This is the restriction of `U_n` itself when `Y ⊆ W⁺ ∪ 𝒵`. The centres are formed
at this continuation, with reference centre `(M(U_n), U_n)`. -/
theorem Label.RChoice.IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_restrict {r : ℝ} {L : ℕ}
    {S : ParameterSystem} {n : ℕ} {ℓ : Label S.toCubeSystem n}
    {c' : DensityConstants S.toCubeSystem G} {ρ : ℓ.RChoice}
    {hρ : ρ.TreatsSmallOld (c'.op n).toOperationParams} {hL : 28 ≤ S.L}
    {𝔫 : StageNumbers S.toCubeSystem G}
    {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {c₉ B₈ : ℝ}
    {z : Finset (S.pi n ℓ.ord_le).Idx → BoxPairCentre S.toCubeSystem n G} {V : Data G S.toScales}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {Kd : BackgroundFieldNumbers}
    {ν : FlowNumbers} {C₂₄ C₃ ϑ₁ aᵥ c ε εs α CR β : ℝ} {BΛ : ℝ → ℝ} {v : Site S.size → G.carrier}
    (h : IsWilsonTailPairTerm c' hρ hL 𝔫 R c₉ B₈ z V K hr Kd ν C₂₄ C₃ ϑ₁ aᵥ c ε εs α CR β BΛ v)
    {Vn : GField G (S.cellNum n)}
    (hVn : ρ.IsTestedOperationField c' 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V Vn)
    {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {Y : Finset (Site S.size)}
    (hY : ℓ.bodyDomain X 2 ⊆ Y) {Un : SupportField G (ℓ.chainNewSupport ρ.treated)}
    (hUn : Un = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData (c'.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn)
    {f : Finset (S.pi n ℓ.ord_le).Idx →
      ComponentFields S.toCubeSystem n (c'.op n).toOperationParams G}
    (hf : f X = (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v)
      (Un.extend 1)) {Zr : MinimiserCentre G S.toScales}
    (hZr : Zr = ⟨Data.averages 𝔫.cubeTest.hr (Un.extend 1), Un.extend 1, Kd.Cd * εs, Kd.B₆⟩) :
    ∃ 𝒵 : ℓ.BodyCentre (c'.op n).toOperationParams G 𝔫.cubeTest.hG,
      hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs (CR * α)
        (BΛ ((1 + ν.βd) / 2) * (S.M * α)) Zr Zr (Un.extend 1) ∧
      hρ.HasWilsonTailAtRealPairs hL 𝔫 R X 𝒵 f K hr Kd ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c ε (CR * α)
        (BΛ ((1 + ν.βd) / 2) * (S.M * α)) β Zr Zr (SupportField.restrict Y (Un.extend 1)) :=
  hZr ▸ h hVn hX hY rfl ((SupportField.restrict_extend 1 Un).trans hUn) hf

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The restriction of any continuation of the new background to the body** (Core,
`def:wilson-part`) is the restriction of the background itself, through three enlargements. -/
theorem Label.AreSmallOld.restrict_bodyDomain_extend {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {k : ℕ} (hk : k ≤ 3) (Un : SupportField G (ℓ.chainNewSupport 𝒳)) (B : GField G C.size) :
    SupportField.restrict (ℓ.bodyDomain X k) (Un.extend B) =
      Finset.restrict₂ (π := fun _ ↦ G.carrier)
        (bondsIn_mono (h𝒳.bodyDomain_subset_chainNewSupport hX hk)) Un :=
  funext fun b ↦ SupportField.extend_of_mem _ _
    (bondsIn_mono (h𝒳.bodyDomain_subset_chainNewSupport hX hk) b.2)

/-- **The real pairs on `𝖻_X^{∼3}`** (Core, `lem:component-hypotheses`(ii)) over the restriction
of the new background itself. The domain lies in `W⁺ ∪ 𝒵` by
`Label.AreSmallOld.bodyDomain_subset_chainNewSupport`. The plaquette bound is `β` in the units
of the layers outside `W_h`, with `β = 2L²B₃a_⋆` along the runs. -/
theorem Label.RChoice.IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_bodyDomain
    {r : ℝ} {L : ℕ} {S : ParameterSystem} {n : ℕ} {ℓ : Label S.toCubeSystem n}
    {c' : DensityConstants S.toCubeSystem G} {ρ : ℓ.RChoice}
    {hρ : ρ.TreatsSmallOld (c'.op n).toOperationParams} {hL : 28 ≤ S.L}
    {𝔫 : StageNumbers S.toCubeSystem G}
    {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {c₉ B₈ : ℝ}
    {z : Finset (S.pi n ℓ.ord_le).Idx → BoxPairCentre S.toCubeSystem n G} {V : Data G S.toScales}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {Kd : BackgroundFieldNumbers}
    {ν : FlowNumbers} {C₂₄ C₃ ϑ₁ aᵥ c ε εs α CR β : ℝ} {BΛ : ℝ → ℝ} {v : Site S.size → G.carrier}
    (h : IsWilsonTailPairTerm c' hρ hL 𝔫 R c₉ B₈ z V K hr Kd ν C₂₄ C₃ ϑ₁ aᵥ c ε εs α CR β BΛ v)
    {Vn : GField G (S.cellNum n)}
    (hVn : ρ.IsTestedOperationField c' 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V Vn)
    {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    {Un : SupportField G (ℓ.chainNewSupport ρ.treated)}
    (hUn : Un = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData (c'.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn)
    {f : Finset (S.pi n ℓ.ord_le).Idx →
      ComponentFields S.toCubeSystem n (c'.op n).toOperationParams G}
    (hf : f X = (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v)
      (Un.extend 1)) {Zr : MinimiserCentre G S.toScales}
    (hZr : Zr = ⟨Data.averages 𝔫.cubeTest.hr (Un.extend 1), Un.extend 1, Kd.Cd * εs, Kd.B₆⟩) :
    ∃ 𝒵 : ℓ.BodyCentre (c'.op n).toOperationParams G 𝔫.cubeTest.hG,
      hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs (CR * α)
        (BΛ ((1 + ν.βd) / 2) * (S.M * α)) Zr Zr (Un.extend 1) ∧
      hρ.HasWilsonTailAtRealPairs hL 𝔫 R X 𝒵 f K hr Kd ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ c ε (CR * α)
        (BΛ ((1 + ν.βd) / 2) * (S.M * α)) β Zr Zr (Finset.restrict₂ (π := fun _ ↦ G.carrier)
          (bondsIn_mono (hρ.bodyDomain_subset_chainNewSupport hX le_rfl)) Un) := by
  rw [← hρ.restrict_bodyDomain_extend hX le_rfl Un 1]
  exact h.exists_hasWilsonTailAtRealPairs_restrict hVn hX (Label.bodyDomain_mono (Nat.le_succ 2))
    hUn hf hZr

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-! ### Along a run -/

/-- **The hypotheses of `lem:wilson-tail` hold at the real pairs over the new backgrounds of a run**
(Core, `lem:component-hypotheses`(ii)), for the numbers of `HasWilsonTailCentreTerms` with `C₂₄`,
`C₃` and `c'`: at every history `x` of the tube and every order `n < k`, for every term `t` of
`F_{n+1} T ϱ^h_n`, every choice `ρ` of small and old components, all isometries `R` of the boxes and
every field at which the integrand of `τ_{t,𝒳}` does not vanish, there are centres `z` of the boxes,
a transformation `v` into the gauge of the boxes and reference data `W₀` with which
`prop:chain-regular` holds, with `ε₁ = α₀ = C₀a_⋆`, and a radius `ε_⋆ ≥ ε₀` with which these
hypotheses hold (`Label.RChoice.IsWilsonTailPairTerm`), with `ε = ĝ_{n+1}^{1/2}`,
`α = K_α ε̄_{n+1}` and the bound `2L²B₃a_⋆` of the plaquettes. -/
def HasWilsonTailPairTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (B₃ Cϑ Cp Cα C₀ c₉ B₈ : ℝ) (ν : FlowNumbers)
    (C₂₄ C₃ ϑ₁ aᵥ c' CR : ℝ) (BΛ : ℝ → ℝ) (ε₀ Kα : ℝ) : Prop :=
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
      ∃ εs : ℝ, ε₀ ≤ εs ∧
        Label.RChoice.IsWilsonTailPairTerm (S := S.parameterSystem x) 𝔇.c hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R c₉ B₈ z (t.data y)
          𝔇.c.minimiser 𝔇.c.hr Kd ν C₂₄ C₃ ϑ₁ aᵥ c' √(S.ref (n + 1)) εs
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1)) CR
          (2 * (L : ℝ) ^ 2 * 𝔇.c.minimiser.B₃ * (𝔇.op (n + 1)).aStar) BΛ v

end ParameterConstants.TubeSetting

/-! ### The choice of the constants -/

/-- **`lem:component-hypotheses`(ii) at the new backgrounds of the runs, at given numbers** (Core):
let `lem:component-hypotheses`(ii) hold with the numbers `Kd`, `ν`, `ϑ₁`, `aᵥ` and `c₀` and those of
the box (`MinimiserConstants.IsWilsonTailConstants`).  Then for `0 < a_⋆ ≤ c₀/2` there is `c' > 0`,
such that for all constants `C` chosen before `γ` and all small `γ` the following holds.  At the
terms of all run data with these numbers where there are the centres of the Wilson tail
(`TubeSetting.HasWilsonTailCentreTerms`), the hypotheses of `lem:wilson-tail` hold at the real pairs
over the new background (`TubeSetting.HasWilsonTailPairTerms`). -/
theorem MinimiserConstants.IsWilsonTailConstants.exists_eventually_hasWilsonTailPairTerms {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
    {b : K.BoxConstants hr hG eMc} {Kd : BackgroundFieldNumbers} {ν : FlowNumbers}
    {C₂₄ C₃ ϑ₁ aᵥ c₀' : ℝ}
    (h : K.IsWilsonTailConstants hr hG Kd eMc ν b.c₉ b.B₈ C₂₄ C₃ ϑ₁ aᵥ c₀') {aStar : ℝ}
    (ha : 0 < aStar) (ha₀ : 2 * aStar ≤ c₀') :
    ∃ c' > (0 : ℝ), ∀ C : PreCouplingConstants L,
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
        {O : OldTestsConstants} {Kc : CriticalExpansionNumbers} {M₀ B₃ Cϑ Cp Cα c₀ A c a C₀ C₁ CR
          Kα : ℝ} {α₁ : ℕ → ℝ} {BΛ : ℝ → ℝ}, S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
        𝔇.c.HasOperationNumbers M₀ aStar → 𝔇.s = b.smallness S.cubeSystem.M →
        S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
        S.HasWilsonTailCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁ b.c₉ b.B₈ ν ϑ₁ aᵥ CR BΛ c Kα →
          S.HasWilsonTailPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ b.c₉ b.B₈ ν C₂₄ C₃ ϑ₁ aᵥ c' CR BΛ c Kα := by
  obtain ⟨c', hc', H⟩ := h aStar ha ha₀
  refine ⟨c', hc', fun C ↦ ?_⟩
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  -- the constants of the system at one `γ₁` serve for the smaller ones
  obtain ⟨γ₁, hγ₁⟩ := hex
  obtain ⟨γ₀, hγ₀, H⟩ := H (C.toParameterConstants γ₁ hγ₁).admissibleConstants (L ^ C.m)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (lt_min hγ₀ hγ₁.γ_pos))] with γ hγle hγ S 𝔇 O Kc M₀ B₃ Cϑ Cp Cα c₀ A c a C₀
      C₁ CR Kα α₁ BΛ hR hnum hop hs hN hterms β x hx n hn t ht ρ hρ R T y hy
  rw [le_min_iff] at hγle
  obtain ⟨z, v, W₀, hreg, εs, ε', hε₀, -, -, hpart, hcentre⟩ := hterms β x hx hn t ht hρ hy
  refine ⟨z, v, W₀, hreg, εs, hε₀, ?_⟩
  intro Vn hVn X hX Y hY U₀ U hU hUn f hf
  obtain ⟨𝒵, h𝒵⟩ := hcentre.exists_isWilsonTailCentreAt (hs ▸ hpart 0) hVn hX hUn hf
  refine ⟨𝒵, h𝒵, ?_⟩
  have hadm : (S.parameterSystem x).IsAdmissible
      (C.toParameterConstants γ₁ hγ₁).admissibleConstants S.ref :=
    { S.isAdmissible_parameterSystem hx with
      ref_k_le_gamma := (S.isAdmissible_parameterSystem hx).ref_k_le_gamma.trans hγle.2 }
  have hnumS := hN.isStageNumbers x hx (n + 1) hn
  have haS : (𝔇.op (n + 1)).aStar = aStar := (hop _).2
  have H' : 𝔇.c.minimiser.IsWilsonTailBound 𝔇.c.hr hG Kd 𝔇.c.eMc ν b.c₉ b.B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c'
      (C.toParameterConstants γ₁ hγ₁).admissibleConstants (L ^ C.m) γ₀ :=
    @RunData.HasPreCouplingNumbers.transport _ _ _ _ _ _ _ _ _ _ hnum
      (fun _ hr K eMc _ ↦ K.IsWilsonTailBound hr hG Kd eMc ν b.c₉ b.B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c'
        (C.toParameterConstants γ₁ hγ₁).admissibleConstants (L ^ C.m) γ₀) hr @H
  rw [haS]
  exact H' hadm rfl ((S.tube.ref_le_gamma _).trans hγle.1) hnumS.minimiserSetting
    hnumS.usesMeanTransports haS (hR.depth_eq (n + 1))
    (fun i _ ↦ congrFun (hR.δ'_eq (n + 1)) i) hY hU h𝒵

/-- **`lem:component-hypotheses`(ii) at the new backgrounds of the runs of the construction**
(Core, `sec:constants`): for the runs with the centres of the Wilson tail
(`MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns`, which exist by
`ZeroCouplingSetting.exists_eventually_hasWilsonTailCentreRuns`), let `ν` be numbers of the flows
with the numbers `a^v_0`, `a^v_1` of `K`, the bound `B₆`, a radius of at most `C_dc` and
`-1 < β_d < 1`, and `ϑ₁ > 0` a number with which `lem:component-hypotheses`(ii) holds
(`MinimiserConstants.IsWilsonTailConstants`, by `MinimiserConstants.exists_isWilsonTailConstants`,
whose `aᵥ` depends on `G`, `r_G` and `L` only and so can be that of the runs).  Then there is
`a_∘ > 0`, and then constants `C` chosen before `γ`, such that for `0 < a_⋆ ≤ a_∘` there are run
data of the construction for all small `γ`, and `c' > 0` with which the hypotheses of
`lem:wilson-tail` hold at the terms of all run data with these numbers, at the real pairs over the
restrictions of the new background continued by `1` to the sets `Y ⊇ 𝖻_X^{∼2}`, including `𝖻_X^{∼3}`
(`TubeSetting.HasWilsonTailPairTerms`,
`Label.RChoice.IsWilsonTailPairTerm.exists_hasWilsonTailAtRealPairs_restrict`). -/
theorem MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns.exists_hasWilsonTailPairRuns {r : ℝ}
    {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {b : K.BoxConstants hr hG eMc} {e eM₂ : ℕ} {Q : StepConstants} {Kd : BackgroundFieldNumbers}
    {Kc : CriticalExpansionNumbers} {c₀ A c a C₂₄ C₀ C₁ CR : ℝ} {BΛ : ℝ → ℝ} {aᵥ Kα : ℝ}
    (h : b.HasWilsonTailCentreRuns e eM₂ Q Kd Kc c₀ A c a C₂₄ C₀ C₁ CR BΛ aᵥ Kα)
    {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : ν.radius ≤ Kd.Cd * c)
    (hνb : ν.bound = Kd.B₆) (hβ : -1 < ν.βd) (hβ₁ : ν.βd < 1) {C₂₄' C₃ ϑ₁ c₀' : ℝ} (hϑ₁ : 0 < ϑ₁)
    (hc₀' : 0 < c₀') (H : K.IsWilsonTailConstants hr hG Kd eMc ν b.c₉ b.B₈ C₂₄' C₃ ϑ₁ aᵥ c₀') :
    ∃ aCirc > 0, PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Q fun C ↦
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
        b.HasWilsonTailRuns C Q.O Kd Kc c₀ A c a C₂₄ C₀ C₁ aStar ∧ ∃ c' > (0 : ℝ), ∀ M₀ : ℝ,
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
          {B₃ Cϑ Cp Cα : ℝ}, S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
          𝔇.c.HasOperationNumbers M₀ aStar → S.IsOperationNumbers 𝔇 →
          (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
            𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
          𝔇.s = b.smallness S.cubeSystem.M → S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
          S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
          S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ →
            S.HasWilsonTailPairTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ b.c₉ b.B₈ ν C₂₄' C₃ ϑ₁ aᵥ c' CR BΛ c
              Kα := by
  obtain ⟨aCirc, ha, h⟩ := h
  refine ⟨min aCirc (c₀' / 2), by positivity, h.mono fun C _ _ h aStar haS ha' ↦ ?_⟩
  rw [le_min_iff, le_div_iff₀' two_pos] at ha'
  obtain ⟨Hruns, Hcentre⟩ := h aStar haS ha'.1
  obtain ⟨c', hc', Hpair⟩ := H.exists_eventually_hasWilsonTailPairTerms haS ha'.2
  refine ⟨Hruns, c', hc', fun M₀ ↦ ?_⟩
  filter_upwards [Hcentre M₀ hϑ₁ hν₀ hν₁ hνr hνb hβ hβ₁, Hpair C]
    with γ Hcentre Hpair hγ S 𝔇 B₃ Cϑ Cp Cα hR hnum hop hopn hstep hs hN hthird hreg
  exact Hpair hγ S 𝔇 hR hnum hop hs hN
    (Hcentre hγ S 𝔇 hR hnum hop hopn hstep hs hN hthird hreg)

end CoreLean.WilsonLoop
