module

public import CoreLean.WilsonLoop.Core.WilsonConfigurationsAtPair
public import CoreLean.WilsonLoop.Core.WilsonTailUniform

/-!
# The hypotheses of the Wilson tail at a real pair

`lem:wilson-tail` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is about the five
configurations of a component at a real pair, which are functions of the gauge field of the pair, of
the fields of the term and of the forms of the chain.  `AreSmallOld.IsWilsonTailAt` relates these to
real minimisers and data which are given.  Here these are hidden: `AreSmallOld.HasWilsonTailAt` is a
condition on the pair, the fields, the forms and the centre only.  It is the conclusion of
`lem:component-hypotheses`(ii) at the pair.

## Main definitions

* `Label.AreSmallOld.HasWilsonTailAt`: the hypotheses of `lem:wilson-tail` hold at a real pair.

## Main statements

* `MinimiserConstants.exists_norm_wilsonPart_sub_labelConfig_le`: the bound of `lem:wilson-tail`
  at the configurations of the pair, uniformly in the order.

## Implementation notes

* **The gauge field.**  `F` is the gauge field `𝐔₀ = e^{ia₀A'}U` of the real pair, and not its base
  `U`.  The centre `𝒵` is free, so it can be formed at the base; at the new background, where
  `A' = 0`, it is formed at `F` itself.
* **The configuration `c^{(0)}_X`.**  The local Wilson part in the conclusion of the lemma reads it,
  so the real minimiser `c₀` is identified on the bonds in `X` with the configuration of
  `def:label-data`(ii) at the pair (`AreSmallOld.labelConfig`), as the other four are in
  `IsWilsonTailAt`.

## References

* Core, `lem:wilson-tail`, `lem:component-hypotheses`(ii), `def:wilson-part`, `def:label-data`,
  `def:box-pair`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The hypotheses of `lem:wilson-tail` at a real pair** (Core, `lem:component-hypotheses`(ii),
"the hypotheses of `lem:wilson-tail` hold at `P₀` with `b` and `t`"), for the gauge field `F` of the
pair, the fields `f` of the term, the forms `H₁`, `H₂`, `H₃` of the links of the chain and a centre
`𝒵` of the body.  There are gauge fields `c₁`, `c₃`, `c₀`, `U₀`, `Uₙ` and data `V₁`, `V₀`, `V` with
values in `G`, such that

* they are minimisers for regular data which agree near the boundary of `X`, and outside `W_h` the
  plaquettes of `c₁` on the whole body `𝖻_X`, and those of `c^{(0)}_X` on `X`, are at most `t` in
  the units of the layers (`IsWilsonTailAt`);
* on the bonds which the actions read, they are the configurations `c₁[P₀; f; 1]`, `c₃^full[P₀]`,
  `U^r_0[F]` and `U_{n,X}(M^n(F))` of `def:wilson-part` (`IsWilsonTailAt`), and `c^{(0)}_X[F]` of
  `def:label-data`. -/
def AreSmallOld.HasWilsonTailAt {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (F : GField G C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) (b t : ℝ) : Prop :=
  ∃ (c₁ c₃ c₀ U₀ Uₙ : GField G C.size) (V₁ V₀ : Data G C.toScales) (V : GField G (C.cellNum n)),
    h𝒳.IsWilsonTailAt hL 𝔫.toBoundaryParams X P.aStar b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V
      (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 F.toConfig f H₁ H₂ H₃) (h𝒳.fullConfig hL 𝔫 X 𝒵 F.toConfig)
      (𝒵.boxConfig 𝔫 R s X F.toConfig) (𝒵.freeConfig 𝔫 X F.toConfig) ∧
    ∀ hX : X ∈ 𝒳, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 F.toConfig f) c₀.toConfig

omit [NeZero N] in
/-- **The local Wilson part reads its two configurations on the bonds in `X`** (Core,
`lem:wilson-tail`, `def:support`(iii)). -/
theorem localWilsonPartInner_congr {X : Finset (C.pi n ℓ.ord_le).Idx} {g : ℕ → ℝ}
    {φ : ℕ → Site C.size → ℝ} {c c' U U' : Config N C.size}
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) c c')
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') :
    ℓ.localWilsonPartInner X g φ c U = ℓ.localWilsonPartInner X g φ c' U' := by
  rw [localWilsonPartInner, localWilsonPartInner,
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (V := c') (u := 1) (by rwa [Config.gauge_one]),
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (U := U) (V := U') (u := 1)
      (by rwa [Config.gauge_one])]

end Label

open Label

/-- **`lem:wilson-tail` at the configurations of a real pair** (Core): the statement of
`exists_norm_wilsonPart_sub_localInner_le` where the hypotheses hold in the form `HasWilsonTailAt`.
No minimiser and no data are given: the local part `Label.localWilsonPartInner` is formed with
`c^{(0)}_X[F]` and `U^r_0[F]`, for the gauge field `F` of the pair, the fields `f` and the centre
`𝒵`. -/
theorem MinimiserConstants.exists_norm_wilsonPart_sub_labelConfig_le {r : ℝ} {L : ℕ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {P : ROperationParams} {b : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs P.aStar b),
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
      {s : StepNumbers} {T : ThresholdData} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible T C → 𝔫.g = s.g →
      (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) →
      T.γ ≤ Real.exp (-(9 * β)) →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {s₀ t : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {F : GField G C.size}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.HasWilsonTailAt hnum.le_L 𝔫 R s₀ X 𝒵 F f H₁ H₂ H₃ b t →
      ‖h𝒳.wilsonPart hnum.le_L 𝔫 R s₀ X φ 𝒵 F.toConfig f H₁ H₂ H₃ -
        ℓ.localWilsonPartInner X 𝔫.g φ (h𝒳.labelConfig hnum.le_L 𝔫 R s₀ hX 𝒵 F.toConfig f)
          (𝒵.boxConfig 𝔫 R s₀ X F.toConfig)‖ ≤
      A * ((𝔫.g n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X
          (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc +
        P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
        (P.aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
      3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
        (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc * t ^ 2 := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonPart_sub_localInner_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔫 eMc Kd hS hcomp P b hnum hlog n ℓ 𝒳 h𝒳 s T β φ hsep hφ hs hg hβ hdepth hγ X hX R
    s₀ t 𝒵 F f H₁ H₂ H₃ ⟨c₁, c₃, c₀, U₀, Uₙ, V₁, V₀, V, h, hc₀⟩
  rw [localWilsonPartInner_congr (hc₀ hX) (EqOnBondsIn.refl _ _)]
  exact H 𝔫 hS hcomp hnum hlog h𝒳 hsep hφ hs hg hβ hdepth hγ h

end CoreLean.WilsonLoop
