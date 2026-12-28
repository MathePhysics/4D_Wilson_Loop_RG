module

public import CoreLean.WilsonLoop.Core.BodyFieldsDecay
public import CoreLean.WilsonLoop.Core.BodyFirstField
public import CoreLean.WilsonLoop.Core.BodySecondField
public import CoreLean.WilsonLoop.Core.WilsonPartNumbers

/-!
# The fields of the chain of the body at a real pair — `prop:membership-operation`

`Label.AreSmallOld.AreRealBodyFields` lists what the bound of `ω'_T` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:lumped-real`) uses of the fields `𝐇₃`, `𝐇₂`, `𝐇₁`
of the chain of the body at a real pair.  This file derives it, at the real pairs of the
constructions, for the frames `(𝐔, K, ψ, p''; 1)` of `𝐇₃` and `(c₃, 0, 0, J(c₃); 1)` of `𝐇₂`, which
are constructed.  What is left is a property of the frame of `𝐇₁` alone
(`Label.AreSmallOld.IsRealThirdField`).

## Main definitions

* `Label.AreSmallOld.IsRealThirdField`: the frame of the third field, with its hypotheses.
* `Label.ChainFamilies.AdmitsSmallArguments`: the families of the chain admit the small arguments.
* `MinimiserConstants.IsBodyFieldsBound`: the numbers with which the first two fields are defined.

## Main statements

* `MinimiserConstants.exists_isBodyFieldsBound`: there are such numbers, with one choice of those of
  `lem:argument-admissible` for both fields.
* `MinimiserConstants.exists_areRealBodyFields`: the fields of the chain are as
  `Label.AreSmallOld.AreRealBodyFields` asks, for `γ` small, if the third is as
  `Label.AreSmallOld.IsRealThirdField` asks.

## Implementation notes

* **The order of the frames** is that of the chain.  The forms `(K, ψ, p)` of the pair come first,
  then the parameters, then `𝐇₃`, the first configuration `c₃` and its frame, and the frame of the
  third field last.
* **The numbers.**  The bound `c` of the constant `t` of the reference field and of `Mς` is chosen
  before the block size `M` and the couplings.  The other conditions of the first two fields hold
  for `γ` small, by the radii of `def:admissible`.

## References

* Core `prop:membership-operation`, `lem:component-hypotheses`, `lem:boundary-field-first`,
  `lem:boundary-field-second`, `lem:boundary-field-third`, `lem:argument-admissible`,
  `lem:first-frame-admissible`, `lem:second-pair-frame`, `lem:glued-admissible`,
  `lem:cut-source-size`, `def:chain-fields`, `def:admissible`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The third field -/

namespace Label

namespace AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  {κ : ℝ} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ) (𝔓 : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The third field of the chain of the body at a real pair** (Core `prop:membership-operation`,
its third field), for the frame `𝔓` of the pair and the frame `𝔣.first` of `(c₃, 𝕁₃)`: the frame
`𝔣.second` and the configuration `U₂ = 𝔣.inner` are such that `𝐇₁` is defined, with small data and
a source which decays.  This is the part of `Label.AreSmallOld.AreRealBodyFields` on the third
field.  The fields are conclusions of the Core:

* `second_config` and `second_entry`: the frame is one of the pair `𝒫₂` of `𝐇₁`, by
  `lem:second-pair-frame`, whose transformation `𝗄₂` has at real parameters its values in `G`
  (`second_gauge_mem`; `def:chain-fields`);
* `third`: the quadruple of the frame is admissible on the cubes of the field, by
  `lem:glued-admissible`(iii);
* `exists_source_decaysFrom`: the source of `𝐇₁` decays from the cut, `eq:cut-source-supposition`,
  by `lem:cut-source-size`, with the number `ρ = Σ = C₃₉e^{112κ₁}(α₀ + r + γ_c)`;
* `third_small`: the constraint field and the source are small, by `lem:boundary-field-third`, from
  the bound of the source and that of the constraint field, `eq:third-constraint`.

The Core supposes `2⁸e^{112κ₁}(K_𝔳ϑ' + Σ) ≤ c₁₂`.  Here the source has `e^{112κ₁}ρ ≤ c₁₂`, and the
sum of the two data is at most `c₁₂e^{-112κ₁}`; so nothing is asked beyond the Core.  The conditions
hold at the trivial pair (`isRealThirdField_one`). -/
structure IsRealThirdField : Prop where
  /-- The configuration of the frame is `c₂` on `𝒴`, continued by `U₂`. -/
  second_config : EqOnBondsIn (ℓ.bodyDomain X 1) 𝔣.second.pairConfig
    (ℓ.cutPairConfig P.toOperationParams 𝒳 (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣) 𝔣.inner)
  /-- The second entry of the frame is `θJ_𝖢 + (1 - θ)𝕁₂`, with `𝕁₂ = J(c₂)`. -/
  second_entry : ∀ b ∈ innerBondsIn (ℓ.bodyDomain X 1),
    𝔣.second.pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
      ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
        (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.cubeTest.eMc (11 / 2))
        (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣) 𝔣.inner (current (C.spacing 0 : ℂ)
          𝔫.cubeTest.hG (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣)) b.1 b.2
  /-- The transformation of the frame is real. -/
  second_gauge_mem : ∀ x ∈ ℓ.bodyDomain X 1, 𝔣.second.gauge x ∈ G.carrier
  /-- The parameters and the frame of `𝐇₁`. -/
  third : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label
    (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) t.s₁ 𝔣.second (Cubes.shrink 1 (ℓ.bodyCubes X 1))
  /-- The constraint field and the source of `𝐇₁` are small. -/
  third_small : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsSmallCubeSource E.label
    (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) t.s₁ 𝔣.second 1
      (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
        (𝔣.second.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows E.eW_le_eM 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f) 𝔣.second.pairConfig)
  /-- The source term of `𝐇₁` decays from the cut. -/
  exists_source_decaysFrom : ∃ ρ : ℝ, 0 ≤ ρ ∧ Real.exp (112 * κ) * ρ ≤ E.label.c₁₂ ∧
    (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
      (𝔣.second.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β
        (E.label.θ / 2) ρ
      ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label
        (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) t.s₁ 𝔣.second
        (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
          (𝔣.second.pairEntry (C.spacing 0 : ℂ))))

end Defs

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {𝔓 : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {t : ℓ.ChainParameters} {𝔣 : ChainFrames N C.size} {F F₃ : GField G C.size}

/-- The part of `Label.AreSmallOld.AreRealBodyFields` on the third field. -/
theorem AreRealBodyFields.isRealThirdField
    (h : h𝒳.AreRealBodyFields hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 F) :
    h𝒳.IsRealThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 :=
  { h.areBodyFrames, h.isBodyDefined, h with }

/-- **The conditions on the third field can be met** (Core `def:chain-fields`): they hold at the
trivial pair, for the frame `(1, 0, 0, J(1); 1)` of the first configuration, at a trivial centre and
for all parameters of the chain. -/
theorem isRealThirdField_one (H : 𝒵.IsTrivial h𝒳 hL 𝔫 s) (ha : 0 ≤ 𝔫.cubeTest.a₀v) (hs : 0 ≤ s)
    (ht : ℓ.IsChainParameters P.toOperationParams 𝒳 κ (ℓ.bodyCubes X 3) (ℓ.bodyCubes X 2)
      (ℓ.bodyCubes X 1) t.s₃ t.s₂ t.s₁)
    {L : ℕ} {W : LocalisationWalkConstants L} {γ : ℝ} (hγ : 0 < γ) (hE : E.IsSupplied W γ) :
    h𝒳.IsRealThirdField hL 𝔫 R s X 𝒵 E (.ofPair 1 0)
      (fun _ ↦ .trivial C n P.toOperationParams G) t
      ⟨.ofPair (1 : GField G C.size).toConfig
        (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (1 : GField G C.size).toConfig),
        .ofPair 1 0, 1⟩ := by
  rw [GField.toConfig_one, current_one]
  exact (areRealBodyFields_one H ha hs ht hγ hE).isRealThirdField

/-- **The fields of the chain of the body at a real pair from the three fields**: the first two are
defined, with small data, in a real frame of the pair with the gauge field `F` and in the frame
`(F₃, 0, 0, J(F₃); 1)` of the first configuration, and the third is as
`Label.AreSmallOld.IsRealThirdField` asks. -/
theorem IsRealThirdField.areRealBodyFields (h : h𝒳.IsRealThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣)
    (hF : 𝔓.pairConfig = F.toConfig) (hg : ∀ x ∈ ℓ.bodyDomain X 3, 𝔓.gauge x ∈ G.carrier)
    (h𝔣 : 𝔣.first =
      .ofPair F₃.toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig))
    (hF₃ : EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E 𝔓 f t) F₃.toConfig)
    (h₁ : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3)) t.s₃ 𝔓
        (Cubes.shrink 1 (ℓ.bodyCubes X 3)))
    (h₁' : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3)) t.s₃ 𝔓 1
        (h𝒳.firstFieldRows hL 𝔫 R s 𝒵.box E.eW_le_eM 𝔓.pairConfig))
    (h₂ : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣.first
        (Cubes.shrink 1 (ℓ.bodyCubes X 2)))
    (h₂' : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsSmallCubeData E.outer
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣.first 1
        (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams E.eW_le
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 𝔓.pairConfig f 0 0 0).cutReference 𝔓.pairConfig
            𝔣.first.pairConfig)) :
    h𝒳.AreRealBodyFields hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 F := by
  have hframe := ofPair_current_isBodyFrame hF₃
  rw [← h𝔣] at hframe
  exact { h with
    pairConfig_eq := hF
    isBodyDefined := ⟨h₁, h₁', h₂, h₂', h.third, h.third_small⟩
    areBodyFrames := ⟨hframe.1, hframe.2, h.second_config, h.second_entry⟩
    gauge_mem := hg
    first_gauge_mem := fun _ _ ↦ h𝔣 ▸ one_mem _ }

end AreSmallOld

/-- **The families of the chain admit the small arguments** (Core `def:parameter-operators`(i),
`lem:argument-admissible`(ii)): the numerical hypotheses hold for the numbers `K` and for all
arguments with `t, α, γ₀ ≤ c`, over the new sequence for the first field and over the outer part of
the cut sequence for the second.  There are families with this property, by
`ArgumentNumbers.exists_chainFamilies_admitsArguments`. -/
def ChainFamilies.AdmitsSmallArguments {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
    {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {κ : ℝ} (E : ChainFamilies h𝒳 hL 𝔟 κ)
    (K : ArgumentNumbers) (c : ℝ) : Prop :=
  ∀ {βd t α γ₀ : ℝ}, 1 / 2 ≤ βd → βd < 1 → 0 ≤ t → t ≤ c → α ≤ c → 0 ≤ γ₀ → γ₀ ≤ c →
    K.AdmitsArguments (h𝒳.chainNewSeq hL) E.new βd t α γ₀ ∧
      K.AdmitsArguments outerSeq[h𝒳, hL, 𝔟] E.outer βd t α γ₀

end Label

/-! ### The numbers -/

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ}

/-- **The numbers of the first two fields of the chain of the body** (Core
`prop:membership-operation`): with the numbers `K` of `thm:minimiser`, `Kd` of
`thm:background-field`, `ν` of the centres, `c₉` and `B₈` of `prop:free-data` and `C₂₄` of
`prop:box-pair`, both fields are defined, with small data, for the same numbers `A` of
`lem:argument-admissible`(ii) (`MinimiserConstants.IsBodyFirstBound`,
`MinimiserConstants.IsBodySecondBound`).  The numbers `a`, `ϑ₁` and `C'₃` are those in the
hypotheses on a pair (`Label.AreSmallOld.IsRealFirstArgument`), and `C₂₉` is that of the regularity
of the first configuration.  There are such numbers (`MinimiserConstants.exists_isBodyFieldsBound`).
-/
structure IsBodyFieldsBound (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Kd : BackgroundFieldNumbers) (eMc : ℕ) (ν : FlowNumbers) (c₉ B₈ C₂₄ : ℝ) (A : ArgumentNumbers)
    (a ϑ₁ C₃ C₂₉ : ℝ) : Prop where
  /-- `B₈ ≥ 0`. -/
  B₈_nonneg : 0 ≤ B₈
  /-- `C₂₄ ≥ 0`. -/
  C₂₄_nonneg : 0 ≤ C₂₄
  /-- `C₂₉ ≥ 1`. -/
  one_le_C₂₉ : 1 ≤ C₂₉
  /-- The first field. -/
  first : ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), K.IsBodyFirstBound hr hG eMc c₉ B₈ A c C₃
  /-- The second field. -/
  second : ∃ c > (0 : ℝ), ∃ K𝔟 ≥ (0 : ℝ),
    K.IsBodySecondBound hr hG Kd eMc ν c₉ B₈ C₂₄ A a ϑ₁ c C₃ C₂₉ K𝔟

/-- **The first two fields of the chain of the body are defined, with small data, for one choice of
the numbers `A` of `lem:argument-admissible`(ii)** (Core `prop:membership-operation`), for a compact
connected `G` and an odd `L ≥ 28`.  The numbers `A` depend on `G` and `L` only, and `a` also on
`r_G`; the others depend on the numbers of `thm:minimiser`, `prop:free-data`, `prop:box-pair`,
`lem:collar-flow` and `lem:chain-link`.  The families of the chain can be chosen for these `A`, by
`ArgumentNumbers.exists_chainFamilies_admitsArguments`. -/
theorem exists_isBodyFieldsBound [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ A : ArgumentNumbers, A.Supplies hG L ∧
      ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
        {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
        K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
        0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ →
        0 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
        K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
        K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
        ∃ ϑ₁ > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ : ℝ,
          K.IsBodyFieldsBound hr hG Kd eMc ν c₉ B₈ C₂₄ A a ϑ₁ C₃ C₂₉ := by
  obtain ⟨A, hA, H₁⟩ := exists_isBodyFirstDefined (N := N) hr hG hodd hL
  obtain ⟨a, ha, H₂⟩ := exists_isBodySecondBound (N := N) hr hG (by omega) hA
  refine ⟨A, hA, a, ha, fun hK hMc hν₀ hν₁ hδ hBd hc hc₁₀ hc₁₄ hC₂₄ hbox hfl hl ↦ ?_⟩
  obtain ⟨ϑ₁, hϑ₁, c, hc₀, C₃, hC₃, C₂₉, hC₂₉, K𝔟, hK𝔟, H₂⟩ :=
    H₂ hK hMc hν₀ hν₁ hδ hBd hc hc₁₀ hc₁₄ hC₂₄ hbox hfl hl
  exact ⟨ϑ₁, hϑ₁, C₃, hC₃, C₂₉, zero_le_one.trans hc.one_le, hC₂₄, hC₂₉, H₁ hc,
    c, hc₀, K𝔟, hK𝔟, H₂⟩

/-- **The fields of the chain of the body at the real pairs of the constructions** (Core
`prop:membership-operation`, `lem:component-hypotheses`(ii)): with the numbers of the first two
fields (`MinimiserConstants.IsBodyFieldsBound`), the numbers `W` of the walks with `δ₅M ≥ 2`, a
bound `κ₀` of `κ₁`, and families which admit the arguments of the size `c_E`, there is `c > 0`, and
for all constants of an admissible system and every `M` there is `γ₀ > 0`, with the following
property at every order `n` with `ĝ_k ≤ γ₀`.

Let `q` be a pair on `Y ⊇ 𝖻_X^{∼3}` over the restriction of a gauge field `U₀` of the torus, with
the explicit conditions of `𝔈_n(Y; θρ)`, radii `ρ_{0,i} ≤ α_{0,i}`, `ρ_{1,i} ≤ α_{1,i}` and a Hölder
exponent `β_d ≥ ½`, whose restriction to `𝖻_X^{∼3}` has the gauge field `F`.  Let `U₀` be regular on
`𝖻_X^{∼3}` with the constant `t ≤ c`, and let the box of `X` be that of `U₀` and `ε = ĝ_n^{1/2}`.
Then there are forms `(K, ψ, p)` of `𝐉` over `U₀` such that for all parameters of the chain, with
the frame `𝔓 = (𝐔, K, ψ, p''; 1)`: if the pair with the form `𝐇₃` satisfies
`Label.AreSmallOld.IsRealFirstArgument` with a number `ς` with `Mς ≤ c`, then

* the first configuration `c₃` is on `𝖻_X^{∼2}` a gauge field `F₃`, which is regular there with its
  current, with the constant `C₂₉ς`;
* for every frame of the third field which satisfies `Label.AreSmallOld.IsRealThirdField`, the
  fields of the chain satisfy `Label.AreSmallOld.AreRealBodyFields`, with the frames `𝔓` and
  `(F₃, 0, 0, J(F₃); 1)` of the first two. -/
theorem exists_areRealBodyFields {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {ν : FlowNumbers}
    {c₉ B₈ C₂₄ : ℝ} {A : ArgumentNumbers} {a ϑ₁ C₃ C₂₉ : ℝ}
    (H : K.IsBodyFieldsBound hr hG Kd eMc ν c₉ B₈ C₂₄ A a ϑ₁ C₃ C₂₉)
    (W : LocalisationWalkConstants L) (κ₀ : ℝ) {cE : ℝ} (hcE : 0 < cE) :
    ∃ c > (0 : ℝ), ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      2 ≤ W.rates.δ₅ * S.M →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
    ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ → E.IsSupplied W γ →
      E.AdmitsSmallArguments A cE →
    ∀ {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {t : ℝ}, 0 ≤ t → t ≤ c → SupportField.restrict (ℓ.bodyDomain X 3) U₀ ∈
      regularFields (h𝒳.chainNewSeq hL) (ℓ.bodyDomain X 3) hG t →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ρ B₆ C₃' : ℝ} {A'' : Form1 N S.size},
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃' √(ĝ n) (ℓ.bodyCubes X 2) U₀ A'' 𝒵.box →
    ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ' : ConstructionKind}
      {q : PairOn N Y} {𝔄₀ : Form1 N S.size}, 1 / 2 ≤ Ps.βd →
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ' n q U 𝔄₀ →
      (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
    ∀ {F : GField G S.size}, (q.restrict hY).toConfig = F.toConfig →
    ∃ Φ : SecondEntryForms N S.size,
      Φ.IsFormOf G (S.spacing 0) (U.extend 1).toConfig Y q.J ∧
      ∀ {τ : ℓ.ChainParameters}, ℓ.IsChainParameters P.toOperationParams 𝒳 κ (ℓ.bodyCubes X 3)
        (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) τ.s₃ τ.s₂ τ.s₁ →
      ∀ {f : Finset (S.pi n ℓ.ord_le).Idx →
          Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
        {Zr : MinimiserCentre G S.toScales} {t' ς : ℝ},
        h𝒳.IsRealFirstArgument hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ a ϑ₁
          C₃ t' √(ĝ n) ς F.toConfig (h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E
            ((q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X)) τ) → S.M * ς ≤ c →
      ∃ F₃ : GField G S.size,
        EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.bodyFirstConfig hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E
          ((q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X)) f τ) F₃.toConfig ∧
        SupportField.restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
          (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
            𝔫.cubeTest.hG (C₂₉ * ς) ∧
        ∀ {𝔣 : Label.ChainFrames N S.size}, 𝔣.first =
            .ofPair F₃.toConfig (current (S.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig) →
          h𝒳.IsRealThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E
            ((q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X)) f τ 𝔣 →
          h𝒳.AreRealBodyFields hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E
            ((q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X)) f τ 𝔣 F := by
  obtain ⟨hB₈, hC₂₄, hC₂₉, ⟨c₁, hc₁, D₃, hD₃, H₁⟩, c₂, hc₂, K𝔟, hK𝔟, H₂⟩ := H
  have hL28 := W.hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hW := W.c₁₂_pos
  have hC₂₉₀ : 0 < C₂₉ := by linarith
  set e := Real.exp (112 * κ₀)
  have he : 0 < e := Real.exp_pos _
  refine ⟨min (min c₁ cE) (min (min c₂ (cE / ((L : ℝ) ^ 3 * C₂₉))) (W.c₁₂ / (16 * e * (K𝔟 + 1)))),
    by positivity, fun aₛ M ↦ ?_⟩
  -- the numbers for `γ` small
  obtain ⟨γ₁, hγ₁, hsm⟩ := aₛ.exists_isWilsonPartMoveSmall (by omega : 1 < L) M
    (c₁₀ := min c₁ c₂ / 5) (c := W.c₁₂) (Kc := 1) (C₂₄ := e * (6400 * B₈)) (δ := 1) (Cd := 0)
    (by positivity) hW le_rfl (by positivity) one_pos le_rfl 0 (2 * D₃) aₛ.Cα₀ aₛ.q₀ aₛ.Cα₁ aₛ.q₁
  obtain ⟨γ₂, hγ₂, hα, hα'⟩ := (eventually_mem_nhdsWithin.and
    (aₛ.eventually_α₀_le_and_α₁_le.and (aₛ.eventually_forall_ref
      (((tendsto_couplingThreshold aₛ.Cα₀ aₛ.q₀).eventually (ge_mem_nhds hcE)).and
        ((tendsto_couplingThreshold aₛ.Cα₁ aₛ.q₁).eventually
          (ge_mem_nhds (lt_min hcE one_pos))))))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX κ γ E hκ hE hEA Y hY U₀ U hU t ht htc hreg R 𝒵
    ρ B₆ C₃' A'' hbox Ps Rρ κ' q 𝔄₀ hβd hq hρ₀ hρ₁ F hF
  have hn := ℓ.ord_le
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hg
  have hCL : S.L = L := h𝔫.L_eq
  replace hsm := hsm hS hCL hSM hg₁
    ⟨S.depth aₛ ĝ n, (Nat.le_add_left _ _).trans CubeSystem.depthStart_succ_le_depth, 3, le_rfl⟩ n
    hn rfl le_rfl le_rfl (S.α₀_pos n hn).le (hS.α₀_eq n hn).le (S.α₁_pos n hn).le (hS.α₁_eq n hn).le
  have hαn := hα hS hg₂ n hn
  obtain ⟨hα₀, hα₁⟩ := hα' hS hg₂ n hn
  rw [← hS.α₀_eq n hn] at hα₀
  rw [← hS.α₁_eq n hn] at hα₁
  have h16 := hsm.pow_mul_le
  have h5 := hsm.pow_mul_R_le
  rw [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0), le_min_iff] at h16 h5
  have heκ : Real.exp (112 * κ) ≤ e := Real.exp_le_exp.2 (by linarith)
  have hε : 0 < √(ĝ n) := hsm.rc_pos
  simp only [le_min_iff] at htc
  have hθ {θ : ℝ} (hθ : θ = W.δ / 4) : 2 ≤ θ / 2 * S.M := hθ ▸ hδM
  -- the first field
  obtain ⟨Φ, hΦ, H₁⟩ := H₁ h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ hX
    (hEA hβd Ps.βd_lt_one ht htc.1.2 (min_le_left cE 1) hcE.le le_rfl).1 htc.1.1 (min_le_right _ _)
    (hE.new.C₁₉_eq ▸ W.C₁₉_nonneg) (hθ hE.new.θ_eq) hε h16.1 h5.1
    (fun i hi ↦ (hρ₀ i hi).trans ((hαn i hi).1.trans hα₀))
    (fun i hi ↦ (hρ₁ i hi).trans ((hαn i hi).2.trans hα₁))
    ((mul_le_mul_of_nonneg_left (hρ₁ n le_rfl) (by positivity)).trans hsm.form_le) hY hq hU hreg
    (A'' := 0) ⟨hbox.plaq, fun _ _ _ _ _ ↦ by simp [hε.le], hbox.centre_eq⟩
    (p := 7) (by norm_num) (by norm_num) le_rfl (by
      rw [one_mul, hE.new.c₁₂_eq]
      refine le_trans ?_ hsm.box_le
      calc Real.exp (112 * κ) * (6400 * B₈ * (S.M : ℝ) ^ 7 * √(ĝ n))
          ≤ e * (6400 * B₈ * (S.M : ℝ) ^ 7 * √(ĝ n)) := by gcongr
        _ = _ := by ring)
  refine ⟨Φ, hΦ, fun {τ} hτ {f Zr t' ς} harg hς ↦ ?_⟩
  obtain ⟨h₁, h₁'⟩ := H₁ hτ.parameters₃
  have hV : ((q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X)).pairConfig = F.toConfig :=
    (PairOn.pairConfig_frame _ _ _ _).trans hF
  -- the second field
  have hς₀ := harg.nonneg hX hC₂₄ hB₈ hε.le
  have hM := S.one_le_cast_M
  simp only [le_min_iff] at hς
  obtain ⟨-, ⟨hς₂, hςE⟩, hςK⟩ := hς
  rw [le_div_iff₀ (by positivity)] at hςE hςK
  have hςM : ς ≤ S.M * ς := le_mul_of_one_le_left hς₀ hM
  have hςE₃ : (L : ℝ) ^ 3 * (C₂₉ * ς) ≤ cE := by
    calc (L : ℝ) ^ 3 * (C₂₉ * ς) = ς * ((L : ℝ) ^ 3 * C₂₉) := by ring
      _ ≤ S.M * ς * ((L : ℝ) ^ 3 * C₂₉) := by gcongr
      _ ≤ _ := hςE
  have hςC : 0 ≤ C₂₉ * ς := by positivity
  have h𝔱' : 𝔫.𝔱 = TransportRule.ofRetained S.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  obtain ⟨F₃, hF₃, hreg₃, H₂⟩ := H₂ h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ h𝔱' hX hε h16.2 h5.2
    harg hς₂
  obtain ⟨h₂, h₂'⟩ := H₂ (E := E) (βd := 1 / 2) (hEA le_rfl (by norm_num) hςC
    ((le_mul_of_one_le_left hςC (one_le_pow₀ hL1)).trans hςE₃) hcE.le (by positivity)
      (hCL ▸ hςE₃)).2 (hE.outer.C₁₉_eq ▸ W.C₁₉_nonneg) (hθ hE.outer.θ_eq) hτ.parameters₂
  replace h₂' := h₂' le_rfl (by
    rw [mul_one, hE.outer.c₁₂_eq]
    calc 16 * Real.exp (112 * κ) * (K𝔟 * (S.M * ς)) ≤ 16 * e * ((K𝔟 + 1) * (S.M * ς)) := by
          gcongr
          linarith
      _ = S.M * ς * (16 * e * (K𝔟 + 1)) := by ring
      _ ≤ _ := hςK)
  rw [Label.AreSmallOld.firstConfig_chainAt, ← hV] at hF₃
  refine ⟨F₃, hF₃, hreg₃, fun {𝔣} h𝔣 h ↦ ?_⟩
  refine h.areRealBodyFields hV (fun _ _ ↦ one_mem _) h𝔣 hF₃ h₁ h₁' (h𝔣 ▸ h₂) ?_
  rw [h𝔣, hV]
  exact h₂'

end MinimiserConstants

end CoreLean.WilsonLoop
