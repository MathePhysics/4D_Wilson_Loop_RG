module

public import CoreLean.WilsonLoop.Core.BodyLinkData
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.ChainCentreNumbers
public import CoreLean.WilsonLoop.Core.WilsonTailBaseRegular
public import CoreLean.WilsonLoop.Core.WilsonTailComplex
public import CoreLean.WilsonLoop.Proof.WilsonTailPairRuns

/-!
# The Wilson tail at complex pairs over the new background along the runs

Core, `lem:wilson-tail-complex`, `lem:wilson-configurations`, `lem:component-hypotheses`(i), (ii).
The gauge field of the base is a continuation of the new background of the term. Both pairs
satisfy the explicit bounds of `def:evaluation-pairs` and have a defined third configuration.

## Main statements

* `Label.RChoice.IsWilsonTailComplexTerm.exists_hasWilsonTailAtComplexPairs_bodyDomain` uses
  the restriction of the new background itself to `𝖻_X^{∼3}`.
* `HasSupportMovedMinimiser.exists_eventually_hasWilsonTailComplexTerms` gives the estimate
  and the uniform limit for the depth of `def:admissible` and `b₀` of `lem:label-data-complex`.
* `MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns.exists_hasWilsonTailComplexRuns`
  makes the choices together with the runs of the construction.

## The radius of the centre

The runs supply the real data and fields of the three links with a common radius `C_d ε_⋆`.
At the base, `Label.RChoice.IsChainRegularTerm.exists_isRegularData_bodyCentre` gives regularity
of the third data with `Λa_⋆`, where `Λ ≥ 2` is fixed before `a_⋆`. The complex estimate uses the
radius `C_d (Λa_⋆)`. On the common domain of the two radii the configurations, hence the tails,
agree by `DomainSeq.centredMinimiser_eq_of_radius`. Definedness of all three links at both radii
is still required for this comparison.
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size)

/-- **The three minimisers of the chain of the body are defined** (Core, `def:chain-pair`(iii)–(v))
at their respective data on `𝖻_X^{∼2}`, `𝖻_X^∼` and `𝖻_X`, intersected with their supports. -/
structure AreBodyLinksDefined : Prop where
  /-- The first configuration, on the new sequence. -/
  first : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined
    𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
      (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
        (h𝒳.bodyFirstData hL 𝔫 R s 𝒵 f U H₁ H₂ H₃)
  /-- The second configuration, on the outer sequence. -/
  second : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsCentredMinimiserDefined
    𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
      𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
        (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃)
  /-- The third configuration, on the sequence of the label. -/
  third : h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃

variable {h𝒳 hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃}

/-- The three links of a real chain are defined at the same centre and forms
(Core, `def:chain-pair`(iii)–(v), `lem:component-hypotheses`(ii)). -/
theorem AreBodyLinksReal.areBodyLinksDefined {F F₃ F₂ : GField G C.size} {α : ℝ}
    (H : h𝒳.AreBodyLinksReal hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α) :
    h𝒳.AreBodyLinksDefined hL 𝔫 R s X 𝒵 f F.toConfig H₁ H₂ H₃ :=
  ⟨H.first.defined, H.second.defined, H.third⟩

/-- At a real pair, the conclusion of `HasWilsonTailAtRealPairs` gives definedness at the
run radius without naming the gauge fields of the first two links (Core,
`lem:component-hypotheses`(ii), `lem:wilson-tail-complex`). -/
theorem HasRealBodyLinks.areBodyLinksDefined {F : GField G C.size} {c α : ℝ}
    (H : h𝒳.HasRealBodyLinks hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F c α) :
    h𝒳.AreBodyLinksDefined hL 𝔫 R s X 𝒵 f F.toConfig H₁ H₂ H₃ := by
  obtain ⟨_, _, h⟩ := H.exists_areBodyLinksReal
  exact h.areBodyLinksDefined

/-- **The tail is independent of the radius of the chain on the common domain**
(Core, `def:chain-pair`, `lem:wilson-tail-complex`). The data of the next link agree once the
configurations of the preceding link agree. -/
theorem AreBodyLinksDefined.wilsonTail_eq_withRadius
    (h : h𝒳.AreBodyLinksDefined hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) {r : ℝ}
    (h' : h𝒳.AreBodyLinksDefined hL 𝔫 R s X { 𝒵 with chain := 𝒵.chain.withRadius r } f U H₁ H₂ H₃)
    (hX : X ∈ 𝒳) (φ : ℕ → Site C.size → ℝ) :
    h𝒳.wilsonTail hL 𝔫 R s hX φ 𝒵 U f H₁ H₂ H₃ =
      h𝒳.wilsonTail hL 𝔫 R s hX φ { 𝒵 with chain := 𝒵.chain.withRadius r } U f H₁ H₂ H₃ := by
  set Z := { 𝒵 with chain := 𝒵.chain.withRadius r }
  have he₃ := DomainSeq.centredMinimiser_eq_of_radius
    (Z := h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
    (Z' := h𝒳.firstLink 𝔫.toBoundaryParams hL (Z.chainAt (f X))) rfl rfl h.first h'.first
  have hd₂ : h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ =
      h𝒳.bodySecondData hL 𝔫 R s X Z f U H₁ H₂ H₃ := by
    rw [bodySecondData, bodySecondData, firstConfig_eq_centredMinimiser,
      firstConfig_eq_centredMinimiser, he₃]
    rfl
  have he₂ := DomainSeq.centredMinimiser_eq_of_radius
    (Z := h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
    (Z' := h𝒳.secondLink 𝔫.toBoundaryParams hL (Z.chainAt (f X))) rfl rfl h.second
    (hd₂.symm ▸ h'.second)
  have hd₁ : h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ =
      h𝒳.bodyData hL 𝔫 R s X Z f U H₁ H₂ H₃ := by
    rw [bodyData, bodyData, secondConfig_eq_centredMinimiser, secondConfig_eq_centredMinimiser,
      he₂, hd₂]
    rfl
  have he₁ : h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃ =
      h𝒳.bodyConfig hL 𝔫 R s X Z U f H₁ H₂ H₃ := by
    rw [bodyConfig_eq_centredMinimiser, bodyConfig_eq_centredMinimiser, ← hd₁]
    have h₁ := h'.third
    rw [IsBodyConfigDefined, ← hd₁] at h₁
    exact DomainSeq.centredMinimiser_eq_of_radius (Z := bodyCentre 𝒳 𝔫 X 𝒵 f)
      (Z' := bodyCentre 𝒳 𝔫 X Z f) rfl rfl h.third h₁
  rw [wilsonTail_eq, wilsonTail_eq, he₁]
  rfl

/-- **Use another regularity constant for the data of the third link** (Core, `def:chain-pair`,
`lem:wilson-configurations`). Only the radius changes, to `C_d ε'`. -/
theorem IsWilsonPartCentreAt.withRadius {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs ε' : ℝ} {U₀ : GField G C.size} {hX : X ∈ 𝒳}
    (h : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (bodyCentre 𝒳 𝔫 X 𝒵 f).data ε') :
    h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX
      { 𝒵 with chain := 𝒵.chain.withRadius (Kd.Cd * ε') } f K Kd c₉ B₈ ε ε' U₀ where
  label := ⟨h.label.box_eq, h.label.data_eq, h.label.coord_eq, h.label.isRegularCentre⟩
  full := h.full
  free := h.free
  chain_base := h.chain_base
  chain_labelData := h.chain_labelData
  body_isRegularData := hreg
  body := ⟨rfl, h.body.restrict_field, rfl, h.body.bound_eq⟩
  body_field := h.body_field

end Label.AreSmallOld

/-! ### At two pairs -/

namespace Label.AreSmallOld

variable {S : ParameterSystem} {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
  {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G)
  (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (S.pi n ℓ.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G)
  {Y : Finset (Site S.size)} (U : SupportField G Y) (C₀ δ C₂₄ Kc β rd η : ℝ)

/-- **The change of the tail over the base `U` on `Y`** (Core, `lem:wilson-tail-complex`).
For all cutoffs and pairs where `c₁` is defined, with the explicit bounds `α₀, α₁` in layer units,
the norm of the difference is at most
`C₀ N g_n⁻²(𝒩_𝖻 + (LMR_{h+1})⁴)(a_⋆ + b₀)² exp(-δMR_n/32) + C₀(N+1)β𝒩_𝖻(a_⋆ + b₀)b₀`,
itself at most `η`. Here `𝒩_𝖻` counts sites of `X^∼` outside
`W_h` in layer units and `b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄`. The rate and the use of `a_⋆` for `t_X`
are those of `wilsonTailComplexBound`. Neither pair needs to be real. -/
def HasWilsonTailAtComplexPairs : Prop :=
  wilsonTailComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc (S.coupling n) β
    (ℓ.wilsonCount P.toOperationParams X
      (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc) rd ≤ η ∧
  (∀ {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ →
  ∀ {q₀ q : PairOn N Y} {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size},
    h𝒳.IsWilsonPairOver hL 𝔫 R s X 𝒵 f U S.α₀ S.α₁ q₀ H₁ H₂ H₃ →
    h𝒳.IsWilsonPairOver hL 𝔫 R s X 𝒵 f U S.α₀ S.α₁ q H₁' H₂' H₃' →
    ‖h𝒳.wilsonTail hL 𝔫 R s hX φ 𝒵 q.toConfig f H₁' H₂' H₃' -
      h𝒳.wilsonTail hL 𝔫 R s hX φ 𝒵 q₀.toConfig f H₁ H₂ H₃‖ ≤
      wilsonTailComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc (S.coupling n) β
        (ℓ.wilsonCount P.toOperationParams X
          (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc) rd)

variable {h𝒳 hL 𝔫 R s hX 𝒵 f U C₀ δ C₂₄ Kc β rd η}

/-- **The same estimate at the original radius of the run** (Core, `lem:wilson-tail-complex`).
On the common domain of the three links at the two radii, for pairs over `U` on `Y` with the
bounds `α₀, α₁` in layer units, both the exponentially small term and the coupling term of
`HasWilsonTailAtComplexPairs` are unchanged.
Definedness is needed at both radii because the background family restricts to a smaller
polydisc but the bound `‖layerRows …‖ ≤ r` in each link's `layerRows_mem` gets stricter. -/
theorem HasWilsonTailAtComplexPairs.norm_wilsonTail_sub_le {r : ℝ}
    (h : h𝒳.HasWilsonTailAtComplexPairs hL 𝔫 R s hX { 𝒵 with chain := 𝒵.chain.withRadius r }
      f U C₀ δ C₂₄ Kc β rd η)
    {φ : ℕ → Site S.size → ℝ} (hφ : ℓ.AreCutoffs φ)
    {q₀ q : PairOn N Y} {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size}
    (hq₀ : IsLayerPairOver S.toCubeSystem G (h𝒳.chainNewSeq hL).Ω n S.α₀ S.α₁ U q₀)
    (hq : IsLayerPairOver S.toCubeSystem G (h𝒳.chainNewSeq hL).Ω n S.α₀ S.α₁ U q)
    (h₀ : h𝒳.AreBodyLinksDefined hL 𝔫 R s X 𝒵 f q₀.toConfig H₁ H₂ H₃)
    (h₁ : h𝒳.AreBodyLinksDefined hL 𝔫 R s X 𝒵 f q.toConfig H₁' H₂' H₃')
    (h₀' : h𝒳.AreBodyLinksDefined hL 𝔫 R s X { 𝒵 with chain := 𝒵.chain.withRadius r }
      f q₀.toConfig H₁ H₂ H₃)
    (h₁' : h𝒳.AreBodyLinksDefined hL 𝔫 R s X { 𝒵 with chain := 𝒵.chain.withRadius r }
      f q.toConfig H₁' H₂' H₃') :
    ‖h𝒳.wilsonTail hL 𝔫 R s hX φ 𝒵 q.toConfig f H₁' H₂' H₃' -
      h𝒳.wilsonTail hL 𝔫 R s hX φ 𝒵 q₀.toConfig f H₁ H₂ H₃‖ ≤
      wilsonTailComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc (S.coupling n) β
        (ℓ.wilsonCount P.toOperationParams X
          (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc) rd := by
  rw [h₁.wilsonTail_eq_withRadius h₁' hX, h₀.wilsonTail_eq_withRadius h₀' hX]
  exact h.2 hφ ⟨hq₀, h₀'.third⟩ ⟨hq, h₁'.third⟩

end Label.AreSmallOld

/-! ### At the fields of a term -/

namespace Label.RChoice

variable {r : ℝ} {L : ℕ} {S : ParameterSystem} {n : ℕ} {ℓ : Label S.toCubeSystem n}
  (c' : DensityConstants S.toCubeSystem G) {ρ : ℓ.RChoice}
  (hρ : ρ.TreatsSmallOld (c'.op n).toOperationParams) (hL : 28 ≤ S.L)
  (𝔫 : StageNumbers S.toCubeSystem G)
  (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (c₉ B₈ : ℝ)
  (z : Finset (S.pi n ℓ.ord_le).Idx → BoxPairCentre S.toCubeSystem n G)
  (V : Data G S.toScales) (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
  (ν : FlowNumbers) (ϑ₁ aᵥ rd εs α CR : ℝ) (BΛ : ℝ → ℝ) (v : Site S.size → G.carrier)
  (Λ C₀ δ C₂₄ Kc b η : ℝ)

/-- **The complex tail at the fields of a term** (Core, `lem:wilson-tail-complex`,
`lem:component-hypotheses`(i), (ii)). At every tested field, every continuation `U₀` of the new
background and the corresponding component fields, one centre works on all `Y ⊇ 𝖻_X^{∼2}`.
At radius `C_d (Λa_⋆)` the two terms of `HasWilsonTailAtComplexPairs` bound the difference in
layer units, with `β ≤ b` bounding the decrements of `g_i⁻²` for `h ≤ i ≤ n` and `r_⋄ = √ĝ_n`.
The additional conclusion retains the estimate at any smaller radius `C_d d` with regular
data at `d`, in particular the earlier case `d = 2a_⋆` when available. -/
def IsWilsonTailComplexTerm : Prop :=
  ∀ {Vn : GField G (S.cellNum n)},
  ρ.IsTestedOperationField c' 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V Vn →
  ∀ {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {U₀ : GField G S.size},
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U₀ =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData (c'.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  ∀ {f : Finset (S.pi n ℓ.ord_le).Idx →
    ComponentFields S.toCubeSystem n (c'.op n).toOperationParams G},
  f X = (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v) U₀ →
  ∃ 𝒵 : ℓ.BodyCentre (c'.op n).toOperationParams G 𝔫.cubeTest.hG,
    hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ rd εs (CR * α)
      (BΛ ((1 + ν.βd) / 2) * (S.M * α)) ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩
      ⟨Data.averages 𝔫.cubeTest.hr U₀, U₀, Kd.Cd * εs, Kd.B₆⟩ U₀ ∧
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U : SupportField G Y},
    SupportField.restrict Y U₀ = U →
    ∀ {β : ℝ}, β ≤ b → (∀ i, (c'.op n).oldOrder n ≤ i → i ≤ n →
      |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
    hρ.HasWilsonTailAtComplexPairs hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX
      { 𝒵 with chain := 𝒵.chain.withRadius (Kd.Cd * (Λ * (c'.op n).aStar)) }
      f U C₀ δ C₂₄ Kc β rd η ∧
    ∀ d ∈ Set.Icc 0 (Λ * (c'.op n).aStar),
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
        (AreSmallOld.bodyCentre ρ.treated 𝔫 X 𝒵 f).data d →
      hρ.HasWilsonTailAtComplexPairs hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX
        { 𝒵 with chain := 𝒵.chain.withRadius (Kd.Cd * d) } f U C₀ δ C₂₄ Kc β rd η

variable {c' hρ hL 𝔫 R c₉ B₈ z V K Kd ν ϑ₁ aᵥ rd εs α CR BΛ v Λ C₀ δ C₂₄ Kc b η}

/-- **On the Core's domain `𝖻_X^{∼3}`** (`lem:wilson-tail-complex`, `lem:wilson-configurations`).
The base is the restriction of `U_n` itself. Its continuation by `1` supplies the fields and
centres. The exponential and coupling terms in layer units are as in
`HasWilsonTailAtComplexPairs`, with the bound `β` on the inverse square decrements. -/
theorem IsWilsonTailComplexTerm.exists_hasWilsonTailAtComplexPairs_bodyDomain
    (h : IsWilsonTailComplexTerm c' hρ hL 𝔫 R c₉ B₈ z V K Kd ν ϑ₁ aᵥ rd εs α CR BΛ v
      Λ C₀ δ C₂₄ Kc b η)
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
    (hZr : Zr = ⟨Data.averages 𝔫.cubeTest.hr (Un.extend 1), Un.extend 1, Kd.Cd * εs, Kd.B₆⟩)
    {β : ℝ} (hβb : β ≤ b) (hβ : ∀ i, (c'.op n).oldOrder n ≤ i → i ≤ n →
      |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) :
    ∃ 𝒵 : ℓ.BodyCentre (c'.op n).toOperationParams G 𝔫.cubeTest.hG,
      hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ rd εs (CR * α)
        (BΛ ((1 + ν.βd) / 2) * (S.M * α)) Zr Zr (Un.extend 1) ∧
      hρ.HasWilsonTailAtComplexPairs hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX
        { 𝒵 with chain := 𝒵.chain.withRadius (Kd.Cd * (Λ * (c'.op n).aStar)) }
        f (Finset.restrict₂ (π := fun _ ↦ G.carrier)
          (bondsIn_mono (hρ.bodyDomain_subset_chainNewSupport hX le_rfl)) Un)
        C₀ δ C₂₄ Kc β rd η := by
  subst Zr
  obtain ⟨𝒵, h𝒵, H⟩ := h hVn hX ((SupportField.restrict_extend 1 Un).trans hUn) hf
  refine ⟨𝒵, h𝒵, (H (bodyDomain_mono (Nat.le_succ 2)) ?_ hβb hβ).1⟩
  exact hρ.restrict_bodyDomain_extend hX le_rfl Un 1

end Label.RChoice

/-! ### Along all runs -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **A choice of the decrement bound for the tail** (Core, `lem:wilson-tail-complex`,
[WL] `prop:construction-admissible`). On every scale `i ≤ k` of a history, the absolute
decrement of the inverse square coupling is at most `b^* + C_W` in the tube window. -/
theorem abs_sub_inv_sq_coupling_le (S : PC.TubeSetting) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) {i : ℕ} (hi : i ≤ S.k) :
    |((S.parameterSystem x).coupling (i - 1) ^ 2)⁻¹ - ((S.parameterSystem x).coupling i ^ 2)⁻¹| ≤
      PC.toTubeClass.bUpp + S.tube.CW := by
  cases i with
  | zero =>
    rw [Nat.zero_sub, sub_self, abs_zero]
    exact add_nonneg (S.tube.b'_pos.le.trans S.tube.b'_le_bUpp) S.tube.CW_nonneg
  | succ j =>
    simpa only [parameterSystem_coupling, Nat.add_sub_cancel, zpow_neg, zpow_ofNat] using
      hx.abs_sub_le hi

/-- **The complex tail at the terms of a run** (Core, `lem:wilson-tail-complex`). For every
history and term of the fresh density at order `n+1`, wherever the integrand is nonzero, there
are box centres and a gauge of the boxes as in `prop:chain-regular`. The exponential and coupling
terms of `IsWilsonTailComplexTerm` with `r_⋄ = √ĝ_{n+1}` bound the change in layer units over
each continuation of the new background, with sum at most `η` for decrements bounded by `b`.
One can take `b = b^* + C_W` for tubes with the chosen window constant `C_W`
(`abs_sub_inv_sq_coupling_le`). -/
def HasWilsonTailComplexTerms (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (Kd : BackgroundFieldNumbers) (B₃ Cϑ Cp Cα C₀ c₉ B₈ : ℝ) (ν : FlowNumbers)
    (ϑ₁ aᵥ CR : ℝ) (BΛ : ℝ → ℝ) (ε₀ Kα Λ CT δ C₂₄ Kmove b η : ℝ) : Prop :=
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
        Label.RChoice.IsWilsonTailComplexTerm (S := S.parameterSystem x) 𝔇.c hρ 𝔇.hL
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R c₉ B₈ z (t.data y)
          𝔇.c.minimiser Kd ν ϑ₁ aᵥ √(S.ref (n + 1)) εs
          (Kα * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (n + 1)) CR BΛ v
          Λ CT δ C₂₄ Kmove b η

end ParameterConstants.TubeSetting

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers} [ConnectedSpace G.carrier]

open ParameterConstants.TubeSetting in
/-- **The complex tail at all terms with the centres of the runs**, uniformly for small `γ`
(Core, `lem:wilson-tail-complex`, `lem:component-hypotheses`, `sec:constants`). Choose `Λ ≥ 2` and
the lower bound of `M_c`, the box and comparison constants, then `K_⋄, C_T` and the upper bound of
`a_⋆`. For each such `a_⋆`, the admissible numbers, block size, decrement bound and tolerance
come before `γ`. The box fields on `𝐁₀` and the forms on `D*_j` have sizes `δ'_n` and `δ'_j`,
respectively, hence are at most `c_f`. The bound of `HasWilsonTailAtComplexPairs` on every
`Y ⊇ 𝖻_X^{∼2}` has sum at most `η` with the layer count of the body and depth of
`def:admissible`. -/
theorem HasSupportMovedMinimiser.exists_eventually_hasWilsonTailComplexTerms
    (hL : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ Λ ϱ : ℝ, 2 ≤ Λ ∧ ∀ {eMc : ℕ} (b : K.BoxConstants hr hG eMc) {c₁₀ c₁₄ C₂₄ : ℝ},
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc b.c₉ b.B₈ c₁₀ c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      128 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
      ∃ Kmove CT a₀ : ℝ, 1 ≤ Kmove ∧ 0 ≤ CT ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ (C : PreCouplingConstants L) (B : ℝ) {η : ℝ}, 0 < η →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
        {O : OldTestsConstants} {Kc : CriticalExpansionNumbers} {ν : FlowNumbers}
        {M₀ B₃ Cϑ Cp Cα C₀ c₀ A c a C₁ ϑ₁ aᵥ CR Kα : ℝ} {α₁ : ℕ → ℝ} {BΛ : ℝ → ℝ},
        S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O →
        𝔇.c.HasOperationNumbers M₀ aStar → 𝔇.s = b.smallness S.cubeSystem.M →
        S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
        S.HasWilsonTailCentreTerms 𝔇 Kd Kc B₃ Cϑ Cp Cα C₀ α₁ b.c₉ b.B₈ ν ϑ₁ aᵥ CR BΛ c Kα →
        S.HasWilsonTailComplexTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ b.c₉ b.B₈ ν ϑ₁ aᵥ CR BΛ c Kα
          Λ CT Q.δ₂ C₂₄ Kmove B η := by
  obtain ⟨Λ, cb, hΛ, hcb, Hbase⟩ :=
    Label.RChoice.IsChainRegularTerm.exists_isRegularData_bodyCentre hr hG hL K.one_le_B₃
  have hΛ₀ : 0 < Λ := by linarith
  obtain ⟨ϱ, H⟩ := hS.exists_norm_wilsonTail_sub_le hL hK
  refine ⟨Λ, ϱ, hΛ, ?_⟩
  intro eMc b c₁₀ c₁₄ C₂₄ hMc hϱ hc₁₀ hc₁₄ hC₂₄ hbox Kd' Q hcomp hlog
  obtain ⟨Kmove, CT, a₀, hKmove, hCT, ha₀, H⟩ := H hMc hϱ b.isFreeDataConstants
    b.isBoxGeneralConstants hc₁₀ hc₁₄ hC₂₄ hbox hcomp hlog Λ hΛ
  refine ⟨Kmove, CT, min a₀ (min cb K.a₁v / Λ), hKmove, hCT,
    lt_min ha₀ (div_pos (lt_min hcb K.a₁v_pos) hΛ₀), fun aStar ha haa C B η hη ↦ ?_⟩
  obtain ⟨haa, haΛ⟩ := le_min_iff.1 haa
  rw [le_div_iff₀' hΛ₀] at haΛ
  obtain ⟨cf, hcf, H⟩ := H aStar ha haa
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  let p := (C.toParameterConstants γ₁ hγ₁).admissibleConstants
  obtain ⟨γ₂, hγ₂, H⟩ := H p (L ^ C.m) B
  obtain ⟨γ₃, hγ₃, Hη⟩ := p.exists_wilsonTailComplexBound_le (by omega : 1 < L) (L ^ C.m)
    hCT Q.δ₂_pos (zero_le_one.trans hC₂₄) hKmove aStar B hη
  filter_upwards
    [(eventually_couplingThreshold_ref C.A₁ C.p₁ (eventually_le_nhds hcf)).atConstants C,
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hγ₁.γ_pos
        (lt_min hγ₂ hγ₃)))] with γ hδ hγle hγ S 𝔇 O Kc ν M₀ B₃ Cϑ Cp Cα C₀ c₀ A c a C₁ ϑ₁ aᵥ CR Kα
      α₁ BΛ hR hnum hop hs hN hterms β x hx n hn t ht ρ hρ R T y hy
  obtain ⟨z, v, W₀, hreg, εs, ε', hε, -, -, hpart, hcentre⟩ := hterms β x hx hn t ht hρ hy
  refine ⟨z, v, W₀, hreg, εs, hε, ?_⟩
  intro Vn hVn X hX U₀ hUn f hf
  rw [hs] at hpart hreg
  obtain ⟨Z, hZ, -⟩ := hpart 0 hVn.toIsOperationField hX hUn
  obtain ⟨𝒵, heq, h𝒵⟩ := hcentre hVn hX hZ hf
  refine ⟨𝒵, h𝒵, ?_⟩
  intro Y hY U hU βm hβb hβ
  obtain ⟨hg₁, hg₂, hg₃⟩ : S.ref S.k ≤ γ₁ ∧ S.ref S.k ≤ γ₂ ∧ S.ref S.k ≤ γ₃ := by
    rw [le_min_iff, le_min_iff] at hγle
    have hg : S.ref S.k ≤ γ := S.tube.ref_le_gamma _
    exact ⟨hg.trans hγle.1, hg.trans hγle.2.1, hg.trans hγle.2.2⟩
  have hadm : (S.parameterSystem x).IsAdmissible p S.ref :=
    { S.isAdmissible_parameterSystem hx with ref_k_le_gamma := hg₁ }
  have haS : (𝔇.op (n + 1)).aStar = aStar := (hop _).2
  have hdep := hR.depth_eq (n + 1)
  have hβ₀ := (abs_nonneg _).trans (hβ (n + 1) (hρ X hX).oldOrder_lt.le le_rfl)
  have hsep : t.label.Separated := by
    obtain ⟨i, rfl⟩ := ht
    exact (Density.isSpaced_label_stepOpt (S.isSpaced_label_historyDensity 𝔇 β x n _) _ i).separated
  have hδ' (j) : (𝔇.op (n + 1)).δ' j ≤ cf := by
    rw [hR.δ'_eq]
    exact hδ hγ S j
  have hnumS := hN.isStageNumbers x hx (n + 1) hn
  have hsys : StageNumbers.HasSystemNumbers (S := S.parameterSystem x)
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (n + 1) :=
    (hR.isSystemConstants x).hasSystemNumbers hn
  obtain rfl := hnum.r_eq
  obtain rfl := hnum.eMc_eq
  have he : 𝔇.c.minimiser = K := eq_of_heq (Sigma.mk.inj hnum.minimiser_eq).2
  subst K
  have hbody := Hbase rfl rfl rfl hnumS.minimiserSetting.isMinimalOrbit
    (P := 𝔇.op (n + 1)) (by rw [haS, hnumS.minimiserSetting.a₁v_eq]; exact haΛ)
    hreg hVn.toIsOperationField h𝒵.isWilsonPartCentreAt
    (by rw [hZ.chainAt_newBackgroundFields heq (f := f X) (by rw [hf]; rfl)]
        exact hZ.chain.toIsNewBackgroundCentre)
  refine (and_iff_right_of_imp ?_).mpr ?_
  · exact fun H' ↦ H' _ ⟨mul_nonneg hΛ₀.le (𝔇.op (n + 1)).aStar_pos.le, le_rfl⟩
      hbody
  intro d hd hdreg
  refine ⟨Hη hadm rfl rfl hg₃ _ haS _ hn (hρ X hX).oldOrder_lt hdep hβ₀ hβb ?_
    ((hρ X hX).wilsonCount_bodyDomain_le 𝔇.hL _), ?_⟩
  · unfold Label.wilsonCount
    positivity
  intro φ hφ q₀ q H₁ H₂ H₃ H₁' H₂' H₃' hq₀ hq
  have hz := h𝒵.isWilsonPartCentreAt.withRadius hdreg
  rw [haS] at hd
  refine H hadm rfl hg₂ hnumS.minimiserSetting hnumS.usesMeanTransports hsys haS hdep hsep hφ
    hβb hβ hY hU hd.1 hd.2 hz (fun i hi u hu ↦ ?_) (fun m hm ↦ ?_) hq₀ hq
  · exact (h𝒵.isRealFields.box i hi u hu).imp_right fun h ↦ h.trans (hδ' _)
  · exact (congrArg Norm.norm (congrFun₂ h𝒵.isWilsonPartCentreAt.label.coord_eq m hm)).symm.trans_le
      ((h𝒵.isRealFields.norm_coord_le m hm).trans (hδ' _))

/-- **The Wilson tail at complex pairs along the runs** (Core, `lem:wilson-tail-complex`,
`sec:constants`). Choose `Λ ≥ 2`, then fix the comparison and box numbers and choose `K_⋄, C_T`
before `a_⋆`.
Use the choices of the runs with centres (`HasWilsonTailCentreRuns`), reducing the upper
bound of `a_⋆`. For each decrement bound `B` and tolerance `η > 0`, at every term of every run
for small `γ`, the sum of the exponential and coupling bounds in layer units on each
`Y ⊇ 𝖻_X^{∼2}` is at most `η`, under the conditions of `IsWilsonTailComplexTerm`. -/
theorem MinimiserConstants.BoxConstants.HasWilsonTailCentreRuns.exists_hasWilsonTailComplexRuns
    (hL : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ Λ ϱ : ℝ, 2 ≤ Λ ∧ ∀ {eMc : ℕ} (b : K.BoxConstants hr hG eMc) {c₁₀ c₁₄ C₂₄ : ℝ},
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → 0 < c₁₀ → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc b.c₉ b.B₈ c₁₀ c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      128 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
      ∃ Kmove CT a₀ : ℝ, 1 ≤ Kmove ∧ 0 ≤ CT ∧ 0 < a₀ ∧
      ∀ {e eM₂ : ℕ} {Qstep : StepConstants} {Kc : CriticalExpansionNumbers}
        {c₀ A c a C₂₄' C₀ C₁ CR : ℝ} {BΛ : ℝ → ℝ} {aᵥ Kα : ℝ},
      b.HasWilsonTailCentreRuns e eM₂ Qstep Kd Kc c₀ A c a C₂₄' C₀ C₁ CR BΛ aᵥ Kα →
      ∃ aCirc > 0, aCirc ≤ a₀ ∧ PreCouplingConstants.ExistsChoice (L := L) G e eM₂ eMc Qstep fun C ↦
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
        b.HasWilsonTailRuns C Qstep.O Kd Kc c₀ A c a C₂₄' C₀ C₁ aStar ∧
        ∀ (M₀ B : ℝ) {η ϑ₁ : ℝ} {ν : FlowNumbers}, 0 < η → 0 < ϑ₁ →
        ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.radius ≤ Kd.Cd * c → ν.bound = Kd.B₆ →
        -1 < ν.βd → ν.βd < 1 →
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G)
          {B₃ Cϑ Cp Cα : ℝ}, S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Qstep.O →
          𝔇.c.HasOperationNumbers M₀ aStar → S.IsOperationNumbers 𝔇 →
          (∀ x, S.tube.IsHistory S.K S.k x → ∀ j < S.k,
            𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
          𝔇.s = b.smallness S.cubeSystem.M → S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ →
          S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ (fun n ↦ C₁ * (𝔇.op n).aStar) →
          S.HasChainRegularTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ →
            S.HasWilsonTailComplexTerms 𝔇 Kd B₃ Cϑ Cp Cα C₀ b.c₉ b.B₈ ν ϑ₁ aᵥ CR BΛ c Kα
              Λ CT Q.δ₂ C₂₄ Kmove B η := by
  obtain ⟨Λ, ϱ, hΛ, H⟩ := hS.exists_eventually_hasWilsonTailComplexTerms hL hK
  refine ⟨Λ, ϱ, hΛ, ?_⟩
  intro eMc b c₁₀ c₁₄ C₂₄ hMc hϱ hc₁₀ hc₁₄ hC₂₄ hbox Kd' Q hcomp hlog
  obtain ⟨Kmove, CT, a₀, hKm, hCT, ha₀, H⟩ := H b hMc hϱ hc₁₀ hc₁₄ hC₂₄ hbox hcomp hlog
  refine ⟨Kmove, CT, a₀, hKm, hCT, ha₀, ?_⟩
  intro e eM₂ Qstep Kc c₀ A c a C₂₄' C₀ C₁ CR BΛ aᵥ Kα h
  obtain ⟨aCirc, ha, h⟩ := h
  refine ⟨min aCirc a₀, lt_min ha ha₀, min_le_right _ _, h.mono fun C _ _ h aStar haS ha' ↦ ?_⟩
  obtain ⟨haa, h₀⟩ := le_min_iff.1 ha'
  obtain ⟨Hruns, Hcentre⟩ := h aStar haS haa
  refine ⟨Hruns, ?_⟩
  intro M₀ B η ϑ₁ ν hη hϑ₁ hν₀ hν₁ hνr hνb hβ hβ₁
  filter_upwards [Hcentre M₀ hϑ₁ hν₀ hν₁ hνr hνb hβ hβ₁, H aStar haS h₀ C B hη]
    with γ Hcentre Hpair hγ S 𝔇 B₃ Cϑ Cp Cα hR hnum hop hopn hstep hs hN hthird hreg
  exact Hpair hγ S 𝔇 hR hnum hop hs hN
    (Hcentre hγ S 𝔇 hR hnum hop hopn hstep hs hN hthird hreg)

end CoreLean.WilsonLoop
