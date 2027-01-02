module

public import CoreLean.WilsonLoop.Core.BodySecondConfig
public import CoreLean.WilsonLoop.Core.CentredMinimiserRegular
public import CoreLean.WilsonLoop.Core.ChainFieldsTrivial
public import CoreLean.WilsonLoop.Core.ChainFirstNearBoxes
public import CoreLean.WilsonLoop.Core.ChainFirstOutput
public import CoreLean.WilsonLoop.Core.ChainSecondBoundary
public import CoreLean.WilsonLoop.Core.ChainSecondTrivial

/-!
# The first configuration of the body at a real pair — `prop:first-configuration`

This file applies `prop:first-configuration` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) on the domain `𝖻_X^{∼2}` of the body, at a real pair and
without a hypothesis on the second configuration: `c₃` is there a gauge field with small
plaquettes, it is regular, with its current, and it is near the trivial configuration in the box of
`X`.  These are the properties of `c₃` which the field `𝐇₂` uses.

## Main definitions and statements

* `Label.AreSmallOld.IsRealFirstArgument`: the hypotheses on the pair and on the centre, with the
  base and the fluctuation of `Label.AreSmallOld.IsRealFirstBase`; they can be met
  (`Label.AreSmallOld.exists_isRealFirstArgument_one`).
* `MinimiserConstants.exists_isRealMinimiser_and_isFirstConfigNearBoxes`: the gauge field.
* `MinimiserConstants.exists_restrict_mem_regularFields_of_isRealMinimiser_body`: a real minimiser
  on `𝖻_X^{∼2}` with plaquettes of the size `α` lies in `𝔘(2B₃L²α)`.

## Implementation notes

`MinimiserConstants.exists_areBodyConfigsReal_of_isSecondArgument` gives the first two
configurations together, from hypotheses on the field `𝐇₂` as well.  Here `𝐇₂` is still to be
formed, so the first configuration is treated alone, and its plaquettes are bounded by `ς` and not
by `Mς`.

## References

* Core `prop:first-configuration`, `thm:minimiser`, `def:chain-pair`, `def:chain-base`,
  `lem:boundary-field-second`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField

open scoped Label

variable {N : ℕ}

/-! ### The arguments of the chain and the first configuration -/

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}

/-- The reference data of the chain in the box of a component are `V₀[𝐔]` (Core,
`def:chain-pair`(i)). -/
theorem cutReference_pairArguments {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {V : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ 𝒳) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.treatedBoxBonds P X) :
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f H₁ H₂ H₃).cutReference n b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages V n) n b.1 b.2 := by
  simp only [pairArguments, ComplexData.ofLayer, Pi.mulSingle_eq_same]
  exact h𝒳.glueBoxes_of_mem hX hb

/-- The hypotheses of `prop:first-configuration` on a pair read of the arguments of the chain the
configuration, the form `𝐇₃` and the fields of the boxes, so they hold for the arguments which are
formed of a centre of the body (Core, `def:chain-pair`(i)). -/
theorem IsFirstArgument.pairArguments
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ : ℝ} {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
    {A : ℓ.ChainArguments N}
    (h : h𝒳.IsFirstArgument hL 𝔫 R s ν Y 𝒵.box Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    (H₁ H₂ : Form1 N C.size) :
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y 𝒵.box Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A'
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 A.config f H₁ H₂ A.form₃) :=
  { h with
    boxField_eq := fun X hX _ b hb ↦ by
      simp only [AreSmallOld.pairArguments]
      exact h𝒳.glueBoxes_of_mem hX hb }

/-- **The first configuration of the body at real data is a real minimiser** (Core,
`prop:first-configuration`, `def:chain-pair`(iii)): `IsFirstConfig.exists_isRealMinimiser` on
`𝖻_X^{∼2}`, with the plaquettes in terms of a bound `ς` of the sources and of the function `E°`. -/
theorem IsFirstConfig.exists_isRealMinimiser_of_isSourceBound
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {ν : FlowNumbers} {V : Config N C.size}
    {H₁ H₂ H₃ : Form1 N C.size} {Cfl Cl e t τ₀ ς : ℝ} {𝔄 y : Form1 N C.size}
    {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {B : FlowBase N C.toScales}
    {Zr : MinimiserCentre G C.toScales}
    (h : h𝒳.IsFirstConfig hL 𝔫 ν (ℓ.bodyCubes X 2) (𝒵.chainAt (f X)) ℓ.supportPlus Cfl Cl e B 𝔄
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f H₁ H₂ H₃) y k) (hν : ν.a₀v = 𝔫.cubeTest.a₀v)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) t)
    (hB : (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict _ (𝒵.chainAt (f X)).base) Zr τ₀ B)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e) (heς : e ≤ ς)
    (hm : h𝒳.IsSourceBound hL 𝔫 ν (ℓ.bodyCubes X 2) (𝒵.chainAt (f X)) 𝔄 H₃ ς)
    (ht : 0 ≤ t) (htN : √N * t ≤ 1 / 512) (hτm : τ₀ + 2 * Cfl * (2 + Cl) * ς ≤ 1 / 1024)
    (hW : ∀ b ∈ bondsIn (ℓ.bodyDomain X 3), B.config b.1 b.2 ∈ G.carrier)
    (hy : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).X,
      y b.1 b.2 ∈ G.lie) (hk : ∀ x ∈ ℓ.bodyDomain X 2, k x ∈ G.carrier) :
    ∃ F : GField G C.size,
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 2) 𝔫.cubeTest.a₀v
          (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodyFirstData hL 𝔫 R s 𝒵 f V H₁ H₂ H₃) F
              (t + 20 * (τ₀ + 2 * Cfl * (2 + Cl) * ς)) := by
  have hsupp : ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 = ℓ.bodyDomain X 2 :=
    inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num))
  have h₃ : (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.bodyDomain X 2) = ℓ.bodyDomain X 3 :=
    Label.enlargeSites_bodyDomain (k := 2) (l := 1)
  have H := h.exists_isRealMinimiser hX hν hZ.isReferenceField hB.isBaseRep
    (fun x hx ↦ h.unitNorm_le_mul hδ hCfl hCl he heς hm hx) ht htN hτm
      (fun b hb ↦ hW b (bondsIn_mono (inter_subset_left.trans h₃.subset) hb)) hy
        fun x hx ↦ hk x (mem_inter.1 hx).1
  rwa [hsupp] at H

/-- The bound of the sources of a body is nonnegative: its domain is not empty. -/
theorem IsSourceBound.nonneg_body {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {ν : FlowNumbers} {Z : ℓ.ChainCentre G} {𝔄 H : Form1 N C.size} {m : ℝ}
    (h : h𝒳.IsSourceBound hL 𝔫 ν (ℓ.bodyCubes X 2) Z 𝔄 H m) : 0 ≤ m := by
  obtain ⟨x, hx⟩ := CubeGrid.unionSites_nonempty.2 (h𝒳.areConfigDomains_bodyCubes hX).first.nonempty
  exact (add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
    LocalisedSetting.unitNormOn_nonneg).trans (h x
      ((h𝒳.bodyDomain_inter_linkSupport_union hX (k := 2) (by norm_num)).symm.subset hx))

/-- A gauge field which is on `𝖻_X^{∼2}` the minimiser about the centre of the first link is there
the first configuration of the body (Core, `def:chain-pair`(iii)). -/
theorem eqOnBondsIn_firstConfig_of_isRealMinimiser
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {V : Config N C.size}
    {H₁ H₂ H₃ : Form1 N C.size} {F : GField G C.size} {a₀v α : ℝ}
    (h : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRealMinimiser 𝔫.cubeTest.hG
      (ℓ.bodyDomain X 2) a₀v (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
        (h𝒳.bodyFirstData hL 𝔫 R s 𝒵 f V H₁ H₂ H₃) F α) :
    EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
      (ℓ.bodyDomain X 2) (𝒵.chainAt (f X)) (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f H₁ H₂ H₃))
        F.toConfig := by
  have hsupp : ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 = ℓ.bodyDomain X 2 :=
    inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num))
  rw [firstConfig_eq_centredMinimiser, hsupp]
  exact h.eq

end Label.AreSmallOld

/-! ### The first configuration of the body -/

section Body

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **A base and a fluctuation of a real pair for `prop:first-configuration`** (Core,
`prop:first-configuration`, `def:chain-base`, `lem:boundary-field-second`), on the domain
`𝖻_X^{∼2}`, at a configuration `𝐔 = V` and a form `𝐇₃`: a base `W₀` of the size `τ₀`, a fluctuation
`𝔄` and a form `A'` with the hypotheses of the proposition.  The base, its transformation, `𝔄` and
`𝐇₃` are real; in the box of `X` the gauge field `U` of the centre has a frame with the exponent `β`
and the constant `t_Λ` (`def:chain-base`(ii)); and `m` bounds `n_𝔄 + n^∂_{𝐇₃}`.  The number `ς` is
`ς₃` of `lem:boundary-field-second`: it bounds the sum
`t + τ₀ + t_Λ + m + (C₂₄ + 32000B₈)M⁷ε`. -/
structure Label.AreSmallOld.IsRealFirstBase {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ν : FlowNumbers)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G)
    (Zr : MinimiserCentre G C.toScales) (hr : G.IsLogRadius r)
    (c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε ς : ℝ) (V : Config N C.size) (H₃ : Form1 N C.size)
    (β tΛ τ₀ m : ℝ) (B : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size) : Prop where
  /-- `t_Λ ≥ 0`. -/
  tΛ_nonneg : 0 ≤ tΛ
  /-- The gauge field of the centre has a frame in the box of `X`. -/
  exists_isBoxFrame : ∃ v A₀, IsBoxFrame C.toScales G n β tΛ
    (ℓ.treatedBox P.toOperationParams X) 𝒵.chain.base.toConfig v A₀
  /-- The hypotheses of the proposition on the base and the arguments. -/
  isFirstArgument : h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
    (𝒵.chainAt (f X)) hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A'
      (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f 0 0 H₃)
  /-- The base, the fluctuation and `𝐇₃` are real. -/
  real : ∀ b ∈ bondsIn (ℓ.bodyDomain X 3), B.config b.1 b.2 ∈ G.carrier ∧ 𝔄 b.1 b.2 ∈ G.lie ∧
    H₃ b.1 b.2 ∈ G.lie
  /-- The transformation of the base is real. -/
  gauge_mem : ∀ x ∈ ℓ.bodyDomain X 2, B.gauge x ∈ G.carrier
  /-- The bound of the sizes of `𝔄` and `𝐇₃`. -/
  isSourceBound : h𝒳.IsSourceBound hL 𝔫 ν (ℓ.bodyCubes X 2) (𝒵.chainAt (f X)) 𝔄 H₃ m
  /-- The sum of the sizes is at most `ς`. -/
  le : t + τ₀ + tΛ + m + (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε ≤ ς

/-- **The hypotheses of `prop:first-configuration` for the body at a real pair** (Core,
`prop:first-configuration`, `def:chain-base`, `lem:boundary-field-second`), on the domain
`𝖻_X^{∼2}`, at a configuration `𝐔 = V` and a form `𝐇₃`.

The centre is that of the proposition with the reference constant `t`, its numbers are at most `a`,
and the pair has a base and a fluctuation as `Label.AreSmallOld.IsRealFirstBase` asks, with the
number `ς`.  The hypotheses can be met (`exists_isRealFirstArgument_one`). -/
structure Label.AreSmallOld.IsRealFirstArgument {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ν : FlowNumbers)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G)
    (Zr : MinimiserCentre G C.toScales) (hr : G.IsLogRadius r)
    (c₉ B₈ C₂₄ ρ B₆ a ϑ₁ C₃ t ε ς : ℝ) (V : Config N C.size) (H₃ : Form1 N C.size) : Prop where
  /-- The hypotheses on the reference field and the centres. -/
  centre : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
    (𝒵.chainAt (f X)) t
  /-- The numbers of the centres are small. -/
  numbers : (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v a
  /-- The hypotheses on the pair, with a real base and real forms, and the sum of the sizes. -/
  exists_base : ∃ β tΛ τ₀ m B 𝔄 A', h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t
    ε ς V H₃ β tΛ τ₀ m B 𝔄 A'

/-- The hypotheses on the pair with a larger bound of the numbers of the centres. -/
theorem Label.AreSmallOld.IsRealFirstArgument.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ν : FlowNumbers}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
    {Zr : MinimiserCentre G C.toScales} {hr : G.IsLogRadius r}
    {c₉ B₈ C₂₄ ρ B₆ a a' ϑ₁ C₃ t ε ς : ℝ} {V : Config N C.size} {H₃ : Form1 N C.size}
    (h : h𝒳.IsRealFirstArgument hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ a ϑ₁ C₃ t ε ς V H₃)
    (ha : a ≤ a') :
    h𝒳.IsRealFirstArgument hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ a' ϑ₁ C₃ t ε ς V H₃ :=
  { h with numbers := h.numbers.mono ha }

/-- The number `ς` of the hypotheses on the pair is not negative: it is at least the sum of the
sizes. -/
theorem Label.AreSmallOld.IsRealFirstArgument.nonneg {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ν : FlowNumbers}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
    {Zr : MinimiserCentre G C.toScales} {hr : G.IsLogRadius r}
    {c₉ B₈ C₂₄ ρ B₆ a ϑ₁ C₃ t ε ς : ℝ} {V : Config N C.size} {H₃ : Form1 N C.size}
    (h : h𝒳.IsRealFirstArgument hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ a ϑ₁ C₃ t ε ς V H₃)
    (hX : X ∈ 𝒳) (hC₂₄ : 0 ≤ C₂₄) (hB₈ : 0 ≤ B₈) (hε : 0 ≤ ε) : 0 ≤ ς := by
  obtain ⟨β, tΛ, τ₀, m, B, 𝔄, A', hB⟩ := h.exists_base
  have ht₀ := h.centre.nonneg
  have hτ₀ := hB.isFirstArgument.nonneg
  have hm₀ := hB.isSourceBound.nonneg_body hX
  have he : 0 ≤ (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε := by positivity
  linarith [hB.tΛ_nonneg, hB.le]

/-- **The hypotheses on the pair can be met** (Core, `prop:first-configuration`): they hold at the
trivial configuration and the form `𝐇₃ = 0`, for the trivial centre of the chain, under the
hypotheses of `exists_isFirstCentre_isFirstArgument_one` and for all numbers `ν` of the size `a`. -/
theorem Label.AreSmallOld.exists_isRealFirstArgument_one {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {eMc : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc)
    (hM₂ : eMc ≤ C.eM₂) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) {ν : FlowNumbers}
    {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).HasCollar
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).Y)
    {B₃ : ℝ} (H : MinimalOrbit 𝔫.cubeTest.hr
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).Y 𝔫.cubeTest.hG
        ν.a₀v ν.a₁v B₃)
    (ha₀ : 0 ≤ ν.a₀v) (ha₁ : 0 ≤ ν.a₁v) (hρ₀ : 0 ≤ ν.radius)
    (hbase : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsSupportBackgroundBase
      𝔫.cubeTest.hG (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).Y
        ν.a₀v 1 1 ν.radius ν.bound)
    {ε : ℝ} (hε : 0 < ε) (h16 : B₈ * (C.M : ℝ) ^ 16 * (2 * ε) ≤ c₉)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * (2 * ε) ≤ c₉) (ρ B₆ C₃ : ℝ) {C₂₄ a t ϑ₁ ς : ℝ} (ht : 0 ≤ t)
    (ha : ν.a₀v ≤ a) (hρ : ν.radius ≤ a) (hB : ν.bound * ν.radius ≤ a)
    (hϑ₁ : t + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₁)
    (hς : t + (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε ≤ ς)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) :
    ∃ z, h𝒳.IsRealFirstArgument hL 𝔫 R ν X { 𝒵 with chain := .trivial ℓ G ν, box := z }
      (fun _ ↦ .trivial C n P.toOperationParams G) ⟨1, 1, ν.radius, ν.bound⟩ hr c₉ B₈ C₂₄ ρ B₆ a ϑ₁
        C₃ t ε ς 1 0 := by
  obtain ⟨z, hZ, hA⟩ := exists_isFirstCentre_isFirstArgument_one hc h𝒳 hL h𝔫 hM₂ R
    (Y := ℓ.bodyCubes X 2) hY H ha₀ ha₁ hρ₀ hbase hε h16 h5 ρ B₆ C₃ ht le_rfl (τ₀ := 0) (ϑ₁ := ϑ₁)
      (by linarith)
  refine ⟨z, hZ, ⟨⟨ha, hρ, hB⟩, hB⟩, 1, 0, 0, 0, ⟨1, 0, 1⟩, 0, 0, ?_⟩
  exact {
    tΛ_nonneg := le_rfl
    exists_isBoxFrame := ⟨1, 0, isBoxFrame_one le_rfl _⟩
    isFirstArgument := hA.pairArguments (𝒵 := { 𝒵 with box := z }) 0 0
    real := fun _ _ ↦ ⟨one_mem _, G.zero_mem_lie, G.zero_mem_lie⟩
    gauge_mem := fun _ _ ↦ one_mem _
    isSourceBound := fun x _ ↦ by
      rw [← LocalisedSetting.unitNormOn_plusSites, LocalisedSetting.unitNormOn_zero,
        LocalisedSetting.unitNormOn_zero, add_zero]
    le := by linarith }

/-- **The first configuration of the body at a real pair is a regular field** (Core,
`thm:minimiser`(i), `prop:first-configuration`):
`IsRegularCentre.exists_regular_of_centredMinimiser_eq` on `𝖻_X^{∼2}`, for the new sequence
localised there and the centre of the first link.  A gauge field which is there the minimiser about
the centre, with plaquettes of the size `α`, lies in `𝔘(2B₃L²α)`; in particular its current is
bounded. -/
theorem MinimiserConstants.exists_restrict_mem_regularFields_of_isRealMinimiser_body
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers},
        K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
        0 ≤ ν.bound →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
        {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
        {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {Zr : MinimiserCentre G C.toScales},
        h𝒳.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) t →
        (𝒵.chainAt (f X)).HasSmallPolydisc ν.a₀v a →
      ∀ {V : ComplexData N C.toScales} {F₃ : GField G C.size} {α : ℝ},
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRealMinimiser 𝔫.cubeTest.hG
          (ℓ.bodyDomain X 2) 𝔫.cubeTest.a₀v
            (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) V F₃ α →
        0 ≤ α → (L : ℝ) ^ 2 * α ≤ a → 2 * ((L : ℝ) ^ 2 * α) ≤ K.a₁v →
        restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
          (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
            𝔫.cubeTest.hG (K.B₃ * (2 * ((L : ℝ) ^ 2 * α))) := by
  obtain ⟨a, ha, H⟩ :=
    DomainSeq.IsRegularCentre.exists_regular_of_centredMinimiser_eq (N := N) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν hK hMc hν₀ hν₁ hBd C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL X hX R s t 𝒵 f Zr hZ hsm V F₃ α hF₃ hα hαa hαv
  have hmT := C.two_le_mT
  have hyp := hK.minimiserHyp_firstSetting h𝔫 hMc h𝒳 hL (ℓ.bodyCubes X 2)
  have hcent := hZ.isRegularCentre
  have hYe : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites (ℓ.bodyCubes X 2))).Y =
      ℓ.bodyDomain X 2 := h𝒳.bodyDomain_inter_linkSupport_union hX (by norm_num)
  rw [hYe] at hyp hcent
  have hv := h𝔫.a₀v_eq
  have hCL := h𝔫.L_eq
  have hr𝔫 := h𝔫.r_eq
  rw [hν₀, hν₁] at hcent
  rw [hv] at hF₃
  have hZb := hZ.bound_eq
  have hΩ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).Ω (n + 1) = ∅ := by
    rw [Label.AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
  clear h𝔫 hZ
  subst hr𝔫 hCL
  exact (H rfl hmT hyp.toMinimiserUniquenessHyp hyp.hasCollar (hν₀ ▸ hsm.a₀v_le) hΩ hcent
    (hBd.trans_eq hZb.symm) hsm.radius_le hsm.bound_mul_radius_le hF₃.defined hF₃.eq hα hαa hαv
      fun i hi ↦ hF₃.plaqDev_le i (hi.trans ℓ.ord_le)).2.2

/-- **The first configuration of the body is near the trivial configuration in the box** (Core, the
proof of `lem:boundary-field-second`): `Label.AreSmallOld.exists_isFirstConfigNearBoxes` on the
domain `𝖻_X^{∼2}`, which contains the component `X` only, for the numbers of `thm:minimiser`. -/
theorem MinimiserConstants.exists_isFirstConfigNearBoxes_body (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∃ K₀ ≥ (1 : ℝ),
      ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}, K.IsMinimalOrbit hr hG →
        K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → 0 ≤ ν.bound →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
        {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
        {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {Zr : MinimiserCentre G C.toScales},
        h𝒳.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) t →
        (𝒵.chainAt (f X)).HasSmallPolydisc ν.a₀v a →
      ∀ {c₉ B₈ ρ B₆ C₃ τ₀ ε ϑ₁ Cfl Cl e ϑ ς : ℝ} {B : FlowBase N C.toScales}
        {𝔄 A' H₃ y : Form1 N C.size} {V : Config N C.size}
        {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
        h𝒳.IsFirstArgument hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈ ρ B₆ C₃
          t τ₀ ε ϑ₁ B 𝔄 A' (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f 0 0 H₃) →
        h𝒳.IsFirstOutput hL 𝔫 R s ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) 𝒵.box Zr
          (𝒵.chainAt (f X)) ℓ.supportPlus Cfl Cl e K₁ ϑ τ₀ ς B 𝔄
            (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f 0 0 H₃) h₀ y k →
        (∃ β tΛ, 0 ≤ tΛ ∧ tΛ ≤ ς ∧ ∃ v A₀, IsBoxFrame C.toScales G n β tΛ
          (ℓ.treatedBox P.toOperationParams X) 𝒵.chain.base.toConfig v A₀) →
        0 ≤ ϑ → 0 ≤ τ₀ → t ≤ ς → ϑ ≤ ς → τ₀ ≤ ς → C.M * ς ≤ c →
        h𝒳.IsFirstConfigNearBoxes hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 2)
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f 0 0 0).cutReference
            (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 2)
              (𝒵.chainAt (f X)) (h𝒳.pairArguments hL 𝔫 R s 𝒵 V f 0 0 H₃))
              ((9 / 4) ^ 2) (K₀ * (C.M * ς)) (K₀ * (C.M * ς)) (K₀ * (C.M * ς)) := by
  obtain ⟨a, ha, H⟩ := Label.AreSmallOld.exists_isFirstConfigNearBoxes (G := G) hr hG L
  refine ⟨a, ha, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c, hc, K₀, hK₀, H⟩ := H hK₁
  refine ⟨c, hc, K₀, hK₀, ?_⟩
  intro K eMc ν hK hMc hν₀ hBd C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL X hX R s t 𝒵 f Zr hZ hsm c₉ B₈ ρ B₆ C₃ τ₀ ε ϑ₁
    Cfl Cl e ϑ ς B 𝔄 A' H₃ y V k h₀ hA₁ hF hframe hϑ hτ₀ htς hϑς hτς hς
  obtain ⟨β, tΛ, htΛ, htΛς, hframe⟩ := hframe
  have hmT := C.two_le_mT
  have hcol := (hK.minimiserHyp_firstSetting h𝔫 hMc h𝒳 hL (ℓ.bodyCubes X 2)).hasCollar
  have hr𝔫 := h𝔫.r_eq
  exact H h𝔫.L_eq hmT hr𝔫 (h𝒳.areConfigDomains_bodyCubes hX).inter_union_treatedRegion hcol
    (hν₀ ▸ K.a₀v_pos.le) (hBd.trans_eq hZ.bound_eq.symm) hsm hZ hF
      (fun X' hX' h ↦ (hA₁.isBoxArgument.outer_eq hX' h).trans (by congr 1; exact hr𝔫.symm))
        (fun X' hX' h ↦ by
          obtain rfl := h𝒳.eq_of_subset_bodyCubes hX (by norm_num) hX' h
          exact hframe) (fun X' hX' _ b hb ↦
            Label.AreSmallOld.cutReference_pairArguments (H₁ := 0) (H₂ := 0) (H₃ := 0)
              hX' hb) hϑ hτ₀ htΛ htς hϑς hτς
              htΛς hς

/-- **The first configuration of the body at a real pair** (Core, `prop:first-configuration`,
`lem:boundary-field-second`).  There is `a > 0`, depending on `G`, `r_G` and `L` only, and for
numbers of `thm:minimiser`, `prop:free-data`, `prop:box-pair`, `lem:collar-flow` and
`lem:chain-link` there are `ϑ₁, c > 0` and `C'₃, Λ ≥ 1` with the following property.  At a real pair
with the hypotheses `Label.AreSmallOld.IsRealFirstArgument` and `Mς ≤ c` the first configuration
`c₃` is on `𝖻_X^{∼2}` a gauge field `F₃`, the minimiser about the centre, whose plaquettes in the
layers are at most `Λς` in their units; and in the box of `X` it is near the trivial configuration,
with the sizes `ΛMς`.  The number `Λ` is the maximum of `21 + 40C_fl(2 + C_l)` and of the constant
of the boxes. -/
theorem MinimiserConstants.exists_isRealMinimiser_and_isFirstConfigNearBoxes (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ →
      0 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ Λ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
          {Zr : MinimiserCentre G C.toScales} {t ς : ℝ} {V : Config N C.size}
          {H₃ : Form1 N C.size},
        h𝒳.IsRealFirstArgument hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ a ϑ₁
          C₃ t ε ς V H₃ → C.M * ς ≤ c →
        0 ≤ ς ∧ ∃ F₃ : GField G C.size,
          (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRealMinimiser 𝔫.cubeTest.hG
            (ℓ.bodyDomain X 2) 𝔫.cubeTest.a₀v
              (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
                (h𝒳.bodyFirstData hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f V 0 0 H₃) F₃ (Λ * ς) ∧
          h𝒳.IsFirstConfigNearBoxes hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 2)
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f 0 0 0).cutReference F₃.toConfig
              ((9 / 4) ^ 2) (Λ * (C.M * ς)) (Λ * (C.M * ς)) (Λ * (C.M * ς)) := by
  obtain ⟨a₁, ha₁, Hout⟩ := MinimiserConstants.exists_isFirstOutput (G := G) hr hG L
  obtain ⟨a₂, ha₂, Hnear⟩ :=
    MinimiserConstants.exists_isFirstConfigNearBoxes_body (G := G) hr hG L
  refine ⟨min a₁ a₂, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hc hc₁₀ hc₁₄
    hC₂₄ hbox hfl hl
  -- for a large `a^v_0` there is nothing to prove
  by_cases ha : K.a₀v ≤ a₁
  swap
  · refine ⟨1, one_pos, 1, one_pos, 1, le_rfl, 1, le_rfl, ?_⟩
    intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 R 𝒵 f Zr t ς V H₃ harg
    exact absurd ((hν₀ ▸ harg.numbers.a₀v_le).trans (min_le_left _ _)) ha
  obtain ⟨ϑ₁, hϑ₁, c₁, hc₁, C₃, hC₃, K₁, hK₁, Hout⟩ :=
    Hout hK hMc ha hν₀ hν₁ hδ hBd hc hfl hl hc₁₀ hbox
  obtain ⟨c₂, hc₂, K₂, hK₂, Hnear⟩ := Hnear hK₁
  have hCfl := hfl.nonneg
  have hCl := hl.nonneg
  have hB₈ := hc.one_le
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  -- the constants of the bounds of `𝔶₃` and of the plaquettes
  set K₃ := 2 * Cfl * (2 + Cl) with hK₃
  have hK₃₀ : 0 ≤ K₃ := by positivity
  have hΛ₁ : 1 ≤ 21 + 20 * K₃ := by linarith
  refine ⟨ϑ₁, hϑ₁, min (min c₁ (c₁₄ / (C₂₄ + 1)))
    (min (min ϑ₁ c₂) (min (1 / (1024 * (21 + 20 * K₃))) (1 / (512 * √(N : ℝ))))), by positivity,
    C₃, hC₃, max (21 + 20 * K₃) K₂, hΛ₁.trans (le_max_left _ _), ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 R 𝒵 f Zr t ς V H₃ harg hς
  obtain ⟨β, tΛ, τ₀, m, B, 𝔄, A', hB⟩ := harg.exists_base
  have htΛ := hB.tΛ_nonneg
  have hA₁ := hB.isFirstArgument
  have hreal := hB.real
  have hm := hB.isSourceBound
  have hle := hB.le
  have hZ := harg.centre
  simp only [le_min_iff] at h16 h5 hς
  obtain ⟨⟨h16, h14⟩, -⟩ := h16
  obtain ⟨-, ⟨hς₁, hς₂⟩, hς₄, hς₅⟩ := hς
  have hD := h𝒳.areConfigDomains_bodyCubes hX
  have hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    h𝔫.M₁_le (K.eM₁_le_of_mul_le hMc)
  -- the numbers are nonnegative
  have ht₀ := hZ.nonneg
  have hτ₀ := hA₁.nonneg
  have hm₀ := hm.nonneg_body hX
  have hM := C.one_le_cast_M
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hle' : t + τ₀ + tΛ + m + (C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * (B₈ * (C.M : ℝ) ^ 7 * ε)) ≤
      ς := by linarith
  have hς₀ : 0 ≤ ς := by linarith
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  rw [le_div_iff₀ (by positivity)] at h14 hς₄ hς₅
  have h14' : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ := by
    have h : (C.M : ℝ) ^ 7 * ε ≤ (C.M : ℝ) ^ 16 * ε := by
      gcongr
      norm_num
    have h' : 0 ≤ (C.M : ℝ) ^ 16 * ε := by positivity
    calc C₂₄ * (C.M : ℝ) ^ 7 * ε = C₂₄ * ((C.M : ℝ) ^ 7 * ε) := by ring
      _ ≤ C₂₄ * ((C.M : ℝ) ^ 16 * ε) := by gcongr
      _ ≤ (C.M : ℝ) ^ 16 * ε * (C₂₄ + 1) := by linarith
      _ ≤ c₁₄ := h14
  -- the first configuration
  obtain ⟨χ, hχ⟩ := (h𝒳.firstSetting 𝔫.toBoundaryParams hL
    (ℓ.bodyDomain X 2)).exists_isBoundaryCutoff (by omega) hM₁ 𝔫.one_le_eMc ℓ.ord_le
      (ℓ.bodyDomain X 2)
  obtain ⟨y, g, 𝒜, E₀, υ, h₀, -, -, hmap, H⟩ := Hout C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL
    (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) ℓ.supportPlus
      ((h𝒳 X hX).isActive.one_le_oldOrder.trans (P.oldOrder_le n)) hD ε hε h16 h5.1.1 h14' R t 𝒵.box
        Zr (𝒵.chainAt (f X)) (by linarith) hZ
          (harg.numbers.bound_mul_radius_reference_le.trans (min_le_left _ _)) χ hχ
  have hF := (H τ₀ ς B 𝔄 A' _ hA₁ (fun X' hX' _ b hb ↦
    Label.AreSmallOld.cutReference_pairArguments hX' hb) m hm₀ hm (by linarith) (by linarith) 7
      (.inl rfl)).1
  -- the first configuration is a real minimiser
  have h₃ : (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.bodyDomain X 2) = ℓ.bodyDomain X 3 :=
    Label.enlargeSites_bodyDomain (k := 2) (l := 1)
  have hreal' : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).X,
      B.config b.1 b.2 ∈ G.carrier ∧ 𝔄 b.1 b.2 ∈ G.lie ∧ H₃ b.1 b.2 ∈ G.lie := fun b hb ↦
    hreal b (bondsIn_mono (inter_subset_left.trans h₃.subset) hb)
  obtain ⟨hy, hk⟩ := hmap.real B 𝔄 H₃ ⟨τ₀, A', _, rfl, hA₁⟩
    (fun b hb ↦ (hreal' b hb).1) (fun x hx ↦ hB.gauge_mem x (mem_inter.1 hx).1) fun b hb ↦ (hreal' b hb).2
  have hK₃ς : K₃ * ς ≤ K₃ * (C.M * ς) := by gcongr
  have hK₃ς₀ : 0 ≤ K₃ * ς := by positivity
  have htN : √(N : ℝ) * t ≤ √(N : ℝ) * (C.M * ς) := by
    gcongr
    linarith
  obtain ⟨F₃, hF₃⟩ := hF.isFirstConfig.exists_isRealMinimiser_of_isSourceBound hX
    (hν₀.trans h𝔫.a₀v_eq.symm) hZ hA₁.isFlowBase hδ hCfl hCl (ς := ς) (by positivity)
      (by linarith) (fun x hx ↦ (hm x hx).trans (by linarith)) ht₀ (by linarith) (by linarith)
        (fun b hb ↦ (hreal b hb).1) hy fun x _ ↦ hk x
  have hΛς : (21 + 20 * K₃) * ς ≤ max (21 + 20 * K₃) K₂ * ς := by
    gcongr
    exact le_max_left _ _
  refine ⟨hς₀, F₃, hF₃.mono (by linarith), ?_⟩
  -- and it is near the trivial configuration in the boxes
  have hsm := harg.numbers.toHasSmallPolydisc.mono (min_le_right a₁ a₂)
  have hnear := (Hnear hK hMc hν₀ hBd h𝔫 hX hZ hsm hA₁ hF
    ⟨β, tΛ, htΛ, by linarith, hB.exists_isBoxFrame⟩ (by positivity) hτ₀ (by linarith)
      (by linarith) (by linarith) hς₂).congr
        ((Label.AreSmallOld.eqOnBondsIn_firstConfig_of_isRealMinimiser hX hF₃).symm.mono
          inter_subset_left)
  have hK₂ς : K₂ * (C.M * ς) ≤ max (21 + 20 * K₃) K₂ * (C.M * ς) := by
    gcongr
    exact le_max_right _ _
  exact hnear.mono le_rfl hK₂ς hK₂ς hK₂ς

end Body

end CoreLean.WilsonLoop
