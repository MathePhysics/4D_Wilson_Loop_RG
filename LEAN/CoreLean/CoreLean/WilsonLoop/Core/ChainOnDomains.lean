module

public import CoreLean.WilsonLoop.Core.WilsonPartFields
public import CoreLean.WilsonLoop.Core.ChainSettingSupport

/-!
# The chain with parameters on general domains

The chain at a pair is formed on four domains `Y₁ ⊆ Y₂ ⊆ Y₃ ⊆ Y` (Core `def:chain-pair`): the field
`𝐇₃` at the pair on `Y`, the configuration `c₃` on `Y₃`, the field `𝐇₂` at the pair of `c₃`, the
configuration `c₂` on `Y₂`, the field `𝐇₁` at the pair of `c₂`, and the configuration `c₁` on `Y₁`.
`Core/WilsonPartFields.lean` has this chain for the body of one component.  The pieces of a term of
the label (Core `def:term-pieces`) need it for domains which contain several components, and which
grow with the cubes of the parameters.

## Main definitions

* `Label.ChainDomains`: the domains `Y`, `Y₃`, `Y₂` as sets of cubes of `π_n`, and `Y₁` as a set of
  sites; `Label.bodyDomains` are those of the body.
* `Label.BodyCentre.chainOf`: the centre of the chain with the field `F` of the label which each
  component has in the fields of the term.
* `Label.AreSmallOld.domainFirstField`, `.domainFirstConfig`, `.domainSecondField`,
  `.domainSecondConfig`, `.domainLabelData`, `.domainThirdField`, `.domainThirdConfig`: `𝐇₃`, `c₃`,
  `𝐇₂`, `c₂`, `𝖵^{(0)}`, `𝐇₁` and `c₁`.
* `Label.AreSmallOld.AreDomainFrames`: the frames are those of the pairs of the chain.

## Main statements

* `Label.BodyCentre.chainOf_oldField`: near a component the field of the label is that of the fields
  of this component.

## References

* Core `def:chain-pair`, `def:chain-fields`, `def:chain-entries`, `def:term-pieces`,
  `def:wilson-part`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The domains `Y₁ ⊆ Y₂ ⊆ Y₃ ⊆ Y` of a chain** (Core `def:chain-pair`).  The inclusions are
hypotheses of the statements which need them. -/
structure ChainDomains (ℓ : Label C n) where
  /-- The domain `Y` of the pair. -/
  Y : Finset (C.pi n ℓ.ord_le).Idx
  /-- The domain `Y₃` of the first configuration. -/
  Y₃ : Finset (C.pi n ℓ.ord_le).Idx
  /-- The domain `Y₂` of the second configuration. -/
  Y₂ : Finset (C.pi n ℓ.ord_le).Idx
  /-- The domain `Y₁` of the third configuration. -/
  Y₁ : Finset (Site C.size)

/-- The domains `𝖻_X ⊆ 𝖻_X^∼ ⊆ 𝖻_X^{∼2} ⊆ 𝖻_X^{∼3}` of the body (Core `def:wilson-part`). -/
def bodyDomains (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) : ℓ.ChainDomains where
  Y := ℓ.bodyCubes X 3
  Y₃ := ℓ.bodyCubes X 2
  Y₂ := ℓ.bodyCubes X 1
  Y₁ := ℓ.bodyDomain X 0

variable {G : GaugeGroup N}

open Classical in
/-- **The centre of the chain with the fields of the term** (Core `def:chain-pair`(i)): on a bond
with an end in a component `X` of `𝒳` the field `F` of the label is that of the fields of `X`.  A
bond meets at most one component.  The chain does not read the other bonds. -/
def BodyCentre.chainOf {P : OperationParams} {hG : G.LieInput} (𝒵 : ℓ.BodyCentre P G hG)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P G) : ℓ.ChainCentre G :=
  { 𝒵.chain with
    oldField := fun i μ y ↦
      if h : ∃ X ∈ 𝒳, i ≤ n ∧ ∃ hi, (μ, y) ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X)
      then (f h.choose).old i μ y else 1 }

/-- **Near a component the field of the label is that of the fields of this component** (Core
`def:chain-pair`(i)). -/
theorem BodyCentre.chainOf_oldField {P : OperationParams} {hG : G.LieInput}
    {𝒵 : ℓ.BodyCentre P G hG} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {i : ℕ} (hin : i ≤ n) {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    (𝒵.chainOf 𝒳 f).oldField i b.1 b.2 = (f X).old i b.1 b.2 := by
  have h : ∃ X ∈ 𝒳, i ≤ n ∧ ∃ hi,
      (b.1, b.2) ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X) := ⟨X, hX, hin, hi, hb⟩
  have hX' := h.choose_spec
  have he : h.choose = X := eq_of_mem_bondsMeeting_largeComponents hin
    (h𝒳 _ hX'.1).mem_largeComponents (h𝒳 X hX).mem_largeComponents hX'.2.2.choose_spec hb
  exact (dite_eq_left h).trans (by rw [he])

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  [CompactSpace G.carrier] [NeZero N]

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (D : ℓ.ChainDomains)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The field `𝐇₃`** (Core `eq:chain-fields`), at the pair of the frame `F` on `Y`. -/
def domainFirstField : Form1 N C.size :=
  h𝒳.firstField hL 𝔫 R s 𝒵.box D.Y t.s₃ E.new F

/-- **The configuration `c₃`** on `Y₃` (Core `def:chain-pair`(iii)), formed with `𝐇₃`. -/
def domainFirstConfig : Config N C.size :=
  h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites D.Y₃) 𝒵.chain
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 (h𝒳.domainFirstField hL 𝔫 R s D 𝒵 E F t))

/-- **The field `𝐇₂`** (Core `eq:chain-fields`), at the pair `(c₃, 𝕁₃)` on `Y₃` in its frame. -/
def domainSecondField : Form1 N C.size :=
  h𝒳.secondField hL 𝔫.toBoundaryParams D.Y₃ t.s₂ E.outer
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig 𝔣.first

/-- **The configuration `c₂`** on `Y₂` (Core `def:chain-pair`(iv)), formed with `𝐇₃` and `𝐇₂`. -/
def domainSecondConfig : Config N C.size :=
  h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites D.Y₂)
    ((C.pi n ℓ.ord_le).unionSites D.Y₃) 𝒵.chain (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0
      (h𝒳.domainSecondField hL 𝔫 R s D 𝒵 E F f t 𝔣) (h𝒳.domainFirstField hL 𝔫 R s D 𝒵 E F t))

/-- **The data `𝖵^{(0)}[𝐔]` of the label** on `Y₂` (Core `def:chain-pair`(i)).  The field `𝐇₁` reads
them in every component in `Y₂`, also in one which does not meet `Y₁` and is joined to it by the cubes
of the parameters (`def:term-pieces`); on `Y₁` they are the data of the Core, which writes `Y₁`. -/
def domainLabelData : ComplexData N C.toScales :=
  (𝒵.chainOf 𝒳 f).pairLabelData P.toOperationParams 𝒳
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0) ((C.pi n ℓ.ord_le).unionSites D.Y₂)

/-- **The field `𝐇₁`** (Core `eq:chain-fields`), at the pair of the third field on `Y₂` in its
frame. -/
def domainThirdField : Form1 N C.size :=
  h𝒳.thirdField hL 𝔫.toBoundaryParams D.Y₂ t.s₁ E.label
    (h𝒳.domainLabelData hL 𝔫 R s D 𝒵 F f) 𝔣.second

/-- **The configuration `c₁`** on `Y₁` (Core `def:chain-pair`(v)), formed with the three fields. -/
def domainThirdConfig : Config N C.size :=
  h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport D.Y₁ ((C.pi n ℓ.ord_le).unionSites D.Y₂)
    ((C.pi n ℓ.ord_le).unionSites D.Y₃) (𝒵.chainOf 𝒳 f)
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f (h𝒳.domainThirdField hL 𝔫 R s D 𝒵 E F f t 𝔣)
        (h𝒳.domainSecondField hL 𝔫 R s D 𝒵 E F f t 𝔣) (h𝒳.domainFirstField hL 𝔫 R s D 𝒵 E F t))

/-- **The frames are those of the pairs of the chain** (Core `def:chain-fields`,
`def:chain-entries`(i), (iii)): `𝔣.first` is a frame of `(c₃, 𝕁₃)` on `Y₃`, and `𝔣.second` is a
frame of the pair of the third field on `Y₂`, the configuration which is `c₂` on the bonds of `𝒴`
and `U₂` on the others, with `𝐉 = θJ_𝖢 + (1 - θ)𝕁₂`.  The second entries are compared at the
interior bonds. -/
structure AreDomainFrames : Prop where
  /-- The configuration of the first frame is `c₃`. -/
  first_config : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃) 𝔣.first.pairConfig
    (h𝒳.domainFirstConfig hL 𝔫 R s D 𝒵 E F f t)
  /-- The second entry of the first frame is `𝕁₃ = J(c₃)`. -/
  first_entry : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃),
    𝔣.first.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
      (h𝒳.domainFirstConfig hL 𝔫 R s D 𝒵 E F f t) b.1 b.2
  /-- The configuration of the second frame is `c₂` on `𝒴`, continued by `U₂`. -/
  second_config : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂) 𝔣.second.pairConfig
    (ℓ.cutPairConfig P.toOperationParams 𝒳 (h𝒳.domainSecondConfig hL 𝔫 R s D 𝒵 E F f t 𝔣) 𝔣.inner)
  /-- The second entry of the second frame is `θJ_𝖢 + (1 - θ)𝕁₂`, with `𝕁₂ = J(c₂)`. -/
  second_entry : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂),
    𝔣.second.pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
      ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
        (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.cubeTest.eMc (11 / 2))
        (h𝒳.domainSecondConfig hL 𝔫 R s D 𝒵 E F f t 𝔣) 𝔣.inner (current (C.spacing 0 : ℂ)
          𝔫.cubeTest.hG (h𝒳.domainSecondConfig hL 𝔫 R s D 𝒵 E F f t 𝔣)) b.1 b.2

end Defs

end AreSmallOld

end CoreLean.WilsonLoop.Label

end
