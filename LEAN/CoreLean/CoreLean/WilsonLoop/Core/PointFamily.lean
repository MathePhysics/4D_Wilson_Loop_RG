module

public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.DecayingForm
public import CoreLean.WilsonLoop.Core.OuterOperationArgument
public import CoreLean.WilsonLoop.Core.OuterOperationParameters
public import CoreLean.WilsonLoop.Core.SecondPairExists
public import CoreLean.WilsonLoop.Core.TermPiece
public import CoreLean.WilsonLoop.Core.StepClass

/-!
# The points of a chain along a family of pairs

Core, `prop:chain-membership`(iii), `def:term-pieces`(iii). The argument of an operation is joined to real pairs. The chain is formed at every member of the family, with the same fields of the components and
with frames which are functions of the member, of the domains, and of the parameters. The outer family and the family near the old region are formed over the same points.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Lattices SeqDom SequenceAverages PairConcrete ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- The numbers of the second link (Core, `prop:second-configuration`), chosen before the coupling. -/
structure SecondLinkNumbers where
  Cfl : ℝ
  Cl : ℝ
  C₂₈ : ℝ
  ϑcol : ℝ
  ϑf : ℝ
  ϑ : ℝ
  cg : ℝ
  Cβ : ℝ → ℝ
  /-- The constant of the frame near the old region (Core, `lem:second-pair-frame`). -/
  C₄₀ : ℝ

/-- **The input of the second link** (Core, `prop:second-configuration`, `eq:second-smallness`): the data `J` are those of the pair, with the base `B` of the first link, its form `y₃` and its transformation `k₃`. The sources of the
first link, the form `𝐇₂` near the boundary, and the transformations of the two bases are at most `ς`. -/
structure Label.AreSmallOld.IsSecondInput (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (ν : FlowNumbers) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G) (t τ₀ ς : ℝ) (B : FlowBase N C.toScales) (𝔄 : Form1 N C.size)
    (A : ℓ.ChainArguments N) (y₃ : Form1 N C.size) (k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (J : LinkArgument N C.toScales) : Prop where
  base_nonneg : 0 ≤ τ₀
  isReferenceField : IsReferenceField (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)) 𝔫.cubeTest.hG t (SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base)
  isBaseRep : IsBaseRep (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) 𝔫.cubeTest.hG ν.βd τ₀ ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig B.form B.config
  config_eq : J.config = B.config
  form_eq : J.form = B.form
  fluctuation_eq : J.fluctuation = y₃
  outer_eq : J.outer = AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂
  /-- The transformation of the base is read on the domain of the first link only. -/
  norm_gauge_le : ∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y, ‖(B.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ς
  norm_second_gauge_le : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, ‖(J.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ς
  move_mem : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, 𝔄 b.1 b.2 ∈ G.lieC
  exists_le : ∃ m₃ m₂ : ℝ, h𝒳.IsSourceBound hL 𝔫 ν Y Z 𝔄 A.form₃ m₃ ∧ 0 ≤ m₃ ∧ 0 ≤ m₂ ∧
    (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).unitNormOn
      ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂)) ν.rate ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig J.outer x ≤ m₂) ∧
    t + τ₀ + m₃ + m₂ ≤ ς

/-- **The second configuration near the old region** (Core, `lem:second-pair-frame`, `prop:second-configuration`): on the reduced region the transformation `h` of the data of the second link is the gauge `v` of the boxes, which has values in `G`, and near `𝒲₂` the
configuration `W₂ = e^{ia₀y₂}W₀` is in this gauge a small move of a field which is trivial there, for every cut-off `θ'` and all bounds `s₂`, `s_h` of the sources. -/
structure Label.AreSmallOld.HasSecondFrame (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (ν : FlowNumbers) (Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (U : GField G C.size) (C₄₀ t τ₀ ς : ℝ) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size)
    (B : FlowBase N C.toScales) (𝒜 : Form1 N C.size) (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales) (y₂ : Form1 N C.size) (h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  gauge_mem : ∀ x, v x ∈ G.carrier
  gauge_eq : ∀ x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳, h x = v x
  frame : ∀ θ' : Site C.size → ℝ, IsSiteCutoff C.toScales (P.oldOrder n) (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ' →
    ∀ s₂ sh : ℝ, 512 * (C.L : ℝ) ^ 2 * √N * (t + τ₀ + C₄₀ * s₂) ≤ 1 →
    (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).linkSource ν.rate ν.βd
      ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X U).extend 1).toConfig 𝒜 E x ≤ s₂) →
    (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).linkSource ν.rate ν.βd ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X U).extend 1).toConfig 𝒜 E x ≤ sh) →
    h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A₀ θ' y₂ B ν.βd C₄₀ t τ₀ ς s₂ sh

/-- **The transformation `h` of the second link away from the components** (Core, `lem:kept-anchors`(ii)): at a point of the determining set of the first link, outside the components, `h = k₃ = g₃⁻¹` is as close to `1` as the source of the first link, with the fields `𝔄` and `H = 𝐇₃`, is small on the block of the point. -/
def Label.AreSmallOld.IsNearOneOutside (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (ν : FlowNumbers) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G) (Cfl Cl e K : ℝ) (𝔄 H : Form1 N C.size) (h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
  ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport, x ∉ ℓ.treatedRegion 𝒳 → SmallFieldBlocks.bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq x = x → ∀ m : ℝ,
    (∀ w ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y, SmallFieldBlocks.bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq w = x → h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H w ≤ m) →
    K * m ≤ 1 → h x ∈ G.complexified ∧ ‖(h x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * m

/-- The data of the third link at the domains `D` and the parameters `s`, over the centre `Z` (Core, `def:chain-pair`(ii)). -/
abbrev Label.TermPieceChain.TermPiecePoint.thirdData {A : TermPieceChain ℓ G P 𝒳} (u : A.TermPiecePoint) (Z : ℓ.ChainCentre G) (D : ℓ.ChainDomains) (s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) : ComplexData N C.toScales :=
  ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 (u.outerPieceArguments D s) D.Y₁) (u.outerPieceArguments D s).form₁
    (A.h𝒳.secondConfig A.𝔫.toBoundaryParams A.hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites D.Y₂) ((C.pi n ℓ.ord_le).unionSites D.Y₃) Z (u.outerPieceArguments D s))

/-- **The profile of the sources outside the components** (Core, `eq:excess-profile`, `eq:boundary-field-condition`): `2^{-(n-m)}ρ_{0,m}` at a site of the layer `m` of the new sequence. -/
def Label.AreSmallOld.layerProfile (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (ρ₀ : ℕ → ℝ) (x : Site C.size) : ℝ :=
  2⁻¹ ^ (n - (h𝒳.chainNewSeq hL).toDomSeq.sc x) * ρ₀ ((h𝒳.chainNewSeq hL).toDomSeq.sc x)

/-- **The move of the argument and the boundary fields of the first two links have the profile of the layers** (Core, `lem:factor-field`(ii) for the move, `eq:boundary-field-condition`, `prop:boundary-fields` for the two fields; the third field is in `StepFrame.IsThirdFamily`): the move with the constant `cb`, and the fields, with the
modulus of their first differences, with the same constant at the sites within the distance `7M_cL^n` of the complement of the domain of the link. The field `𝒜` of the second link is the logarithm of the product `e^{ia₀χ₂𝐇'₂}e^{ia₀𝒜°}e^{ia₀𝔶₃}` on every bond (Core, `lem:chain-link`). -/
structure Label.AreSmallOld.HasProfile (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (βd : ℝ) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G) (ρ₀ : ℕ → ℝ) (cb : ℝ) (𝔄 : Form1 N C.size)
    (A : ℓ.ChainArguments N) (J : LinkArgument N C.toScales) (χ₂ : Site C.size → ℝ) (𝒜 : Form1 N C.size) : Prop where
  /-- The cut-off of the second link has bounded second differences (Core, `def:chain-entries`). -/
  cutoff : IsUnitCutoff C.toScales n 1 χ₂
  boundary_cutoff : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂
  link_move : ∀ b ∈ bondsIn (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X, 𝒜 b.1 b.2 = movedForm (C.spacing 0) (scaleForm (fun x ↦ (χ₂ x : ℂ)) J.outer) (movedForm (C.spacing 0) J.inner J.fluctuation) b.1 b.2
  move_le : ∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).plusSites,
    unitNorm ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig 𝔄 ((h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D.spacingAt x) x ≤ cb * h𝒳.layerProfile hL ρ₀ x
  /-- The move on the bonds, in the unit `a₀`: the second link reads it also at the sites next to the support of the label, where the pair is the gauge field of the base. -/
  move_norm_le : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, C.spacing 0 * ‖𝔄 b.1 b.2‖ ≤ cb * h𝒳.layerProfile hL ρ₀ b.2
  first_le : ∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).plusSites, x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) →
    unitNorm ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig A.form₃ ((h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D.spacingAt x) x +
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).unitHolder βd ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig A.form₃ x ≤ cb * h𝒳.layerProfile hL ρ₀ x
  second_le : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).plusSites, x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) →
    unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig J.outer ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt x) x +
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).unitHolder βd ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig J.outer x ≤ cb * h𝒳.layerProfile hL ρ₀ x

/-- **The data of a component at a member of the family** (Core, `def:label-data`, `prop:box-pair`, `lem:label-data-real`, `lem:label-data-complex`): the centre is regular, with data which are regular with the constant `2a_⋆`, its data near the old region are the field of the label, which passes the test of the half box; the reference field
`V₀[𝐔]` on `𝐁₀` is within `ς a_i/a_n` of `1` on the layers `i < n`; the field `B'` of the box is at most `δ'_n`; the coordinates of the stages move the data by at most the bound `dc n` of the last one; and the data of the last stage are within `t` of those of the centre. -/
structure Label.TermPieceChain.IsComponentBounded (A : TermPieceChain ℓ G P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (Kd : BackgroundFieldNumbers) (ε t ς : ℝ) (dc : ℕ → ℝ) (U : Config N C.size) (f : ComponentFields C n P.toOperationParams G) : Prop where
  regularCentre : (A.h𝒳 X hX).IsRegularCentre A.hL A.𝔫 Kd ε (A.centre.label X)
  /-- The data of the label at the centre of the chain are those of the stages at the centre of the component (Core, `def:chain-pair`(i), `def:label-data`). -/
  labelData_eq : A.centre.chain.labelData X = (A.h𝒳 X hX).realLabelData A.hL A.𝔫 (A.centre.label X).data (A.centre.label X).coord 0
  /-- The data of the stages are regular with the constant `2a_⋆` (Core, `lem:label-data-real`(i)); the number `ε` of the centres is that of `thm:background-field`, against which `a_⋆` is small (`eq:a-star`). -/
  regular : ∀ m, P.oldOrder n + m ≤ n → IsRegularData A.𝔫.cubeTest.hr ((A.h𝒳 X hX).stageLocalSeq A.hL A.𝔫 m) (ℓ.componentSupport X) ((A.h𝒳 X hX).realLabelData A.hL A.𝔫 (A.centre.label X).data (A.centre.label X).coord m) (2 * P.aStar)
  halfRegular : ℓ.IsBoxHalfRegular P X A.𝔫 f.old
  centre_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ ((A.h𝒳 X hX).stageLocalSeq A.hL A.𝔫 P.depth).layerBonds i hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → (A.centre.label X).data i b.1 b.2 = f.old i b.1 b.2
  /-- The data of the centre on the bonds of the box, which are `e^{iB'}V₀[U]` (Core, `def:label-data`), also on those which start within `W_h^{∼3}` and leave it. -/
  centre_le : ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ (A.h𝒳 X hX).boxBonds A.hL i hi, ‖(((A.centre.label X).data i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (ς * (C.spacing i / C.spacing n) + dc n)
  defined : (A.h𝒳 X hX).IsLabelDataDefined A.hL A.𝔫 (A.centre.label X) ((A.h𝒳 X hX).lastStageData A.hL A.𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) A.size (A.centre.box X) (C.complexAverages U n)) f.box f.old.toComplex) (f.starForms ℓ X)
  last_move : ∀ i (hi : i ≤ C.k), G.IsMoveOn (((A.h𝒳 X hX).stageLocalSeq A.hL A.𝔫 P.depth).layerBonds i hi) ((A.centre.label X).data.toComplex i) t
    ((A.h𝒳 X hX).lastStageData A.hL A.𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) A.size (A.centre.box X) (C.complexAverages U n)) f.box f.old.toComplex i)
  last_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ ((A.h𝒳 X hX).stageLocalSeq A.hL A.𝔫 P.depth).layerBonds i hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
    (A.h𝒳 X hX).lastStageData A.hL A.𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) A.size (A.centre.box X) (C.complexAverages U n)) f.box f.old.toComplex i b.1 b.2 = (A.centre.label X).data.toComplex i b.1 b.2
  reference_move : ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ (A.h𝒳 X hX).boxBonds A.hL i hi, G.IsMoveOn {b} 1 (ς * (C.spacing i / C.spacing n)) (ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) A.size (A.centre.box X) (C.complexAverages U n) i)
  box_le : ∀ i (hi : i ≤ C.k), ∀ b ∈ (A.h𝒳 X hX).boxBonds A.hL i hi, f.box i b ∈ G.lie ∧ ‖f.box i b‖ ≤ dc n
  /-- The coordinates of the centre, which are real fields within the bounds of the stages (Core, `lem:label-data-complex`). -/
  coord_le : ∀ (m : ℕ) (hm : P.oldOrder n + m < n), ‖(A.centre.label X).coord.toForms m hm‖ ≤ dc (P.oldOrder n + m)
  /-- The coordinates of all later stages move the data of the layer `j`, by at most the bound of the last one (Core, `lem:label-data-complex`). -/
  coord_move : ∀ (m : ℕ) (hm : P.oldOrder n + m < n), G.IsMoveOn (((A.h𝒳 X hX).stageLocalSeq A.hL A.𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
    ((A.h𝒳 X hX).pairLabelData A.hL A.𝔫 (A.centre.label X) ((A.h𝒳 X hX).lastStageData A.hL A.𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) A.size (A.centre.box X) (C.complexAverages U n)) f.box f.old.toComplex) (fun _ _ ↦ 0) m (P.oldOrder n + m)) (dc n)
    ((A.h𝒳 X hX).pairLabelData A.hL A.𝔫 (A.centre.label X) ((A.h𝒳 X hX).lastStageData A.hL A.𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) A.size (A.centre.box X) (C.complexAverages U n)) f.box f.old.toComplex) (f.starForms ℓ X) m (P.oldOrder n + m))

/-- **The points of a chain over a family of pairs, up to the second link** (Core, `prop:chain-membership`(iii)). The third field is formed with these, and has its clauses in `StepFrame.IsThirdFamily`. Here `Pz`, `Fz` join the pair `p` to real pairs within `𝔈_n(Y; θρ)`, and `v z` is the point of the chain whose pair is
`Pz z`, for the stages in `𝒟`. The number `cZ` bounds those of the reference centre `Zr`, whose data are the averages of the base, `cb` is the constant of the boundary fields, `dc` are the bounds of the fields of the components, and `t`, `τ₀`, `e₃`, `ς` bound the reference field, the base, the first link, and the sources of the second link. The number `t₁` bounds the data of the label and the field of the second link, which are small, but not of the order of `ς`. -/
structure StepFrame.IsPointFamily (Φ : StepFrame C G) (A : TermPieceChain ℓ G P 𝒳) (𝒟 : Set ℓ.ChainDomains) (r : ℝ) (ν : FlowNumbers) (m : SecondLinkNumbers) (cZ cb : ℝ) (dc : ℕ → ℝ) (t t₁ τ₀ e₃ ς : ℝ)
    (p : PairData Φ.D₀.toSeqDom N) (Pz : ℂ → PairData Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N Φ.D₀.toSeqDom) (v : ℂ → A.TermPiecePoint) : Prop where
  /-- The family of the argument over one gauge field. -/
  at_I : Pz Complex.I = p
  fixed : ∀ z, (Pz z).j = p.j ∧ (Pz z).Ω = p.Ω ∧ (Pz z).X = p.X ∧ (Pz z).U = p.U
  analytic : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ ((Pz z).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ (∀ μ x, AnalyticAt ℂ (fun z ↦ (Pz z).J μ x) (y * Complex.I)) ∧
    FormsAnalyticAt p.X Fz (y * Complex.I)
  real : ∀ᶠ x : ℝ in 𝓝 0, (Pz x).IsReal G ∧ FormsReal G p.X (Fz x)
  mem : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (Pz (y * Complex.I), Fz (y * Complex.I)) ∈ formedSet Φ.Q₀ Φ.ρ Φ.roots .strict
  /-- The points of the chain: their pairs, and the fields of the components, which do not depend on the member. The second entry is read only at the interior bonds of the cubes which touch no cube outside of the domain, within `W ∪ 𝒵` (Core, `def:label`). -/
  pair : ∀ z, (Pz z).Ub = (v z).F.pairConfig.cast Φ.D₀.size_eq_N0 ∧ ∀ D ∈ 𝒟, ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites (shrink 1 D.Y) ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)), (Pz z).J b.1 (b.2.cast Φ.D₀.size_eq_N0) = (v z).F.pairEntry (C.spacing 0 : ℂ) b.1 b.2
  fields : ∀ z, (v z).f = (v Complex.I).f ∧ (v z).inner = (v Complex.I).inner
  /-- The geometry of the pieces, and the families of the walks (Core, `def:chain-fields`). -/
  geometry : A.IsPieceGeometry
  pos : 0 < A.κ
  families : A.E.IsPairFunction
  /-- The data of the label in a component are close to those of the centre (Core, `lem:label-data-complex`). -/
  label : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ ℓ.componentsIn 𝒳 D.Y₁, ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (ℓ.componentInterior X),
    G.IsMoveOn {b} (((A.centre.chainOf 𝒳 (v Complex.I).f).labelData X).toComplex i) t₁ (((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).labelData X i)
  /-- The data of the last stage and the coordinates of the stages in a component in `Y₂`, where the third field reads them. -/
  component : ∀ D ∈ 𝒟, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites D.Y₂), ∀ hX : X ∈ 𝒳, A.IsComponentBounded hX Φ.nb.Kd Φ.nb.ε ς ς dc (v (y * Complex.I)).F.pairConfig ((v (y * Complex.I)).f X)
  /-- The field of the second link is small (Core, `prop:parameter-field`). -/
  second_form : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)),
    ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₂ b.1 b.2 ∈ G.lieC ∧
      outerSeq[A.h𝒳, A.hL, A.𝔫.toBoundaryParams].spacingAt b.2 * ‖((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₂ b.1 b.2‖ ≤ t₁
  /-- The fields of the first two links decay from the treated components, in the distance of the new sequence (Core, `lem:kept-anchors`(i), in its proof; used in `lem:chain-far`). -/
  form_decay : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    (A.h𝒳.chainNewSeq A.hL).IsDecayingForm G (A.h𝒳.chainNewSeq A.hL) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (ℓ.treatedRegion 𝒳) t₁ (A.E.label.θ / 4) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₃ ∧
      outerSeq[A.h𝒳, A.hL, A.𝔫.toBoundaryParams].IsDecayingForm G (A.h𝒳.chainNewSeq A.hL) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (ℓ.treatedRegion 𝒳) t₁ (A.E.label.θ / 4) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₂
  /-- The first and the second link at the parameters of the line through `s`, holomorphic along the family and real at the real members, and the second link at the real centre with the same reference transformations. The transformation `u₀[𝐔]` of the boxes depends on the member (Core, `def:box-pair`(iii)). The base of the links is the base of the root of the pair, with the form
  which the pair carries on its domain and zero elsewhere, and the argument is the pair (Core, `def:chain-base`, `def:chain-entries`). Near the boundary of `Y₁`, which is far from the boxes, the transformation of the second frame is `k₂` where the third field is not zero (Core, `eq:second-pair-frame`). -/
  second : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∃ (Zr : MinimiserCentre G C.toScales) (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
      (v₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size) (θ χ₂ : Site C.size → ℝ) (B : ℂ → FlowBase N C.toScales) (𝔄 y₃ 𝒜 y₂ : ℂ → Form1 N C.size) (J : ℂ → LinkArgument N C.toScales)
      (E : ℂ → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales) (u₀ k₃ h υ g₂ k₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    let 𝔖 := A.h𝒳.secondSetting A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)
    let Q := fun z ↦ A.h𝒳.IsSecondOutput A.hL A.𝔫 ν D.Y₃ D.Y₂ Zr (A.centre.chainOf 𝒳 (v Complex.I).f) ℓ.linkSupport m.Cfl m.Cl e₃ m.C₂₈ m.ϑcol m.ϑf m.ϑ m.cg m.Cβ t τ₀ ς (B z) (𝔄 z)
      ((v z).outerPieceArguments D (pieceParameterLine s z)) h₀ v₀ A₀ θ (u₀ z) (y₃ z) (k₃ z) χ₂ (J z) (h z) (𝒜 z) (E z) (υ z) (y₂ z) (g₂ z) (k₂ z)
    let I := fun z ↦ A.h𝒳.IsSecondInput A.hL A.𝔫 ν D.Y₃ D.Y₂ (A.centre.chainOf 𝒳 (v Complex.I).f) t τ₀ ς (B z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)) (y₃ z) (k₃ z) (J z)
    (0 ≤ Zr.bound ∧ Zr.bound * Zr.radius ≤ cZ ∧ 𝔖.IsReferenceCentre A.𝔫.cubeTest.hr A.𝔫.cubeTest.hG ν (SupportField.restrict 𝔖.X (A.centre.chainOf 𝒳 (v Complex.I).f).base) Zr) ∧ (∀ z, k₂ z = fun x ↦ h z (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * υ z (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * (g₂ z x)⁻¹) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), Q z ∧ I z ∧ (v z).F.pairConfig = expMul (C.spacing 0 : ℂ) (𝔄 z) (J z).config ∧ (J z).form = Form1.cast Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet Φ.D₀.toSeqDom p.X) (Fz z).base)) ∧ 𝔖.IsHolomorphicAt (fun z ↦ (⟨(J z).toFlowBase, 𝒜 z, E z⟩ : FlowArgument N C.toScales)) (y * Complex.I) ∧
      (∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun z ↦ y₂ z b.1 b.2) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) (y * Complex.I)) ∧ (∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun z ↦ (k₂ z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, A.h𝒳.HasProfile A.hL A.𝔫 ν.βd D.Y₃ D.Y₂ (A.centre.chainOf 𝒳 (v Complex.I).f) Φ.ρ.ρ₀ cb (𝔄 (y * Complex.I)) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))) (J (y * Complex.I)) χ₂ (𝒜 (y * Complex.I)) ∧
      A.h𝒳.HasSecondFrame A.hL A.𝔫 ν D.Y₂ (A.centre.chainOf 𝒳 (v Complex.I).f).base m.C₄₀ t τ₀ ς v₀ A₀ (B (y * Complex.I)) (𝒜 (y * Complex.I)) (E (y * Complex.I)) (y₂ (y * Complex.I)) (h (y * Complex.I)) ∧
      A.h𝒳.IsNearOneOutside A.hL A.𝔫 ν D.Y₃ D.Y₂ (A.centre.chainOf 𝒳 (v Complex.I).f) m.Cfl m.Cl e₃ m.C₄₀ (𝔄 (y * Complex.I)) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₃ (h (y * Complex.I)) ∧
      ∀ x ∈ siteNbhd D.Y₁ (9 * (C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ n)), x ∈ siteNbhd D.Y₁ᶜ (9 * (C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ n)) → ∀ μ, Ad (k₂ (y * Complex.I) x)⁻¹ (((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁ μ x) = Ad (((v (y * Complex.I)).pieceFrames D (pieceParameterLine s (y * Complex.I))).second.gauge x)⁻¹ (((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁ μ x)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, Q x ∧ (∀ b ∈ bondsIn 𝔖.X, (J x).config b.1 b.2 ∈ G.carrier ∧ y₂ x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ y ∈ 𝔖.Y, k₂ x y ∈ G.carrier) ∧
    -- the same maps at the real centre: the pair of the gauge field with its own current, and vanishing forms (Core, `lem:third-exists`)
    ∃ (Bc : FlowBase N C.toScales) (yc₃ 𝒜c yc₂ : Form1 N C.size) (Jc : LinkArgument N C.toScales) (Ec : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales) (uc₀ kc₃ hc υc gc₂ kc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      A.h𝒳.IsSecondOutput A.hL A.𝔫 ν D.Y₃ D.Y₂ Zr (A.centre.chainOf 𝒳 (v Complex.I).f) ℓ.linkSupport m.Cfl m.Cl e₃ m.C₂₈ m.ϑcol m.ϑf m.ϑ m.cg m.Cβ t τ₀ ς Bc 0
        (A.centre.chainOf 𝒳 (v Complex.I).f).arguments h₀ v₀ A₀ θ uc₀ yc₃ kc₃ χ₂ Jc hc 𝒜c Ec υc yc₂ gc₂ kc₂ ∧
      A.h𝒳.IsSecondInput A.hL A.𝔫 ν D.Y₃ D.Y₂ (A.centre.chainOf 𝒳 (v Complex.I).f) t τ₀ ς Bc 0 (A.centre.chainOf 𝒳 (v Complex.I).f).arguments yc₃ kc₃ Jc ∧
      (kc₂ = fun x ↦ hc (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * υc (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * (gc₂ x)⁻¹) ∧ (∀ b ∈ bondsIn 𝔖.X, Jc.config b.1 b.2 ∈ G.carrier ∧ yc₂ b.1 b.2 ∈ G.lie) ∧ (∀ y ∈ 𝔖.Y, kc₂ y ∈ G.carrier) ∧
      A.h𝒳.HasProfile A.hL A.𝔫 ν.βd D.Y₃ D.Y₂ (A.centre.chainOf 𝒳 (v Complex.I).f) Φ.ρ.ρ₀ cb 0 (A.centre.chainOf 𝒳 (v Complex.I).f).arguments Jc χ₂ 𝒜c ∧
      A.h𝒳.HasSecondFrame A.hL A.𝔫 ν D.Y₂ (A.centre.chainOf 𝒳 (v Complex.I).f).base m.C₄₀ t τ₀ ς v₀ A₀ Bc 𝒜c Ec yc₂ hc

/-- **The third field of the points of a chain over a family of pairs** (Core, `prop:chain-membership`(iii), `prop:boundary-fields`): with it the points are chains, at the parameters within `r`. The number `t` bounds the field in `Y₂ ∖ 𝒲₂`, and `cb` its profile near the boundary of `Y₁`. -/
structure StepFrame.IsThirdFamily (Φ : StepFrame C G) (A : TermPieceChain ℓ G P 𝒳) (𝒟 : Set ℓ.ChainDomains) (r : ℝ) (ν : FlowNumbers) (cb t : ℝ) (v : ℂ → A.TermPiecePoint) : Prop where
  chain : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (v (y * Complex.I)).IsPieceChain 𝒟 (ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r)
  /-- At the real members the chain is read along the lines of the parameters only (Core, `lem:term-pieces`). -/
  chain_real : ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ᶠ x : ℝ in 𝓝 0, (v x).IsPieceChain 𝒟 {pieceParameterLine s x}
  /-- At the real members and at real parameters the transformations of the frames have values in `G`, so the transitions between frames of one pair are real (Core, `def:chain-entries`). -/
  compatible : ∀ᶠ x : ℝ in 𝓝 0, (v x).PieceCompatible 𝒟 (ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r)
  /-- The data of the third link are holomorphic in the parameters and along the family together. -/
  joint : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.labelSeqOn A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ ℓ.linkSupport),
    let f := fun q : (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) × ℂ ↦ (v q.2).thirdData (A.centre.chainOf 𝒳 (v Complex.I).f) D q.1 i b.1 b.2
    AnalyticAt ℂ (fun q ↦ (f q : Matrix (Fin N) (Fin N) ℂ)) (pieceParameterLine s (y * Complex.I), y * Complex.I) ∧ ∀ᶠ q in 𝓝 (pieceParameterLine s (y * Complex.I), (y : ℂ) * Complex.I), f q ∈ G.complexified
  /-- The data of the label are real at the real members. -/
  joint_real : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.labelSeqOn A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi →
    (A.centre.chainOf 𝒳 (v Complex.I).f).pairLabelData P.toOperationParams 𝒳 ((v x).outerPieceArguments D (pieceParameterLine s x)) D.Y₁ i b.1 b.2 ∈ G.carrier
  /-- The third field is small, holomorphic along the family, and real at the real members (Core, `prop:parameter-field`). -/
  form : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r,
    let T := bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport))
    let H := fun z ↦ ((v z).outerPieceArguments D (pieceParameterLine s z)).form₁
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ T, AnalyticAt ℂ (fun z ↦ H z b.1 b.2) (y * Complex.I)) ∧ ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ T, H z b.1 b.2 ∈ G.lieC ∧ ℓ.toDomainSeq.spacingAt b.2 * ‖H z b.1 b.2‖ ≤ t) ∧
      ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ T, H x b.1 b.2 ∈ G.lie
  /-- The third field decays from the treated components, in the distance of the new sequence (Core, `lem:kept-anchors`(i), in its proof; used in `lem:chain-far`). -/
  form_decay : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    ℓ.toDomainSeq.IsDecayingForm G (A.h𝒳.chainNewSeq A.hL) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (ℓ.treatedRegion 𝒳) t (A.E.label.θ / 4) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁
  /-- The boundary field of the third link has the profile of the layers, in the frame of the second pair (Core, `eq:boundary-field-condition`, `lem:boundary-field-third`). -/
  profile : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ (A.h𝒳.secondSetting A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).Y, x ∈ siteNbhd D.Y₁ 1 → x ∈ siteNbhd D.Y₁ᶜ (7 * (C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
    unitNorm ((SupportField.restrict (A.h𝒳.secondSetting A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).X (A.centre.chainOf 𝒳 (v Complex.I).f).base).extend 1).toConfig (AdF1 (fun x ↦ (((v (y * Complex.I)).pieceFrames D (pieceParameterLine s (y * Complex.I))).second.gauge x)⁻¹) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁) ((A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL D.Y₁).D.spacingAt x) x +
      (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL D.Y₁).unitHolder ν.βd ((SupportField.restrict (A.h𝒳.secondSetting A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).X (A.centre.chainOf 𝒳 (v Complex.I).f).base).extend 1).toConfig (AdF1 (fun x ↦ (((v (y * Complex.I)).pieceFrames D (pieceParameterLine s (y * Complex.I))).second.gauge x)⁻¹) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁) x ≤ cb * A.h𝒳.layerProfile A.hL Φ.ρ.ρ₀ x

end CoreLean.WilsonLoop

end
