module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.ChainFirstHolomorphic
public import CoreLean.WilsonLoop.Core.CubeSystemNumbers
public import CoreLean.WilsonLoop.Core.FlowNeighbours
public import CoreLean.WilsonLoop.Core.StageCellGauge
public import CoreLean.WilsonLoop.Core.StageNumbersMinimiser

/-!
# The first configuration of the chain over a base

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:first-configuration`: the first
configuration `c₃` of the chain at a pair is `(e^{ia₀𝔶₃}W₀)^{k₃}`, for a base `W₀` over the
reference field and the field `𝔶₃` of a link, with the bound `eq:first-configuration`.  The
proposition is derived from `lem:collar-flow` and `lem:chain-link`, which enter by their numbers
(`MinimiserConstants.IsCollarFlowConstants`, `MinimiserConstants.IsChainLinkConstants`), and from
`prop:free-data`.

## Main definitions

* `Label.AreSmallOld.IsFirstCentre`: the hypotheses on the reference field and on the centres.
* `Label.AreSmallOld.IsSourceBound`: `sup(n_𝔄 + n^∂_𝐇) ≤ m` on `Y₃`.
* `Label.AreSmallOld.IsFirstArgument`: the hypotheses on the base, the forms and the pair.
* `Label.AreSmallOld.IsFirstAdmissible`: the triples `(W₀, 𝔄, 𝐇₃)` of these pairs.
* `Label.AreSmallOld.IsFirstConfig`: the conclusions, `eq:first-configuration`.
* `Label.IsFirstBoxes`: the boxes at the pair, with the transformations `h₀` at the reference field.

## Main statements

* `Label.AreSmallOld.isLinkArgument_firstLinkArgument`: the data of the first configuration satisfy
  the hypotheses of `lem:chain-link`.
* `MinimiserConstants.IsFreeDataConstants.exists_isFirstConfig`: `prop:first-configuration`.

## References

* Core, `prop:first-configuration`, `eq:first-smallness`, `eq:first-configuration`,
  `lem:collar-flow`, `lem:chain-link`, `prop:free-data`, `def:chain-pair`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The hypotheses and the conclusions -/

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ν : FlowNumbers)
  (Y : Finset (C.pi n ℓ.ord_le).Idx) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
  (Zr : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G)

/-- The setting of the new sequence and the domain `Y₃`, the union of the cubes of `Y`. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- **The hypotheses of `prop:first-configuration` on the reference field** (Core), and the centres
at which the minimisers are formed: the gauge field `U` of the centre is in the axial gauge of the
new sequence and its restriction to `Y₃^∼` is a reference field with the constant `t`; `Zr` is its
centre; the regular data of the first configuration are the centre of a minimiser with the numbers
`ν`; and the fields of the boxes at the centre are `V^r_Λ[U]`. -/
structure IsFirstCentre (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  isReferenceField : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃
  /-- The axial gauge of the new sequence. -/
  chainStep_eq_one : ∀ x ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc x,
    (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
      ((U₃).extend 1) m x = 1
  isReferenceCentre : (𝔖₃).IsReferenceCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U₃ Zr
  isRegularCentre : (𝔖₃).D'.IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG (𝔖₃).Y ν.a₀v ν.a₁v
    (h𝒳.firstLink 𝔫.toBoundaryParams hL Z)
  radius_le : ν.radius ≤ Z.radius
  bound_eq : Z.bound = ν.bound
  boxField_eq : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, Z.boxField.toConfig b.1 b.2 =
    ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X)
      (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig b.1 b.2

/-- **`sup_x (n_𝔄(x) + n^∂_𝐇(x)) ≤ m`** (Core, `eq:first-smallness`, `eq:second-smallness`), for the
new sequence and the sites `x` of the domain `Y₃`. -/
def IsSourceBound (𝔄 H : Form1 N C.size) (m : ℝ) : Prop :=
  ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
    (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig H x ≤ m

/-- **The hypotheses of `prop:first-configuration` on the pair** (Core), at the constants `t`, `τ₀`,
`ε` and `ϑ₁`: the base `W₀ = e^{ia₀𝐒₀}U` satisfies the hypothesis of `lem:collar-flow`; `𝔄`, `𝐇₃`
and `A'` have their values in `𝔤^c`; `𝐔 = e^{ia₀𝔄}W₀ = e^{ia₀A'}U`; in the components the
plaquettes of `M^n(U)` are at most `ε` and `2C'₃a_n‖A'‖ ≤ ε`; the fields of the boxes are
`V^r_Λ[𝐔]`; `eq:first-smallness` holds, with `C₂₅ = 32000B₈`; and on every bond of `Y₃^∼` the fields
`𝐒₀`, `𝔄` and `𝐇₃` are at most `ϑ₁/a₀`, as `lem:chain-link` supposes. -/
structure IsFirstArgument {r : ℝ} (hr : G.IsLogRadius r) (c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ : ℝ)
    (B : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size) (A : ℓ.ChainArguments N) : Prop where
  nonneg : 0 ≤ τ₀
  isFlowBase : (𝔖₃).IsFlowBase 𝔫.cubeTest.hG ν U₃ Zr τ₀ B
  fluctuation_mem : ∀ b ∈ bondsIn (𝔖₃).X, 𝔄 b.1 b.2 ∈ G.lieC
  form_mem : ∀ b ∈ bondsIn (𝔖₃).X, A.form₃ b.1 b.2 ∈ G.lieC
  move_mem : ∀ b ∈ bondsIn (𝔖₃).Y, A' b.1 b.2 ∈ G.lieC
  /-- `𝐔 = e^{ia₀𝔄}W₀`. -/
  config_eq : A.config = expMul (C.spacing 0 : ℂ) 𝔄 B.config
  /-- `𝐔 = e^{ia₀A'}U`. -/
  config_eq_move : EqOnBondsIn (𝔖₃).Y A.config (expMul (C.spacing 0 : ℂ) A' Z.base.toConfig)
  isBoxArgument : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y Z.base A' z
  boxField_eq : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, A.boxField b.1 b.2 =
    ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) b.1 b.2
  /-- The condition `eq:first-smallness`. -/
  exists_le : ∃ m, 0 ≤ m ∧ h𝒳.IsSourceBound hL 𝔫 ν Y Z 𝔄 A.form₃ m ∧
    t + τ₀ + m + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₁
  norm_le : ∀ b ∈ bondsIn (𝔖₃).X, C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ +
    ‖A.form₃ b.1 b.2‖) ≤ ϑ₁

/-- The triples `(W₀, 𝔄, 𝐇₃)` of the pairs with the hypotheses of `prop:first-configuration`: the
field `𝔶₃` and the transformation `k₃` depend on the pair through them only. -/
def IsFirstAdmissible {r : ℝ} (hr : G.IsLogRadius r) (c₉ B₈ ρ B₆ C₃ t ε ϑ₁ : ℝ)
    (B : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) : Prop :=
  ∃ (τ₀ : ℝ) (A' : Form1 N C.size) (A : ℓ.ChainArguments N), A.form₃ = H₃ ∧
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A

/-- **`𝔪₃(x)`, the right side of `eq:first-configuration`** (Core, `prop:second-configuration`),
formed for the first link, with the fields `𝔄` and `H = 𝐇₃` and the bound `e` of the function `E°`.
The factor `2C_fl` of the Core is replaced by `8e^{8Lδ_⋆}(1 + C_fl)`, with which the bound holds also
at the sites next to the domain. -/
def firstBound (Cfl Cl e : ℝ) (𝔄 H : Form1 N C.size) (x : Site C.size) : ℝ :=
  ν.boundFactor C.L Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
    Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate
      ((U₃).extend 1).toConfig H x + e * (𝔖₃).bondDecay ν.rate ℓ.ord_le
        (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x)

/-- **The conclusions of `prop:first-configuration`** (Core, `eq:first-configuration`), for the
field `𝔶₃`, the transformation `k₃`, and the numbers `C_fl` and `C_l`: the first configuration is
defined, `c₃ = (e^{ia₀𝔶₃}W₀)^{k₃}` on the bonds of `Y₃`, and
`N(𝔶₃; x) ≤ 2C_fl(n_𝔄(x) + C_l n^∂_{𝐇₃}(x) + e sup_c e^{-δ_⋆d'(x, c_-)})`, with the supremum over
the bonds `c` of `T^{(n)}` with an end in `Λ_𝒳 ∩ Y₃` and the bound `e` of the function `E°`. -/
structure IsFirstConfig (Wp : Finset (Site C.size)) (Cfl Cl e : ℝ) (B : FlowBase N C.toScales)
    (𝔄 : Form1 N C.size) (A : ℓ.ChainArguments N) (y : Form1 N C.size) (k : Site C.size → GLN) :
    Prop where
  isDefined : (𝔖₃).D'.IsMinimiserAtDefined 𝔫.cubeTest.hG
    ((C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) ν.a₀v (h𝒳.firstLink 𝔫.toBoundaryParams hL Z)
      ((h𝒳.chainNewSeq hL).linkData (ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config)
        A.form₃ A.config)
  form_mem : ∀ b ∈ bondsIn (𝔖₃).X, y b.1 b.2 ∈ G.lieC
  /-- `k₃` has its values in the group generated by `G` and `G^c`, which is `G^c` for a connected
  group. -/
  gauge_mem : ∀ x, k x ∈ G.carrier ⊔ G.complexified
  /-- On the bonds which are not bonds of the domain `𝔶₃` is the field `𝒜` of the link. -/
  norm_form_le : ∀ b ∈ bondsIn (𝔖₃).X, b ∉ bondsIn (𝔖₃).Y → C.spacing 0 * ‖y b.1 b.2‖ ≤
    4 * (C.spacing 0 * (‖A.form₃ b.1 b.2‖ + ‖𝔄 b.1 b.2‖))
  /-- Away from the complement of `Y₃` this field is `𝔄`. -/
  norm_form_le_move : ∀ b ∈ bondsIn (𝔖₃).X, b ∉ bondsIn (𝔖₃).Y →
    b.2 ∉ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ
      (6 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) →
      C.spacing 0 * ‖y b.1 b.2‖ ≤ 4 * (C.spacing 0 * ‖𝔄 b.1 b.2‖)
  /-- Off the domain of the first link `k₃` is continued by `1`. -/
  gauge_eq_one : ∀ x ∉ (𝔖₃).Y, k x = 1
  eq_gauge : EqOnBondsIn (𝔖₃).Y (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
    ((C.pi n ℓ.ord_le).unionSites Y) Z A)
    ((expMul (C.spacing 0 : ℂ) y B.config).gauge k)
  unitNorm_le : ∀ x ∈ (𝔖₃).Y, unitNorm ((U₃).extend 1).toConfig y ((𝔖₃).D.spacingAt x) x ≤
    2 * Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
        A.form₃ x + e * (𝔖₃).bondDecay ν.rate ℓ.ord_le
          (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x)
  /-- The bound also holds at the sites of `Y₃` next to the domain of the link, where they lie outside
  `W' ∪ 𝒵`; the second link reads `𝔶₃` there. -/
  unitNorm_le_firstBound : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (𝔖₃).plusSites,
    unitNorm ((U₃).extend 1).toConfig y ((𝔖₃).D.spacingAt x) x ≤
      h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 A.form₃ x
  /-- The increments of the first differences of `𝔶₃` at a site have the bound of `𝔶₃` at this site (Core,
  `eq:link-field-holder` for the first link). -/
  isFormBoundAt : ∀ x ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig y x x
    (2 * Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
        A.form₃ x + e * (𝔖₃).bondDecay ν.rate ℓ.ord_le
          (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x))

variable (ℓ P 𝒳) in
/-- **The boxes at the pair, for the first configuration** (Core, the proof of
`prop:first-configuration`), for the transformations `h₀` of the boxes at the reference field, which
do not depend on the pair: `h₀` is `1` outside the box, `V^r_Λ[U] = (Y₀)^{h₀}` for a field `Y₀` near
`M^n(U)`, the data `𝖥^Λ[𝐔]` are `e^{iE°}M^n(𝐔)` with `‖E°‖ ≤ e`, and `hd⁻¹ = e^{iE'}h₀` with
`‖E'‖ ≤ s₃`. -/
structure _root_.CoreLean.WilsonLoop.Label.IsFirstBoxes (U : Config N C.size) (e s₃ : ℝ)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)) : Prop where
  eq_one : ∀ X ∈ 𝒳, X ⊆ Y → ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn
    (ℓ.treatedBox P.toOperationParams X), h₀ X y = 1
  centre : ∀ X ∈ 𝒳, X ⊆ Y → ∃ Y₀ : GField G (C.cellNum n), G.IsMoveOn (ℓ.treatedBoxBonds P X)
      (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig e Y₀.toConfig ∧
    ∀ b ∈ ℓ.treatedBoxBonds P X, Z.boxField.toConfig b.1 b.2 = (h₀ X • Y₀).toConfig b.1 b.2
  exponent : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, ∃ E ∈ G.lieC, ‖E‖ ≤ e ∧
    ‖E‖ < Real.log 2 ∧ ℓ.matchedBoxData P 𝒳 𝔫 R s z U n b.1 b.2 =
      expU (Complex.I • E) * C.complexAverages U n b.1 b.2
  transform : ∀ X ∈ 𝒳, X ⊆ Y → ∀ x, ∃ E ∈ G.lieC, ‖E‖ ≤ s₃ ∧
    ℓ.boxPairTransformAt P X 𝔫 (R X) s (z X) (C.complexAverages U n) x =
      expU (Complex.I • E) * (h₀ X x : GLN)

/-! ### The data satisfy the hypotheses of `lem:chain-link` -/

variable {h𝒳 hL 𝔫 R s ν Y z Zr Z}

omit [CompactSpace G.carrier] [NeZero N] in
theorem firstBound_nonneg {Cfl Cl e : ℝ} {𝔄 H : Form1 N C.size} (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl)
    (he : 0 ≤ e) (x : Site C.size) : 0 ≤ h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H x := by
  have h₁ : 0 ≤ (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x :=
    LocalisedSetting.weightedUnitNorm_nonneg
  have h₂ : 0 ≤ (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate
    ((U₃).extend 1).toConfig H x := LocalisedSetting.unitNormOn_nonneg
  have h₃ : 0 ≤ (𝔖₃).bondDecay ν.rate ℓ.ord_le (C.bondsMeeting n ℓ.ord_le
    (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x := LocalisedSetting.bondDecay_nonneg
  have h₄ : 0 ≤ ν.boundFactor C.L Cfl := FlowNumbers.boundFactor_nonneg hCfl
  unfold firstBound
  positivity

omit [CompactSpace G.carrier] [NeZero N] in
/-- The sources of `𝔪₃` grow at most by the factor `e^{δ d(x, y)}` from one site to another. -/
theorem exp_mul_firstSource_le {Cl e : ℝ} {𝔄 H : Form1 N C.size} (hδ : 0 ≤ ν.rate) (hCl : 0 ≤ Cl)
    (he : 0 ≤ e) (x y : Site C.size) : Real.exp (-ν.rate * (𝔖₃).D'.siteDist x y) *
      ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 y +
    Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate
      ((U₃).extend 1).toConfig H y + e * (𝔖₃).bondDecay ν.rate ℓ.ord_le
        (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) y) ≤
      ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
    Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate
      ((U₃).extend 1).toConfig H x + e * (𝔖₃).bondDecay ν.rate ℓ.ord_le
        (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x) := by
  have h₁ := (𝔖₃).exp_mul_unitNormOn_le hδ (T := (𝔖₃).plusSites) (U := ((U₃).extend 1).toConfig)
    (c := 𝔄) x y
  rw [LocalisedSetting.unitNormOn_plusSites, LocalisedSetting.unitNormOn_plusSites] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ((𝔖₃).exp_mul_unitNormOn_le hδ
    (T := (𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) (U := ((U₃).extend 1).toConfig)
      (c := H) x y) hCl
  have h₃ := mul_le_mul_of_nonneg_left ((𝔖₃).exp_mul_bondDecay_le hδ (hn := ℓ.ord_le)
    (T := C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x y) he
  linarith

omit [CompactSpace G.carrier] [NeZero N] in
/-- `𝔪₃` grows at most by the factor `e^{δ d(x, y)}` from one site to another. -/
theorem exp_mul_firstBound_le {Cfl Cl e : ℝ} {𝔄 H : Form1 N C.size} (hδ : 0 ≤ ν.rate)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (x y : Site C.size) : Real.exp (-ν.rate * (𝔖₃).D'.siteDist x y) *
      h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H y ≤ h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 H x :=
  (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (exp_mul_firstSource_le hδ hCl he x y)
    (FlowNumbers.boundFactor_nonneg hCfl))

/-- The transformation `k₃` of the first configuration has its values in `G^c` for a connected `G`
(Core, `prop:first-configuration`). -/
theorem IsFirstConfig.gauge_mem_complexified [ConnectedSpace G.carrier] {Wp : Finset (Site C.size)}
    {Cfl Cl e : ℝ} {B : FlowBase N C.toScales} {𝔄 y : Form1 N C.size} {A : ℓ.ChainArguments N}
    {k : Site C.size → GLN} (h : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y k)
    {x : Site C.size} (hx : x ∈ (𝔖₃).Y) : k x ∈ G.complexified :=
  G.sup_complexified_eq ▸ h.gauge_mem x

omit [NeZero N] in
/-- **The function `E°`** (Core, `prop:first-configuration`: "a function `E°` which vanishes on the
inner bonds with no end in `Λ_𝒳` and is at most `4B₈M⁶ε` on the others"), on a bond of a layer in
`Y₃ ∩ (W' ∪ 𝒵)`: it vanishes, or the bond is a bond of `T^{(n)}` with an end in `Λ_𝒳 ∩ Y₃` and the value is in
`𝔤^c` and at most `e`; for data `𝖥^Λ[𝐔]` which are a move of the averages of `𝐔` by at most `e`
at the boxes. -/
theorem firstExponent_eq_zero_or (hY : Cubes.IsUnionOfComponents 𝒳 Y) {e : ℝ}
    {U : Config N C.size}
    (hE : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, ∃ E ∈ G.lieC, ‖E‖ ≤ e ∧
      ‖E‖ < Real.log 2 ∧ ℓ.matchedBoxData P 𝒳 𝔫 R s z U n b.1 b.2 =
        expU (Complex.I • E) * C.complexAverages U n b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (𝔖₃).Y) :
    ℓ.firstExponent P 𝒳 𝔫 R s z U i b.1 b.2 = 0 ∨
      ℓ.firstExponent P 𝒳 𝔫 R s z U i b.1 b.2 ∈ G.lieC ∧
      ‖ℓ.firstExponent P 𝒳 𝔫 R s z U i b.1 b.2‖ ≤ e ∧
      b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi ∧
      ∃ h : i = n, h ▸ b ∈ C.bondsMeeting n ℓ.ord_le
        (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y) := by
  by_cases hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  · obtain ⟨X, hX, hXY, hbX, -⟩ := h𝒳.exists_mem_bondsWithin hY (le_of_mem_layerBonds_newSeqOn hb)
      hbΛ (mem_inter.1 (Scales.mem_bondsWithin.1 hbY).1).1
    obtain ⟨rfl, hbD⟩ := mem_layerBonds_of_mem_bondsMeeting_box hX hXY hb hbX
    obtain ⟨E, hEm, hEn, hE₂, hEe⟩ := hE X hX hXY b hbX
    rw [firstExponent_eq hE₂ hEe]
    exact .inr ⟨hEm, hEn, hbD, rfl, Scales.bondsMeeting_mono (subset_inter
      (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX)
        ((h𝒳 X hX).treatedBox_subset_unionSites.trans (subset_inter (CubeGrid.unionSites_mono hXY)
          fun x hx ↦ mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, hx⟩)))) hbX⟩
  · exact .inl (firstExponent_of_notMem hbΛ)

/-- **The data of the first configuration satisfy the hypotheses of `lem:chain-link`** (Core, the
proof of `prop:first-configuration`), with `𝒜° = 0` and the function `E°`, if the data `𝖥^Λ[𝐔]` are
a move of the averages of `𝐔` by at most `e` at the boxes. -/
theorem isLinkArgument_firstLinkArgument (hY : Cubes.IsUnionOfComponents 𝒳 Y) {r : ℝ}
    {hr : G.IsLogRadius r} {c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ m e : ℝ} {B : FlowBase N C.toScales}
    {𝔄 A' : Form1 N C.size} {A : ℓ.ChainArguments N}
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    (he : 0 ≤ e) (hE : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, ∃ E ∈ G.lieC, ‖E‖ ≤ e ∧
      ‖E‖ < Real.log 2 ∧ ℓ.matchedBoxData P 𝒳 𝔫 R s z A.config n b.1 b.2 =
        expU (Complex.I • E) * C.complexAverages A.config n b.1 b.2)
    (hm : ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
        A.form₃ x ≤ m)
    (hb : ∀ b ∈ bondsIn (𝔖₃).X, C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ +
      ‖A.form₃ b.1 b.2‖) ≤ m) :
    (𝔖₃).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hG ν U₃ Zr τ₀ (m + e)
      (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃) := by
  rw [hA.config_eq] at hE
  have hzero := (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
  refine ⟨hA.isFlowBase, hA.fluctuation_mem, fun _ _ ↦ hzero, hA.form_mem, fun i hi b hb hbY ↦ ?_,
    fun _ _ _ ↦ rfl, fun i hi b hb hbY hbD ↦ ?_, ⟨m, e, le_rfl, fun x hx ↦ ?_, he,
      fun i hi b hb hbY ↦ ?_⟩, fun b hbX ↦ ?_⟩
  · rcases firstExponent_eq_zero_or hY hE hb hbY with h | h
    exacts [(congrArg (· ∈ G.lieC) h).mpr hzero, h.1]
  · rcases firstExponent_eq_zero_or hY hE hb hbY with h | h
    exacts [h, absurd h.2.2.1 hbD]
  · refine le_trans (le_of_eq ?_) (hm x hx)
    change _ + LocalisedSetting.unitNormOn _ (LocalisedSetting.plusSites _) _ _ 0 _ + _ = _
    rw [LocalisedSetting.unitNormOn_zero, add_zero]
    rfl
  · rcases firstExponent_eq_zero_or hY hE hb hbY with h | h
    exacts [(norm_eq_zero.2 h).trans_le he, h.2.1]
  · change C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ + ‖(0 : Mat)‖ + ‖A.form₃ b.1 b.2‖) ≤ _
    rw [norm_zero, add_zero]
    exact (hb b hbX).trans (le_add_of_nonneg_right he)

/-! ### The first configuration -/

omit [NeZero N] in
/-- **`hd⁻¹ = e'h₀` with `e'` near `1`** (Core, the proof of `prop:first-configuration`), for the
transformations of the boxes continued by `1`, at a site of the domain. -/
theorem boxTransform_mul_inv_mem
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {U : Config N C.size} {s₃ : ℝ}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} (hs₃ : 0 ≤ s₃)
    (hs₃' : s₃ ≤ 1) (hT : ∀ X ∈ 𝒳, X ⊆ Y → ∀ x, ∃ E ∈ G.lieC, ‖E‖ ≤ s₃ ∧
      ℓ.boxPairTransformAt P X 𝔫 (R X) s (z X) (C.complexAverages U n) x =
        expU (Complex.I • E) * (h₀ X x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {y : Site C.size} (hy : y ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    ℓ.boxTransform P 𝒳 𝔫 R s z U y * (ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) y)⁻¹ ∈
        G.complexified ∧
      ‖((ℓ.boxTransform P 𝒳 𝔫 R s z U y *
        (ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) y)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * s₃ := by
  by_cases h : ∃ X ∈ 𝒳, y ∈ (C.pi n ℓ.ord_le).unionSites X
  · obtain ⟨X, hX, hyX⟩ := h
    obtain ⟨E', hE', hEn, hEe⟩ := hT X hX (subset_of_mem_unionSites (ℓ := ℓ) hY hX hyX hy)
      ((C.cells n ℓ.ord_le).cubeOf y)
    rw [boxTransform, h𝒳.glueTransform_of_mem hX hyX, h𝒳.glueTransform_of_mem hX hyX, hEe,
      mul_inv_cancel_right]
    exact ⟨Subgroup.subset_closure ⟨E', hE', rfl⟩,
      (norm_expU_I_smul_sub_one_le_two_mul (hEn.trans hs₃')).trans (by gcongr)⟩
  · push Not at h
    rw [boxTransform, glueTransform_of_notMem h, glueTransform_of_notMem h, inv_one, mul_one]
    exact ⟨one_mem _, by simpa using hs₃⟩

/-- **The first configuration from `lem:collar-flow` and `lem:chain-link`** (Core, the last part of
the proof of `prop:first-configuration`), in one setting: for the maps `𝔶`, `g` of the first lemma
and `𝒜`, `E`, `υ` of the second, if the regular data of the first configuration are the centre of a
link with the transformations `h₀` of the boxes, the data `𝖥^Λ[𝐔]` are a move of the averages of `𝐔`
by at most `e` at the boxes, and `hd⁻¹ = e^{iE'}h₀` with `‖E'‖ ≤ s₃ ≤ 1`. -/
theorem IsFirstArgument.isFirstConfig (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {Wp : Finset (Site C.size)}
    (hYp : (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ m e s₃ : ℝ} {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
    {A : ℓ.ChainArguments N}
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {χ : Site C.size → ℝ}
    {y : FlowArgument N C.toScales → Form1 N C.size}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hCfl : 0 ≤ Cfl)
    (hCl : 0 ≤ Cl) (hδ : 0 ≤ ν.rate) (hfl : (𝔖₃).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ U₃ Zr t y g)
    (hl : (𝔖₃).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl U₃ Zr χ 𝒜 E υ)
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hc : (𝔖₃).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₃
      (ℓ.glueTransform 𝒳 fun X y ↦ (h₀ X y : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        (h𝒳.firstLink 𝔫.toBoundaryParams hL Z))
    (he : 0 ≤ e) (hE : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, ∃ E ∈ G.lieC, ‖E‖ ≤ e ∧
      ‖E‖ < Real.log 2 ∧ ℓ.matchedBoxData P 𝒳 𝔫 R s z A.config n b.1 b.2 =
        expU (Complex.I • E) * C.complexAverages A.config n b.1 b.2)
    (hs₃ : 0 ≤ s₃) (hs₃' : s₃ ≤ 1)
    (hT : ∀ X ∈ 𝒳, X ⊆ Y → ∀ x, ∃ E ∈ G.lieC, ‖E‖ ≤ s₃ ∧
      ℓ.boxPairTransformAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) x =
        expU (Complex.I • E) * (h₀ X x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hm : ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
        A.form₃ x ≤ m)
    (hb : ∀ b ∈ bondsIn (𝔖₃).X, C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ +
      ‖A.form₃ b.1 b.2‖) ≤ m)
    (hχ : (𝔖₃).IsBoundaryCutoff 𝔫.cubeTest.M₁ n ((C.pi n ℓ.ord_le).unionSites Y) χ)
    (hτ₀ : τ₀ ≤ ϑ) (hle : m + e + 2 * s₃ ≤ ϑ) :
    h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A
      (y (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃))
      (h𝒳.firstTransform hL 𝔫 R s Y z 𝒜 E υ g B 𝔄 A.form₃) := by
  have hJ := isLinkArgument_firstLinkArgument hY hA he hE hm hb
  have hL' := hl.isChainLink τ₀ hτ₀ (m + e) (by linarith) _ hJ
  have hF := hfl.isCollarFlow τ₀ _ hL'.isFlowArgument
  have hsupp : (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) = (𝔖₃).Y := hYp
  -- the factor `e'` of `hd⁻¹ = e'h₀`, at the points of the determining set
  have hT₀ (x : Site C.size) (hx : x ∈ (𝔖₃).Y) := h𝒳.boxTransform_mul_inv_mem hY hs₃ hs₃' hT
    ((bc_firstSetting_mem_iff (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams)
      (Y₃ := (C.pi n ℓ.ord_le).unionSites Y) (isUnion_cells_unionSites ℓ Y)).2
        (mem_inter.1 hx).1)
  have hdata : ∀ i hi, ∀ b ∈ (𝔖₃).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₃).Y →
      (h𝒳.chainNewSeq hL).linkData (ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config)
        A.form₃ A.config i b.1 b.2 = ((𝔖₃).linkData n ((C.pi n ℓ.ord_le).unionSites Y)
          (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)).transform (fun y ↦
            ℓ.boxTransform P 𝒳 𝔫 R s z A.config y *
              (ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) y)⁻¹ *
                ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : GLN)) y) i b.1 b.2 := fun i hi b hb hbY ↦ by
    simp only [inv_mul_cancel_right]
    exact h𝒳.linkData_eq_transform hY hA.config_eq hA.boxField_eq (fun X hX hXY b hb ↦
      let ⟨E, _, _, h₂, h⟩ := hE X hX hXY b hb
      ⟨E, h₂, h⟩) hb
        (Scales.bondsWithin_mono (h𝒳.firstSetting_Y_subset 𝔫.toBoundaryParams hL _) hbY)
  obtain ⟨hdef, hlink⟩ := hL'.link _ _ _ _ _ hc hT₀ hle hdata
  have hbound (x : Site C.size) (hx : x ∈ (𝔖₃).Y) : (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig
      (y (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃)) x x
      (2 * Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      Cl * (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((U₃).extend 1).toConfig
        A.form₃ x + e * (𝔖₃).bondDecay ν.rate ℓ.ord_le
          (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x)) := by
    refine (hL'.isFormBoundAt hCfl hF hx).mono ?_
    have h₀ : (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).inner x = 0 :=
      LocalisedSetting.unitNormOn_zero
    rw [h₀, add_zero]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
    refine LocalisedSetting.dataNorm_le_mul_bondDecay he fun i hi b hb hbY ↦ ?_
    rcases firstExponent_eq_zero_or hY (hA.config_eq ▸ hE) hb hbY with h | h
    exacts [.inl h, .inr ⟨h.2.1, h.2.2.2⟩]
  -- the sites next to the domain
  have hnear : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (𝔖₃).plusSites,
      unitNorm ((U₃).extend 1).toConfig (y (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃))
        ((𝔖₃).D.spacingAt x) x ≤ h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 A.form₃ x := fun x hx ↦ by
    have hnn (x : Site C.size) := add_nonneg (add_nonneg
      (LocalisedSetting.weightedUnitNorm_nonneg (𝔖 := 𝔖₃) (δ := ν.rate)
        (U := ((U₃).extend 1).toConfig) (c := 𝔄) (x := x))
      (mul_nonneg hCl (LocalisedSetting.unitNormOn_nonneg (𝔖 := 𝔖₃)
        (T := (𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) (δ := ν.rate)
          (U := ((U₃).extend 1).toConfig) (c := A.form₃) (x := x))))
      (mul_nonneg he (LocalisedSetting.bondDecay_nonneg (𝔖 := 𝔖₃) (δ := ν.rate) (hn := ℓ.ord_le)
        (T := C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y))
          (x := x)))
    by_cases hxY : x ∈ (𝔖₃).Y
    · exact (hbound x hxY).1.trans (mul_le_mul_of_nonneg_right
        (FlowNumbers.two_mul_le_boundFactor hδ hCfl) (hnn x))
    · obtain ⟨hxu, hxp⟩ := mem_inter.1 hx
      obtain ⟨x₀, hx₀, hd⟩ := mem_siteNbhd.1 (mem_inter.1 hxp).2
      have hsc : (𝔖₃).D.toDomSeq.sc x = 0 := by
        by_contra h
        exact hxY (h𝒳.mem_firstSetting_Y_of_mem_Ω 𝔫.toBoundaryParams hL _ le_rfl
          (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x 1).2 (Nat.one_le_iff_ne_zero.2 h)) hxu)
      have hL₁ : C.L ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
        Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _
      refine hF.unitNorm_le_boundFactor_mul hδ hCfl (by omega) hnn
        (fun w w' ↦ exp_mul_firstSource_le hδ hCl he w w') (fun w hw ↦ ?_)
          (fun w hw ↦ (hbound w hw).1)
          hx₀ hd hxY hsc fun w hw ↦ h𝒳.mem_firstSetting_X 𝔫.toBoundaryParams hL _ (i := 0) hx₀
            ((h𝒳.chainNewSeq hL).Ω_zero ▸ mem_univ x₀) (by rw [pow_zero, mul_one]; omega)
      have h₁ := hL'.weightedUnitNorm_le w hw
      have h₂ : (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig
          (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃).inner w = 0 :=
        LocalisedSetting.unitNormOn_zero
      rw [h₂, add_zero] at h₁
      refine h₁.trans ?_
      have h₃ := mul_nonneg hCl (LocalisedSetting.unitNormOn_nonneg (𝔖 := 𝔖₃)
        (T := (𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) (δ := ν.rate)
          (U := ((U₃).extend 1).toConfig) (c := A.form₃) (x := w))
      have h₄ := mul_nonneg he (LocalisedSetting.bondDecay_nonneg (𝔖 := 𝔖₃) (δ := ν.rate)
        (hn := ℓ.ord_le)
        (T := C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y))
          (x := w))
      change 2 * (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 w + Cl *
        (𝔖₃).unitNormOn ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate
          ((U₃).extend 1).toConfig A.form₃ w ≤ _
      linarith
  -- the bonds which are not bonds of the domain
  have hoff (b : Fin 4 × Site C.size) (hbX : b ∈ bondsIn (𝔖₃).X) (hbY : b ∉ bondsIn (𝔖₃).Y) :
      C.spacing 0 * ‖y (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃) b.1 b.2‖ ≤
        4 * (C.spacing 0 * (‖(χ b.2 : ℂ) • A.form₃ b.1 b.2‖ + ‖𝔄 b.1 b.2‖)) := by
    have h := hL'.norm_move_le b hbX
    change _ ≤ 4 * (C.spacing 0 * (‖(χ b.2 : ℂ) • A.form₃ b.1 b.2‖ + ‖(0 : Mat)‖ +
      ‖𝔄 b.1 b.2‖)) at h
    rw [norm_zero, add_zero] at h
    have h₂ : y (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 A.form₃) b.1 b.2 =
        𝒜 (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃) b.1 b.2 :=
      hF.form_eq b hbX fun h ↦ absurd h hbY
    rw [h₂]
    exact h
  refine ⟨hsupp.symm ▸ hdef, hF.form_mem, fun x ↦ ?_, fun b hbX hbY ↦ (hoff b hbX hbY).trans ?_,
    fun b hbX hbY hbn ↦ (hoff b hbX hbY).trans_eq ?_, fun x hx ↦ firstTransform_of_notMem hx, ?_, fun x hx ↦ (hbound x hx).1, hnear,
    hbound⟩
  · by_cases hx : x ∈ (𝔖₃).Y
    swap
    · rw [firstTransform_of_notMem hx]
      exact one_mem _
    rw [firstTransform_of_mem hx]
    have h₁ := Subgroup.mul_mem _ (Subgroup.mem_sup_right (hT₀ x hx).1)
      (Subgroup.mem_sup_left (T := G.complexified) (hc.gauge_mem x hx))
    rw [inv_mul_cancel_right, hA.config_eq] at h₁
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h₁ (Subgroup.mem_sup_right (hL'.factor_mem x hx)))
      (Subgroup.inv_mem _ (Subgroup.mem_sup_right (hF.gauge_mem x hx)))
  · have h₁ := hχ.mem_Icc b.2 (mem_bondsIn.1 hbX).1
    have h₂ : ‖(χ b.2 : ℂ) • A.form₃ b.1 b.2‖ ≤ ‖A.form₃ b.1 b.2‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₁.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h₁.2
    have h₃ : 0 ≤ C.spacing 0 := (C.spacing_pos 0).le
    gcongr
  · rw [hχ.eq_zero b.2 (mem_bondsIn.1 hbX).1 fun h ↦ hbn (siteNbhd_mono subset_rfl (Nat.sub_le _ 1) h), Complex.ofReal_zero, zero_smul, norm_zero, zero_add]
  · have h := hlink _ _ hF.eq_expMul
    simp only [inv_mul_cancel_right] at h
    rw [firstConfig, hsupp, DomainSeq.linkMinimiser_eq_minimiserAt]
    rw [hA.config_eq] at h ⊢
    refine h.trans fun b hb ↦ ?_
    rw [Config.gauge, Config.gauge, firstTransform_of_mem (mem_bondsIn.1 hb).1,
      firstTransform_of_mem (mem_bondsIn.1 hb).2]
    rfl

end Label.AreSmallOld

/-! ### `prop:first-configuration` -/

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {C : CubeSystem}
  {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- `lem:collar-flow` (Core) for the new sequence and a nonempty union `Y₃` of cubes of `π_n`, at the numbers of the
tests. -/
theorem IsCollarFlowConstants.hasCollarFlow_firstSetting
    (h : K.IsCollarFlowConstants hr hG eMc ν ϑ Cfl cg Cβ)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (hn : 1 ≤ n)
    {Y₃ : Finset (Site C.size)} (hY₃ : Y₃ ∈ (C.pi n ℓ.ord_le).nonemptyUnions) :
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL Y₃).HasCollarFlow 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑ Cfl cg
      Cβ := by
  obtain rfl := h𝔫.L_eq
  have he₁ := K.eM₁_le_of_mul_le hMc
  obtain ⟨Y, hYc, rfl⟩ := CubeGrid.mem_nonemptyUnions.1 hY₃
  refine 𝔫.toBoundaryParams_induction (p := fun 𝔟 ↦ (h𝒳.firstSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y)).HasCollarFlow 𝔟.hr 𝔟.hG ν ϑ Cfl cg Cβ) h𝔫
      fun hmT _ heM _ ↦ ?_
  exact h.refinement rfl _ (by omega) le_rfl n ℓ.ord_le hn C.eM _ heM _
    (Label.AreSmallOld.isRefinement_firstSetting hY₃)
    ⟨_, Label.AreSmallOld.isSupport_firstSetting K.M₁_pos (by omega) hMc⟩

/-- `lem:chain-link` (Core) for the new sequence and a nonempty union `Y₃` of cubes of `π_n`, at the numbers of the
tests. -/
theorem IsChainLinkConstants.hasChainLink_firstSetting
    (h : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (hn : 1 ≤ n)
    {Y₃ : Finset (Site C.size)} (hY₃ : Y₃ ∈ (C.pi n ℓ.ord_le).nonemptyUnions) :
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL Y₃).HasChainLink 𝔫.cubeTest.M₁ n Y₃ 𝔫.cubeTest.hr
      𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl := by
  obtain rfl := h𝔫.L_eq
  have he₁ := K.eM₁_le_of_mul_le hMc
  have hside := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL ℓ.ord_le
  rw [CubeSystem.pi_side] at hside
  have hside := Nat.le_of_mul_le_mul_right hside (pow_pos C.L_pos n)
  rw [show 𝔫.toBoundaryParams.eMc = eMc from h𝔫.eMc_eq] at hside
  obtain ⟨Y, hYc, rfl⟩ := CubeGrid.mem_nonemptyUnions.1 hY₃
  refine 𝔫.toBoundaryParams_induction (p := fun 𝔟 ↦ (h𝒳.firstSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y)).HasChainLink 𝔟.M₁ n ((C.pi n ℓ.ord_le).unionSites Y)
      𝔟.hr 𝔟.hG ν ϑcol ϑf ϑ Cl) h𝔫 fun hmT 𝔱 heM hM₁ ↦ ?_
  have hs : ∃ heM₁, (h𝒳.firstSetting ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, heM, hM₁⟩ hL
      ((C.pi n ℓ.ord_le).unionSites Y)).IsSupport K.eM₁ heM₁ K.R₂ :=
    ⟨_, Label.AreSmallOld.isSupport_firstSetting (h𝒳 := h𝒳) (hL := hL) (Y := Y)
      (𝔟 := ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, heM, hM₁⟩) K.M₁_pos (eM₁ := K.eM₁) (by omega)
        (R₂ := K.R₂) hMc⟩
  exact h.localised (S := C.toScales) rfl (h𝒳.chainNewSeq hL) hmT _ le_rfl n ℓ.ord_le hn _ C.eM _
    heM (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hside) _ _ hY₃
    ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
    ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ∩ ℓ.chainNewSupport 𝒳)
    _ inter_subset_left
    (fun i hi x hx y hy hyx ↦ h𝒳.mem_firstSetting_Y
      ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, heM, hM₁⟩ hL _ hi (by_contra fun hik ↦ notMem_empty x
        ((h𝒳.chainNewSeq hL).Ω_eq_empty i (not_le.1 hik) ▸ hx)) hx hy hyx)
    (fun i x hx hxi y hyx ↦ h𝒳.mem_firstSetting_X
      ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, heM, hM₁⟩ hL _ hx hxi hyx) hs

/-- **The first configuration over a base** (Core, `prop:first-configuration`): let `c₉`, `B₈` be
numbers of `prop:free-data`, `ϑ_col`, `C_fl` numbers of `lem:collar-flow`, and `ϑ_f`, `ϑ_l`, `C_l`
numbers of `lem:chain-link`.  There are `ϑ₁ > 0`, `c > 0` and `C'₃ ≥ 1` with the following property.
Let `Y₃` be a domain which contains the components which it meets, with
`Y₃ ∩ (Wp ∪ 𝒵) = Y₃ ∩ (W' ∪ 𝒵)`, and let `U` be
a reference field with a constant `t ≤ ϑ₁` as in `Label.AreSmallOld.IsFirstCentre`.  Then for every
cut-off `χ` there are the maps `𝔶`, `g` of `lem:collar-flow` and `𝒜`, `E`, `υ` of `lem:chain-link`
such that for every `ε > 0` with `eq:box-general-smallness` and all data with
`Label.AreSmallOld.IsFirstArgument` the first configuration is defined and `eq:first-configuration`
holds, with the field `𝔶₃` and the transformation `k₃` of the two lemmata.  These are holomorphic in
the parameters on which `W₀`, `𝔄` and `𝐇₃` depend holomorphically, and have values in `𝔤` and in `G`
for real data (`Label.AreSmallOld.IsFirstConfigMap`; Core, the last sentence of
`prop:second-configuration`).

The bound of the function `E°` is `6400B₈M^pε` with `p = 7`, and with `p = 6` if the isometries
`R_X` are trivial; the Core has `4B₈M⁶ε`. -/
theorem IsFreeDataConstants.exists_isFirstConfig {c₉ B₈ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hfl : K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ)
    (hl : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (hδ : 0 ≤ ν.rate) :
    ∃ ϑ₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (hL : 28 ≤ C.L) (Y : Finset (C.pi n ℓ.ord_le).Idx) (Wp : Finset (Site C.size)),
      1 ≤ n → ℓ.IsConfigDomain 𝒳 Y →
      (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
        (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ρ B₆ t : ℝ)
        (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Zr : MinimiserCentre G C.toScales)
        (Z : ℓ.ChainCentre G), t ≤ ϑ₁ →
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t →
      ∀ χ, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
          ((C.pi n ℓ.ord_le).unionSites Y) χ →
      ∃ y g 𝒜 E υ, ∃ h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n),
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCollarFlowMap
          𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ (SupportField.restrict _ Z.base) Zr t y g ∧
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsChainLinkMap n
          ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl
            (SupportField.restrict _ Z.base) Zr χ 𝒜 E υ ∧
        h𝒳.IsFirstConfigMap hL 𝔫 Y
          (h𝒳.IsFirstAdmissible hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t ε ϑ₁)
          (fun B 𝔄 H₃ ↦ y (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜 E B 𝔄 H₃))
          (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜 E υ g) ∧
        ∀ (τ₀ : ℝ) (B : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size) (A : ℓ.ChainArguments N),
        h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B
          𝔄 A' A →
        ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
        ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z A.config ∧
        ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z Z A.config
          (6400 * B₈ * (C.M : ℝ) ^ p * ε) (12800 * B₈ * (C.M : ℝ) ^ 7 * ε) h₀ ∧
        h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ p * ε) B 𝔄 A
          (y (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜 E B 𝔄 A.form₃))
          (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜 E υ g B 𝔄 A.form₃) := by
  obtain ⟨c₁, hc₁, C₃, hC₃, H₁⟩ := hc.exists_isMoveOn_and_matchedBoxData_eq
  obtain ⟨c₂, hc₂, H₂⟩ := hc.exists_boxPairTransform
  obtain ⟨c₃, hc₃, H₃⟩ := hc.exists_isBoxFieldDefined
  have hB₈ := hc.one_le
  refine ⟨min (min (ϑ / 2) ϑf) (min ϑcol (min c₁ 1)),
    lt_min (lt_min (half_pos hl.pos) hl.pos_f) (lt_min hfl.pos (lt_min hc₁ one_pos)),
    min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), C₃, hC₃, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y Wp hn ⟨hYc, hY⟩ hYp ε hε h16 h5 R ρ B₆ t z Zr Z ht hZ χ hχ
  simp only [le_min_iff] at ht h16 h5
  have hYd : (C.pi n ℓ.ord_le).unionSites Y ∈ (C.pi n ℓ.ord_le).nonemptyUnions := ⟨Y, hYc, rfl⟩
  obtain ⟨y, g, hyg⟩ := hfl.hasCollarFlow_firstSetting h𝔫 hMc h𝒳 hL hn hYd t ht.2.1 _
    hZ.isReferenceField Zr hZ.isReferenceCentre
  obtain ⟨𝒜, E, υ, hAE⟩ := hl.hasChainLink_firstSetting h𝔫 hMc h𝒳 hL hn hYd t
    (ht.1.1.trans (half_le_self hl.pos.le)) _
    hZ.isReferenceField hZ.chainStep_eq_one Zr hZ.isReferenceCentre χ hχ
  -- the transformations of the boxes at the reference field
  have hbox := fun X (hX : X ∈ 𝒳) (hXY : X ⊆ Y) (h : C.PlaqSmallOn n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) ε (fieldAverage C.toScales hr n ℓ.ord_le Z.base)) ↦
    H₂ C 𝔫 h𝔫 hM₂ n ℓ P X (h𝒳 X hX) ε hε h16.2.1 h5.2.1 _ h (R X) ρ B₆
  choose! Y₀ h₀ hbox using hbox
  suffices key : ∀ (τ₀ : ℝ) (B : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size)
      (A : ℓ.ChainArguments N), h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉
        B₈ ρ B₆ C₃ t τ₀ ε (min (min (ϑ / 2) ϑf) (min ϑcol (min c₁ 1))) B 𝔄 A' A →
      ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
      (∃ τ₀ ≤ ϑ, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y)
            𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ ϑ
              (ℓ.firstLinkArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z B 𝔄 A.form₃)) ∧
      ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z A.config ∧
      ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z Z A.config
        (6400 * B₈ * (C.M : ℝ) ^ p * ε) (12800 * B₈ * (C.M : ℝ) ^ 7 * ε) h₀ ∧
      h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ p * ε) B 𝔄 A
        (y (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜 E B 𝔄 A.form₃))
        (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜 E υ g B 𝔄 A.form₃) from
    ⟨y, g, 𝒜, E, υ, h₀, hyg, hAE, Label.AreSmallOld.isFirstConfigMap hY hyg hAE
      fun B 𝔄 H₃ ⟨τ₀, A', A, hH, hA⟩ ↦ by
        obtain ⟨h₁, h₂, -⟩ := key τ₀ B 𝔄 A' A hA 7 (.inl rfl)
        exact ⟨hH ▸ h₁, hA.config_eq ▸ h₂⟩,
      fun τ₀ B 𝔄 A' A hA p hp ↦ (key τ₀ B 𝔄 A' A hA p hp).2⟩
  intro τ₀ B 𝔄 A' A hA p hp
  replace hbox := fun X hX hXY ↦ hbox X hX hXY (hA.isBoxArgument.plaq X hX hXY)
  obtain ⟨m, hm₀, hm, hle⟩ := hA.exists_le
  obtain ⟨ϑ₁, hϑ₁⟩ : ∃ ϑ₁, ϑ₁ = min (min (ϑ / 2) ϑf) (min ϑcol (min c₁ 1)) := ⟨_, rfl⟩
  have hϑ₁l : ϑ₁ ≤ ϑ / 2 := hϑ₁ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hb : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X,
      C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ + ‖A.form₃ b.1 b.2‖) ≤ ϑ₁ := hϑ₁ ▸ hA.norm_le
  have hle₁ : t + τ₀ + m + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₁ := hϑ₁ ▸ hle
  simp only [le_min_iff] at hle
  have hM := C.one_le_cast_M
  have ht₀ := hZ.nonneg
  have hτ₀ := hA.nonneg
  have hM7 : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hMp : 6400 * B₈ * (C.M : ℝ) ^ p * ε ≤ 6400 * (B₈ * (C.M : ℝ) ^ 7 * ε) := by
    rw [mul_assoc, mul_assoc, mul_assoc B₈]
    gcongr
    omega
  have hC : 32000 * B₈ * (C.M : ℝ) ^ 7 * ε = 32000 * (B₈ * (C.M : ℝ) ^ 7 * ε) := by ring
  rw [hC] at hle hle₁
  have hav : fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base =
      fieldAverage C.toScales hr n ℓ.ord_le Z.base := by rw [h𝔫.cubeTest_eq]; rfl
  -- the averages of `𝐔` and the data of the boxes
  have hreg : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) Z.base ∈
      regularFields (h𝒳.chainNewSeq hL)
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) hG t :=
    restrict_mem_regularFields_of_subset (LocalisedSetting.Y_subset_X
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)))
        hZ.isReferenceField.mem_regularFields
  have hmove : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      A' b.1 b.2 ∈ G.lieC := hA.move_mem
  have hconf : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) A.config
      (moveC Z.base.toConfig ((C.spacing 0 : ℂ) • A')) := fun b hb ↦
    (hA.config_eq_move b hb).trans (by simp only [expMul, moveC, Pi.smul_apply, smul_smul])
  -- the averages are read in `W ∪ 𝒵`
  have hss : (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳) ⊆ (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    inter_subset_inter_left (union_subset_union_left ℓ.support_subset_linkSupport)
  have H := H₁ C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε h16.1 h5.1 Z.base t ht₀ ht.2.2.1 (restrict_mem_regularFields_of_subset hss hreg) A'
    (fun b hb ↦ hmove b (bondsIn_mono hss hb)) A.config (hconf.mono hss) R ρ B₆ z hA.isBoxArgument
  have hB : ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z Z A.config
      (6400 * B₈ * (C.M : ℝ) ^ p * ε) (12800 * B₈ * (C.M : ℝ) ^ 7 * ε) h₀ := by
    refine ⟨fun X hX hXY ↦ (hbox X hX hXY).2.1, fun X hX hXY ↦ ⟨Y₀ X, fun b hb ↦ ?_, fun b hb ↦ ?_⟩,
      fun X hX hXY b hb ↦ (H X hX hXY).2.2 p (by omega) (fun h ↦ ?_) n ℓ.ord_le le_rfl b hb,
      fun X hX hXY x ↦ ?_⟩
    · obtain ⟨B, hB, hBn, hBe⟩ := (hbox X hX hXY).1 b hb
      refine ⟨B, G.lie_subset_lieC hB, hBn.trans ?_, hBe.trans
        (congrArg (fun V : GField G _ ↦ expU (Complex.I • B) * V.toConfig b.1 b.2) hav.symm)⟩
      have h₁ : (C.M : ℝ) ^ 6 ≤ (C.M : ℝ) ^ p := pow_le_pow_right₀ hM (by omega)
      gcongr
      norm_num
    · rw [hZ.boxField_eq X hX hXY b hb, hA.isBoxArgument.centre_eq X hX hXY, hav,
        (hbox X hX hXY).2.2.1]
    · exact (hp.resolve_left (by omega)).2 X hX hXY
    · rw [hA.isBoxArgument.centre_eq X hX hXY]
      exact (hbox X hX hXY).2.2.2 _ (H X hX hXY).1 x
  have hD : ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z A.config :=
    { isAverageDefined := fun X hX hXY ↦ (H X hX hXY).2.1
      average_mem := fun X hX hXY b hb ↦ sup_comm G.complexified _ ▸ (H X hX hXY).1.mem_sup hb
      isBoxFieldDefined := fun X hX hXY ↦ by
        rw [hA.isBoxArgument.centre_eq X hX hXY]
        exact H₃ C 𝔫 h𝔫 hM₂ n ℓ P X (h𝒳 X hX) ε hε h16.2.2 h5.2.2 _
          (hA.isBoxArgument.plaq X hX hXY) (R X) ρ B₆ _ (H X hX hXY).1
      norm_sub_one_lt := fun X hX hXY b hb ↦ by
        obtain ⟨E, -, -, hE, hEe⟩ := hB.exponent X hX hXY b hb
        rw [hEe, mul_inv_cancel_right]
        exact norm_exp_sub_one_lt_one (by rwa [norm_I_smul]) }
  choose! Y₁ hY₁ using hB.centre
  have hcentre := h𝒳.isLinkCentre_firstLink hY hl.pos_f.le hZ.isRegularCentre hZ.radius_le
    hZ.bound_eq (Y₀ := Y₁) (h₀ := h₀) (fun X hX hXY ↦
        (hY₁ X hX hXY).1.mono subset_rfl (by linarith))
      hB.eq_one
      fun X hX hXY ↦ (hY₁ X hX hXY).2
  exact ⟨⟨τ₀, by linarith, (Label.AreSmallOld.isLinkArgument_firstLinkArgument hY hA (by positivity)
    hB.exponent (m := ϑ₁) (fun x hx ↦ (hm x hx).trans (by linarith)) hb).mono (by linarith)⟩, hD, hB,
    hA.isFirstConfig hY hYp hfl.nonneg hl.nonneg hδ hyg hAE hcentre (by positivity) hB.exponent (by positivity)
      (by linarith) hB.transform (m := ϑ₁) (fun x hx ↦ (hm x hx).trans (by linarith)) hb hχ (by linarith)
        (by linarith)⟩

end MinimiserConstants

end CoreLean.WilsonLoop
