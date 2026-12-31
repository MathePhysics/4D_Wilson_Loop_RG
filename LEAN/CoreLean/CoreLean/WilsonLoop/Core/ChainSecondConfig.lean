module

public import CoreLean.WilsonLoop.Core.ChainSecondArgument
public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.ChainSecondNorm

/-!
# The second configuration of the chain over a base

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration`: the hypotheses on the
reference field and on the pair, the conclusions, and the last step of the proof, which obtains the
second configuration `c₂` from `lem:collar-flow` and `lem:chain-link` in one setting.  The numbers
are chosen in `CoreLean.WilsonLoop.Core.ChainSecondExists`.

## Main definitions

* `Label.AreSmallOld.IsSecondCentre`: the hypotheses on the reference field `U`.
* `Label.AreSmallOld.IsSecondArgument`: those on the pair, beyond the hypotheses of
  `prop:first-configuration` (`Label.AreSmallOld.IsFirstArgument`).
* `Label.AreSmallOld.IsSecondConfig`: the conclusion `eq:second-configuration`.
* `Label.AreSmallOld.IsSecondSource`: the conclusions (i)–(iii) on `𝒜°`, `E°` and `h = eh₀`.

## Main statements

* `Label.AreSmallOld.IsFirstConfig.isSecondConfig`: the second configuration in one setting.

## References

* Core, `prop:second-configuration` and its proof, `lem:collar-flow`, `lem:chain-link`,
  `eq:link`, `eq:second-configuration`, `eq:second-smallness`, `def:chain-pair`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The hypotheses and the conclusions -/

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ν : FlowNumbers)
  (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
  (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Zr : MinimiserCentre G C.toScales)
  (Z : ℓ.ChainCentre G)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The setting of the second link: the refinement `eq:second-sequence` on `Y₂ ∖ 𝒲₂`. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- **The hypotheses of `prop:second-configuration` on the reference field** (Core), and the centres
at which the minimisers are formed: (a) the restriction of `U` to `Y₂^∼` is a reference field with
the constant `t` for the old sequence and its refinement on `Y₂ ∖ 𝒲₂`, and `Zr` is its centre; (b)
in every box of a component `X ⊆ Y₂` there is a gauge `v_X`, on the sites of the box only, in which
`U` is small with the constant `t_Λ` and the exponent `β_b = ½(1 + β_d)`; the regular data of the
second configuration are the centre of a minimiser with the numbers `ν`; and the reference data of
the boxes at the centre are `V₀[U]`. -/
structure IsSecondCentre (t tΛ : ℝ) : Prop where
  isReferenceField : IsReferenceField 𝔖₂ 𝔫.cubeTest.hG t U₂
  isReferenceCentre : (𝔖₂).IsReferenceCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U₂ Zr
  /-- The hypothesis (b). -/
  exists_isBoxFrame : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∃ v A, IsBoxFrame C.toScales G n ((1 + ν.βd) / 2) tΛ
    (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A
  isRegularCentre : (𝔖₂).D'.IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG (𝔖₂).Y ν.a₀v ν.a₁v
    (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)
  cutReference_eq : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X,
    Z.cutReference.toComplex n b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X)
      (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig n b.1 b.2

/-- **The hypotheses of `prop:second-configuration` on the pair** (Core), beyond those of
`prop:first-configuration`, for the transformation `k₃` of the first configuration: `W₀` is a base
with the constant `τ₀` for the refinement on `Y₂ ∖ 𝒲₂` which satisfies the hypothesis of
`lem:collar-flow`, with a transformation `g₂` of its own; `N(𝐒₀) ≤ τ₀` also at the sites next to
`Y₃` (`def:chain-base`(iii)); `𝐇₂` has its values in `𝔤^c`; the reference data of the boxes are
`V₀[𝐔]`; and `ς` is at least the number `eq:second-smallness`, with `ϑ = C₂₄M⁷ε` and
`e₃ = C₂₅M⁷ε`. -/
structure IsSecondArgument (t τ₀ tΛ ϑ e₃ ς : ℝ) (B : FlowBase N C.toScales) (g₂ : Site C.size → GLN)
    (𝔄 : Form1 N C.size) (A : ℓ.ChainArguments N) (k₃ : Site C.size → GLN) : Prop where
  isFlowBase : (𝔖₂).IsFlowBase 𝔫.cubeTest.hG ν U₂ Zr τ₀ ⟨B.config, B.form, g₂⟩
  unitNorm_form_le : ∀ x ∈ (𝔖₃).plusSites,
    unitNorm ((U₃).extend 1).toConfig B.form ((𝔖₃).D.spacingAt x) x ≤ τ₀
  form_mem : ∀ b ∈ bondsIn (𝔖₂).X, A.form₂ b.1 b.2 ∈ G.lieC
  cutReference_eq : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
    ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2
  /-- The number `ς` of `eq:second-smallness`. -/
  exists_le : ∃ m₃ m₂, h𝒳.IsSourceBound hL 𝔫 ν Y Z 𝔄 A.form₃ m₃ ∧ 0 ≤ m₃ ∧ 0 ≤ m₂ ∧
    (∀ x ∈ (𝔖₂).Y, (𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂))
      ν.rate ((U₂).extend 1).toConfig (AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂) x ≤ m₂) ∧
    t + τ₀ + tΛ + m₃ + m₂ + (ϑ + e₃) ≤ ς
  /-- The fields of the two links are small on every bond, as `lem:chain-link` supposes. -/
  norm_le : ∀ b ∈ bondsIn (𝔖₂).X, C.spacing 0 * (‖B.form b.1 b.2‖ + ‖𝔄 b.1 b.2‖ +
    ‖A.form₃ b.1 b.2‖ + ‖AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂ b.1 b.2‖) ≤ ς

/-- **The conclusion `eq:second-configuration` of `prop:second-configuration`** (Core), for the
field `𝔶₂`, the transformation `k₂`, and the data `J` of the second link: the second configuration
is defined, `c₂ = (e^{ia₀𝔶₂}W₀)^{k₂}` on the bonds of `Y₂ ∖ 𝒲₂`, and
`N(𝔶₂; x) ≤ 2C_fl(𝔪₃(x) + n_{𝒜°}(x) + C_l n^∂_{𝐇'₂}(x) + e_{E°}(x))`, where `𝔪₃` is the right side
of `eq:first-configuration`, with the bound `e` of the function `E°` of the first link. -/
structure IsSecondConfig (Wp : Finset (Site C.size)) (Cfl Cl e : ℝ) (𝔄 : Form1 N C.size)
    (A : ℓ.ChainArguments N) (J : LinkArgument N C.toScales) (y : Form1 N C.size)
    (k : Site C.size → GLN) : Prop where
  isDefined : (𝔖₂).D'.IsMinimiserAtDefined 𝔫.cubeTest.hG
    ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ Wp)) ν.a₀v
      (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData
          (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂
            (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A))
  form_mem : ∀ b ∈ bondsIn (𝔖₂).X, y b.1 b.2 ∈ G.lieC
  /-- `k₂` has its values in the group generated by `G` and `G^c`. -/
  gauge_mem : ∀ x ∈ (𝔖₂).Y, k x ∈ G.carrier ⊔ G.complexified
  eq_gauge : EqOnBondsIn (𝔖₂).Y (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp
    ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z A) ((expMul (C.spacing 0 : ℂ) y J.config).gauge k)
  unitNorm_le : ∀ x ∈ (𝔖₂).Y, unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x ≤
    2 * Cfl * (h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 A.form₃ x +
      (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig J.inner x +
        Cl * (𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂)) ν.rate
          ((U₂).extend 1).toConfig J.outer x + (𝔖₂).dataNorm ν.rate J.exponent x)

/-- **The conclusions (i)–(iii) of `prop:second-configuration`** (Core), for the data `J` of the
second link, the transformations `h` and `h₀`, the constant `K` (`C₂₈`) and the number `ς`:

* (i) `𝒜°` vanishes at a distance of more than `8M_c a_h` from `𝒲₂`, and
  `N(𝒜°; x) + [𝒜°]_{β_d}(x) ≤ K (a_h/a_n) ς`, in the unit of the old sequence, which is `a_h` within
  this distance;
* (ii) `E°` vanishes on the bonds which are not bonds of the same layer of the old sequence and on
  those with no end in `𝒵''`; `‖E°(c)‖ ≤ K (a_i/a_n) ς` on the layers `i < n`, and
  `‖E°(c)‖ ≤ K M ς` on the layer `n`;
* (iii) `h = eh₀` on `Y₂` with values of `e` in `G^c`, `‖e - 1‖ ≤ K ς`, and `h₀` has its values in
  `G`. -/
structure IsSecondSource (K ς : ℝ) (J : LinkArgument N C.toScales) (h h₀ : Site C.size → GLN) :
    Prop where
  inner_eq_zero : ∀ μ, ∀ x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (8 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n), J.inner μ x = 0
  inner_le : ∀ x ∈ (𝔖₂).plusSites,
    unitNorm ((U₂).extend 1).toConfig J.inner ((𝔖₂).D.spacingAt x) x +
      (𝔖₂).unitHolder ν.βd ((U₂).extend 1).toConfig J.inner x ≤
        K * (C.spacing (P.oldOrder n) / C.spacing n) * ς
  exponent_eq_zero : ∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
    b ∉ (𝔖₂).D.layerBonds i hi ∨
      b ∉ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳) →
        J.exponent i b.1 b.2 = 0
  exponent_le_of_lt : ∀ i hi, i < n → ∀ b ∈ (𝔖₂).D'.layerBonds i hi,
    b ∈ C.bondsWithin i hi (𝔖₂).Y → ‖J.exponent i b.1 b.2‖ ≤ K * (C.spacing i / C.spacing n) * ς
  exponent_le : ∀ b ∈ (𝔖₂).D'.layerBonds n ℓ.ord_le, b ∈ C.bondsWithin n ℓ.ord_le (𝔖₂).Y →
    ‖J.exponent n b.1 b.2‖ ≤ K * C.M * ς
  transform : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳),
    ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ K * ς ∧ h x = w * h₀ x
  reference_mem : ∀ x, h₀ x ∈ G.carrier

/-! ### The second configuration in one setting -/

/-- **The transformation `k₂ = hυg⁻¹`** (Core, `prop:second-configuration`, `eq:link`): the
transformation `h` of the second link and the function `υ` of `lem:chain-link`, both at the points
of the determining set of the refinement, and the transformation `g` of `lem:collar-flow`, for the
maps `𝒜`, `E`, `υ` and `g` of the two lemmata at the data `J`. -/
def secondGauge (𝒜 : LinkArgument N C.toScales → Form1 N C.size)
    (E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales)
    (υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (J : LinkArgument N C.toScales) (h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (x : Site C.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  h (bc (𝔖₂).D'.toDomSeq x) * υ J (bc (𝔖₂).D'.toDomSeq x) * (g ⟨J.toFlowBase, 𝒜 J, E J⟩ x)⁻¹

variable {h𝒳 hL 𝔫 ν Y Y₂ Zr Z}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The support `Y₂ ∩ (𝒴 ∩ Wp)` of the second configuration is `(Y₂ ∖ 𝒲₂) ∩ W'`, if `Wp` and the
support `W` of the label have the same part in `Y₂ ∖ 𝒲₂`. -/
theorem inter_chainOuterRegion_inter_eq {T Wp : Finset (Site C.size)}
    (hYp : (T \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ Wp =
      (T \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport) :
    T ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ Wp) =
      (T \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport := by
  rw [← hYp]
  ext x
  have : x ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳 ↔ x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 :=
    mem_compl
  simp only [mem_inter, mem_sdiff, this]
  tauto

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The centres of the blocks of the second link lie in `Y₂ ∩ (W' ∪ 𝒵)`**: the block of a site of
the support of the link has the order of the site for the localised sequence. -/
theorem bc_secondSetting_mem {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
    bc (𝔖₂).D'.toDomSeq x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := by
  have hΩ : x ∉ (𝔖₂).D'.Ω (n + 1) := by
    rw [secondSetting_D', outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
    exact notMem_empty _
  have hsc : (𝔖₂).D'.toDomSeq.sc x ≤ n := DomainSeq.sc_le_of_notMem hΩ
  refine mem_inter.2 ⟨(DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₂)
    hsc).2 (mem_sdiff.1 (mem_inter.1 hx).1).1, ?_⟩
  have hlt : dinf x (bc (𝔖₂).D'.toDomSeq x) < C.L ^ (𝔖₂).D'.toDomSeq.sc x :=
    dinf_bc_lt (S := (𝔖₂).D'.toDomSeq) x
  rcases Nat.eq_zero_or_pos ((𝔖₂).D'.toDomSeq.sc x) with h0 | hpos
  · rw [h0, pow_zero, Nat.lt_one_iff, dinf_eq_zero] at hlt
    exact hlt ▸ mem_union_left _ (mem_inter.1 hx).2
  · refine h𝒳.mem_linkSupport_union_of_mem_chainNewSeq hL (e' := 1)
      (by have := C.eM₂_add_two_le; omega) hpos (hsc.trans ℓ.ord_le) (x := x)
      (chainOldΩ_subset_chainNewΩ _ ((𝔖₂).Ω_subset _
        (((𝔖₂).D'.toDomSeq.mem_iff x _).2 le_rfl))) ?_
    rw [dinf_comm]
    exact hlt.le.trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))

/-- The transformation `k₂` of the second configuration has its values in `G^c` for a connected `G`
(Core, `prop:second-configuration`). -/
theorem IsSecondConfig.gauge_mem_complexified [ConnectedSpace G.carrier]
    {Wp : Finset (Site C.size)} {Cfl Cl e : ℝ} {𝔄 y : Form1 N C.size} {A : ℓ.ChainArguments N}
    {J : LinkArgument N C.toScales} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl e 𝔄 A J y k) {x : Site C.size}
    (hx : x ∈ (𝔖₂).Y) : k x ∈ G.complexified :=
  G.sup_complexified_eq ▸ h.gauge_mem x hx

/-- **The second configuration from `lem:collar-flow` and `lem:chain-link`** (Core, the last part of
the proof of `prop:second-configuration`), in one setting: for the maps `𝔶`, `g` of the first lemma
and `𝒜`, `E`, `υ` of the second, if the data `J` of the second link satisfy the hypotheses of
`lem:chain-link` with the constant `s`, its field `𝔄` is that of the first configuration, the
transformation is `h = eh₀` with `‖e - 1‖ ≤ η`, the regular data of the second configuration are the
centre of a link with `h₀`, and the data of the second configuration are `h𝖥h⁻¹`, `𝖥` the data
`eq:link-data`. -/
theorem IsFirstConfig.isSecondConfig {Wp : Finset (Site C.size)}
    (hYp : ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ Wp =
      ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    {ϑcol ϑf ϑ Cl Cfl cg e t τ₀ s η : ℝ} {Cβ : ℝ → ℝ} {χ : Site C.size → ℝ}
    {B : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : ℓ.ChainArguments N}
    {k₃ h h₀ : Site C.size → GLN} {J : LinkArgument N C.toScales}
    {y : FlowArgument N C.toScales → Form1 N C.size}
    {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A J.fluctuation k₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hfl : (𝔖₂).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ U₂ Zr t y g)
    (hl : (𝔖₂).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
      ϑcol ϑf ϑ Cl U₂ Zr χ 𝒜 E υ)
    (hJ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν U₂ Zr τ₀ s J)
    (hτ₀ : τ₀ ≤ ϑ) (hη : 0 ≤ η) (hs : s + η ≤ ϑ)
    (hc : (𝔖₂).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₂ h₀
      (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)) (hh₀ : ∀ x, h₀ x ∈ G.carrier)
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳),
      ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ η ∧ h x = w * h₀ x)
    (hdata : ∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
      outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData
          (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂
            (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A) i b.1 b.2 =
        ((𝔖₂).linkData n ((C.pi n ℓ.ord_le).unionSites Y₂) J).transform h i b.1 b.2) :
    h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl e 𝔄 A J (y ⟨J.toFlowBase, 𝒜 J, E J⟩)
      (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h) := by
  have hL' := hl.isChainLink τ₀ hτ₀ s (by linarith) _ hJ
  have hG := hfl.isCollarFlow τ₀ _ hL'.isFlowArgument
  have hsupp := inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) hYp
  have hT₀ (x) (hx : x ∈ (𝔖₂).Y) : h (bc (𝔖₂).D'.toDomSeq x) *
      (h₀ (bc (𝔖₂).D'.toDomSeq x))⁻¹ ∈ G.complexified ∧
      ‖((h (bc (𝔖₂).D'.toDomSeq x) * (h₀ (bc (𝔖₂).D'.toDomSeq x))⁻¹ : GLN) : Mat) - 1‖ ≤ η := by
    obtain ⟨w, hw₁, hw₂, hw₃⟩ := hw _ (bc_secondSetting_mem hx)
    rw [hw₃, mul_inv_cancel_right]
    exact ⟨hw₁, hw₂⟩
  obtain ⟨hdef, hlink⟩ := hL'.link h₀ (fun x ↦ h x * (h₀ x)⁻¹) _ (outerSeq[h𝒳, hL,
    𝔫.toBoundaryParams].linkData (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config)
      A.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A)) _ hc hT₀ hs
        fun i hi b hb hbY ↦ by simpa only [inv_mul_cancel_right] using hdata i hi b hb hbY
  refine ⟨hsupp.symm ▸ hdef, hG.form_mem, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · have h₁ := Subgroup.mul_mem _ (Subgroup.mem_sup_right (hT₀ x hx).1)
      (Subgroup.mem_sup_left (T := G.complexified) (hh₀ (bc (𝔖₂).D'.toDomSeq x)))
    rw [inv_mul_cancel_right] at h₁
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h₁ (Subgroup.mem_sup_right (hL'.factor_mem x hx)))
      (Subgroup.inv_mem _ (Subgroup.mem_sup_right (hG.gauge_mem x hx)))
  · have h := hlink _ _ hG.eq_expMul
    simp only [inv_mul_cancel_right] at h
    rw [secondConfig, hsupp, DomainSeq.linkMinimiser_eq_minimiserAt]
    exact h
  · refine (hL'.unitNorm_le hCfl hG hx).trans ?_
    have h₁ := hF.weightedUnitNorm_le hY₂ hδ hCfl hCl he x
    gcongr

end Label.AreSmallOld

end CoreLean.WilsonLoop
