module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.BoxDensityCovariance
public import CoreLean.WilsonLoop.Core.BoxWeightSplitting
public import CoreLean.WilsonLoop.Core.ChainRealTerm
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.WeightedActionCongr
public import CoreLean.WilsonLoop.Core.WilsonConfigurationsAtPair

/-!
# The Wilson part at the new background

The second statement of `lem:wilson-part` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`):
at the pair of the new background `U_n` and with the fields of `prop:chain-real`, the four
configurations of `def:wilson-part` are, on the bonds which their actions read, the transform of the
background `U^{(0)}_n` of the label by the transformation into the gauge of the boxes, `U_n`, the
background `U^r_0` of the box and `U_{n,X}(V_n)`, so that the Wilson part `𝖶_X` is the difference of
the actions of the label and of the new background near `X`, with the actions of the box.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.newBackgroundFields`: the fields of the term in a component
  at the new background.
* `CoreLean.WilsonLoop.Label.RChoice.IsNewBackgroundBodyCentre`: a centre of the body formed at the
  new background, regular for the two minimisers of `def:wilson-part`.
* `CoreLean.WilsonLoop.Label.RChoice.HasNewBackgroundConfigs`: the values of the configurations of
  `def:wilson-part` at the new background.
* `CoreLean.WilsonLoop.Label.RChoice.IsWilsonPartTerm`: the statement at the fields of a term.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.IsNewBackgroundBodyCentre.fullConfig_eq`, `.freeConfig_eq`,
  `.boxConfig_eq`, `.bodyConfig_eq`: the four configurations at the new background.
* `CoreLean.WilsonLoop.Label.RChoice.HasNewBackgroundConfigs.wilsonPart_eq`: the value of the Wilson
  part from them.
* `CoreLean.WilsonLoop.Label.RChoice.exists_isWilsonPartTerm`: the second statement of
  `lem:wilson-part` where `prop:chain-regular` and `prop:chain-real` hold.

## Implementation notes

* **The fields.**  The two statements of `lem:wilson-part` are tentative in the source: exactness
  holds at the fields of `prop:chain-real`, locality at truncated parameters.  Here the forms are
  those of `prop:chain-real` (`RChoice.IsNewBackgroundArguments`), which are formed on the whole
  supports.  Locality is `AreSmallOld.wilsonPart_congr`.
* **The centres.**  The centres of `c₃^full` and `U_{n,X}` are formed at the data themselves: the
  averages of `U_n` and the straight extension data of `V_n`, which are regular.  Their radius is
  `C_dε'`, that of the links of the chain `C_dε`.
* **The gauge.**  The data of the label are transformed by `v` into the gauge of the boxes
  (`def:box-fluctuation`(iv)), and the action does not see `v`.

## References

* Core, `lem:wilson-part`, `def:wilson-part`, `prop:chain-real`, `def:box-pair`, `eq:box-weight`,
  `eq:box-denominator`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}

/-- **The fields of the term in a component `X` at the new background** (Core, `prop:chain-real`,
`lem:label-data-background`), for the data `V` of the label in the gauge of the boxes and a
continuation `U` of `U_n`: the field `F` of the label is `V`, the field of the box is
`B' = (1/i) log(V^{(N)} V_0[U]⁻¹)`, and the coordinates are the `g_jB_j` of the stages at `V`. -/
def IsSmallOld.newBackgroundFields {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : SignedPerm (Fin 4)) (s : ℝ) (z : BoxPairCentre C n G) (V : Data G C.toScales)
    (U : GField G C.size) : ComponentFields C n P.toOperationParams G where
  old := V
  box := (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth).toComplex.bondRows
    (ℓ.boxPairReferenceAt P X 𝔫 R s z (C.complexAverages U.toConfig n))
  coord := (hX.labelCoordinates hL 𝔫 V).toForms

/-- The coordinates of the stages vanish off `D*_j`. -/
theorem IsSmallOld.starForms_newBackgroundFields {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {V : Data G C.toScales}
    {U : GField G C.size} : (hX.newBackgroundFields hL 𝔫 R s z V U).starForms ℓ X =
      (hX.labelCoordinates hL 𝔫 V).toForms := by
  funext m hm μ y
  exact Set.indicator_apply_eq_self.2 fun h ↦ lieForm_apply_of_notMem _ h

/-- The plaquettes based in the inner part of `X` lie in the domains of the body. -/
theorem plaqCorners_subset_bodyDomain {X : Finset (C.pi n ℓ.ord_le).Idx} {k : ℕ} {x : Site C.size}
    (hx : x ∈ ℓ.componentNbhd X 1) {μ ν : Fin 4} (h : μ ≠ ν) :
    plaqCorners x μ ν ⊆ ℓ.bodyDomain X k := by
  refine (plaqCorners_subset_siteNbhd h hx (mem_plaqCorners_self _ _ _)).trans
    (Subset.trans ?_ componentNbhd_two_subset_bodyDomain)
  refine (siteNbhd_mono subset_rfl ?_).trans
    ((CubeGrid.siteNbhd_subset_enlargeSites (C.r n ℓ.ord_le) 1 (ℓ.componentNbhd X 1)).trans ?_)
  · rw [mul_one]
    exact (C.r n ℓ.ord_le).side_pos
  · rw [componentNbhd, CubeGrid.enlargeSites_enlargeSites, componentNbhd]

namespace RChoice

/-- **A centre of the body at the new background** (Core, `def:wilson-part`, `prop:chain-real`), for
a component `X`: the data are `V''` in the gauge of the boxes, `Va`, the reference data `W₀`, the
data `V₀` of the label in the same gauge, the field `VΛ` of the boxes, the field `Vn` after the
operation, a continuation `U` of `U_n`, and the centres `z` of the boxes.  The links of the chain
have the radius `C_dε`, and the two minimisers of `def:wilson-part` the radius `C_dε'`. -/
structure IsNewBackgroundBodyCentre {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Kd : BackgroundFieldNumbers)
    (ε ε' : ℝ) (Va W₀ V₀ : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) (U : GField G C.size)
    (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) : Prop where
  /-- The centre of the chain, on the domains `𝖻_X`, `𝖻_X^∼` and `𝖻_X^{∼2}`, and those of the data
  of the label are formed at the new background. -/
  chain : ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd ε Va W₀ V₀ V₀ VΛ Vn U R s z (ℓ.bodyDomain X 0)
    (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) 𝒵.label 𝒵.chain
  /-- The centres of the boxes are those of the term. -/
  box_eq : 𝒵.box = z
  /-- The centre of `c₃^full` consists of the averages of `U_n` and of `U_n`. -/
  full_eq : 𝒵.full = ⟨Data.averages 𝔫.cubeTest.hr U, U, Kd.Cd * ε', Kd.B₆⟩
  /-- The centre of `c₃^full` is regular. -/
  isRegularCentre_full : (hρ.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRegularCentre
    𝔫.cubeTest.hr 𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v 𝒵.full
  /-- The centre of `U_{n,X}` consists of the straight extension data of `V_n` and of
  `U_{n,X}(V_n)`. -/
  free_eq : 𝒵.free = ⟨cubeData C 𝔫.cubeTest.hr n ℓ.ord_le Vn, (𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n
    ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) Vn).extend 1, Kd.Cd * ε', Kd.B₆⟩
  /-- The centre of `U_{n,X}` is regular. -/
  isRegularCentre_free : (𝔫.cubeTest.freeSeq n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X)).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v 𝒵.free

/-! ### The configurations at the new background -/

namespace IsNewBackgroundBodyCentre

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Kd : BackgroundFieldNumbers}
  {ε ε' : ℝ} {Va W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}

/-- **At the new background `c₃^full = U_n`** (Core, `lem:wilson-part`), where the averages of `U_n`
are the holomorphic ones. -/
theorem fullConfig_eq
    (H : IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε' Va W₀ V₀ VΛ Vn U X 𝒵)
    (havg : ∀ i (hi : i ≤ C.k),
      ∀ b ∈ (hρ.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport ρ.treated) →
          C.complexAverages U.toConfig i b.1 b.2 =
            (Data.averages 𝔫.cubeTest.hr U i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    hρ.fullConfig hL 𝔫 X 𝒵 U.toConfig = U.toConfig := by
  refine (H.isRegularCentre_full.centredMinimiser_eq fun i hi b hb hbY ↦ ?_).trans
    (by rw [H.full_eq])
  rw [H.full_eq]
  exact havg i hi b hb hbY

/-- **At the new background the minimiser with free data is `U_{n,X}(V_n)`** (Core,
`lem:wilson-part`), where `M^n(U_n) = V_n` in `X`. -/
theorem freeConfig_eq
    (H : IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε' Va W₀ V₀ VΛ Vn U X 𝒵)
    (hVn : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      C.complexAverages U.toConfig n b.1 b.2 = (Vn b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    𝒵.freeConfig 𝔫 X U.toConfig = ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) Vn).extend 1).toConfig := by
  refine (H.isRegularCentre_free.centredMinimiser_eq fun i hi b hb hbX ↦ ?_).trans
    (by rw [H.free_eq])
  have hin := CubeTestParams.le_of_mem_layerBonds_freeSeq hb
  rw [H.free_eq, Scales.complexStraightData_congr (V' := Vn.toConfig)
    (isUnion_cells_unionSites ℓ X) hVn hin hbX, ← toComplex_cubeData_apply 𝔫.cubeTest.hr C _ _ hin]
  rfl

/-- **At the new background the configuration of the box is `U^r_0`** (Core, `lem:wilson-part`, the
remark after `def:box-pair`), on the bonds in `X`, for the box of `X` at a field `Vt` which is `V_n`
on the bonds in `X` with no end in the box. -/
theorem boxConfig_eq
    (H : IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε' Va W₀ V₀ VΛ Vn U X 𝒵)
    {hX : ℓ.IsSmallOld P.toOperationParams X} {B₃ ϑ εp εb α : ℝ} {Vt : GField G (C.cellNum n)}
    (HB : hX.IsBoxAt hL 𝔫 (R X) s B₃ ϑ εp εb α (z X) Vt)
    (hVn : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      C.complexAverages U.toConfig n b.1 b.2 = (Vn b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hVt : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 = Vt b.1 b.2) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (𝒵.boxConfig 𝔫 R s X U.toConfig)
      ((ℓ.boxMinimiserAt P X 𝔫 (R X) s Vn).extend 1).toConfig := by
  have hout (b) (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) : Vn b.1 b.2 = (z X).outer b.1 b.2 :=
    (hVt b hb).trans (HB.outer_eq hb).symm
  have hdef : ℓ.IsBoxDefinedAt P X 𝔫 (R X) s (z X).outer :=
    ⟨(CubeTestParams.hasBoxBackground_iff_of_mem_extensions HB.outer_mem).2
      (HB.boxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion _),
        HB.isBoxPairCentreAt.isFreeDefined⟩
  have hU : 𝒵.boxConfig 𝔫 R s X U.toConfig = (z X).field.toConfig := by
    rw [BodyCentre.boxConfig, H.box_eq, ← HB.isBoxPairCentreAt.boxPairConfig_eq]
    exact CubeTestParams.boxPairConfig_congr (isUnion_cells_unionSites ℓ X) fun b hb ↦
      (hVn b (Scales.mem_outerBonds.1 hb).1).trans (congrArg _ (hout b hb))
  rw [hU, hX.boxMinimiserAt_congr_of_outerBonds hdef hout, boxMinimiserAt,
    ← HB.isBoxPairCentreAt.restrict_field]
  exact eqOnBondsIn_toConfig_iff.2 fun b hb ↦
    (extend_of_mem 1 (restrict _ (z X).field) (μ := b.1) (x := b.2) hb).symm

/-- **The configuration `c₁` of the body is the third configuration of the chain at the new
background** (Core, `lem:wilson-part`, `prop:chain-real`): at arguments `A` of the chain at the new
background which have the data of the label in `X`, at the fields of the term in `X` and the forms
of `A`.  The box of `X` is at a field `Vt` which is `V_n` on the bonds in `X` with no end in the
box, and `VΛ` and `W₀` are its background `V^r_Λ` and its reference data `V_0`. -/
theorem bodyConfig_eq
    (H : IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε' Va W₀ V₀ VΛ Vn U X 𝒵) (hX : X ∈ ρ.treated)
    {B₃ ϑ εp εb α : ℝ} {Vt : GField G (C.cellNum n)}
    (HB : (hρ X hX).IsBoxAt hL 𝔫 (R X) s B₃ ϑ εp εb α (z X) Vt)
    (hVn : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      C.complexAverages U.toConfig n b.1 b.2 = (Vn b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hVt : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 = Vt b.1 b.2)
    (hVΛ : ∀ b ∈ ℓ.treatedBoxBonds P X, VΛ b.1 b.2 = ℓ.boxBackgroundAt P X 𝔫 (R X) s Vt b.1 b.2)
    (hW₀ : ∀ b ∈ ℓ.treatedBoxBonds P X, (W₀ n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2)
    {Kc : CriticalExpansionNumbers} {ε₁ α₁ : ℝ} {A : ℓ.ChainArguments N}
    (hA : ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd Kc ε₁ α₁ Va W₀ V₀ VΛ Vn U A)
    (hlabel : A.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated (ℓ.bodyDomain X 0))
      (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1) hL 𝔫 𝒵.label
        (fun X ↦ (𝒵.label X).data.toComplex) (fun X ↦ (𝒵.label X).coord.toForms))
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (hf : (hρ X hX).FieldsAgree hL (f X)
      ((hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) V₀ U)) :
    hρ.bodyConfig hL 𝔫 R s X 𝒵 U.toConfig f A.form₁ A.form₂ A.form₃ =
      hρ.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 0) (ℓ.bodyDomain X 1)
        (ℓ.bodyDomain X 2) 𝒵.chain A := by
  have hout (b) (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) :
      C.complexAverages U.toConfig n b.1 b.2 = Vt.toConfig b.1 b.2 :=
    (hVn b (Scales.mem_outerBonds.1 hb).1).trans (congrArg _ (hVt b hb))
  rw [hρ.bodyConfig_congr hX (f' := fun _ ↦ (hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) V₀ U)
    (fun _ _ ↦ rfl) hf (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), AreSmallOld.bodyConfig]
  have hchain : 𝒵.chainAt ((hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) V₀ U) = 𝒵.chain := by
    rw [BodyCentre.chainAt, IsSmallOld.newBackgroundFields, ← H.chain.oldField_eq]
  rw [hchain]
  refine AreSmallOld.thirdConfig_congr isUnion_cells_bodyDomain
    (AreSmallOld.secondConfig_congr isUnion_cells_bodyDomain
      (AreSmallOld.firstConfig_congr isUnion_cells_bodyDomain ?_ (fun b hb hbΛ ↦ ?_)
        fun _ _ ↦ rfl) ?_ (fun b hb hbΛ ↦ ?_) fun _ _ ↦ rfl) ?_ (fun X' hX' ↦ ?_) fun _ _ ↦ rfl
  · exact fun _ _ ↦ by rw [hA.config_eq]; rfl
  · have hbX := hρ.mem_treatedBoxBonds_of_mem_bodyDomain hX (by norm_num) hb hbΛ
    rw [hA.boxField_eq, GField.toConfig_apply, hVΛ b hbX]
    simp only [AreSmallOld.pairArguments]
    rw [hρ.glueBoxes_of_mem hX hbX, H.box_eq]
    have hbW := (hρ X hX).treatedBoxBonds_subset_bondsWithin hbX
    exact (CubeTestParams.boxPairBackground_apply_congr hout hbW).trans
      (HB.boxPairBackgroundAt_eq hbW)
  · exact fun _ _ ↦ by rw [hA.config_eq]; rfl
  · have hbX := hρ.mem_treatedBoxBonds_of_mem_bodyDomain hX (by norm_num) hb hbΛ
    rw [hA.cutReference_eq, Data.toComplex_apply, hW₀ b hbX]
    simp only [AreSmallOld.pairArguments, ComplexData.ofLayer, Pi.mulSingle_eq_same]
    rw [hρ.glueBoxes_of_mem hX hbX, H.box_eq]
    exact CubeTestParams.boxPairReference_apply_congr (isUnion_cells_unionSites ℓ X) hout
      ((hρ X hX).treatedBoxBonds_subset_bondsWithin hbX)
  · exact fun _ _ ↦ by rw [hA.config_eq]; rfl
  · have hX'' := hX'
    rw [hρ.componentsIn_bodyDomain hX (Nat.zero_le 3), mem_singleton] at hX''
    subst hX''
    have hc := H.chain.isLabelDataCentre X' hX'
    have hA' := hlabel X' hX'
    dsimp only at hA'
    rw [hA', hc.data_eq, hc.coord_eq]
    simp only [AreSmallOld.pairArguments, dite_eq_left hX, H.box_eq,
      IsSmallOld.starForms_newBackgroundFields]
    rfl

/-- **The configuration `c^{(0)}_X[U_n]` of the label at the new background** (Core,
`def:label-data`(ii), `lem:label-data-background`), at fields of the term which are those of
`prop:chain-real`: on the bonds in `X` it is the configuration of the recursion with values in `G`,
at the data and the coordinates of the centre.  `hpair` is the statement of
`IsLabelPairConstant.pairLabelConfig_newBackground` at the first stage. -/
theorem labelConfig_eq
    (H : IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε' Va W₀ V₀ VΛ Vn U X 𝒵) (hX : X ∈ ρ.treated)
    (hpair : (hρ X hX).pairLabelConfig hL 𝔫 (𝒵.label X) (𝒵.label X).data.toComplex
      (𝒵.label X).coord.toForms 0 = ((𝒵.label X).field 0).toConfig)
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (hf : (hρ X hX).FieldsAgree hL (f X)
      ((hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) V₀ U)) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (hρ.labelConfig hL 𝔫 R s hX 𝒵 U.toConfig f)
      (((hρ X hX).realLabelConfig hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0).extend
        1).toConfig := by
  have hc := H.chain.isLabelDataCentre X
    (by rw [hρ.componentsIn_bodyDomain hX (Nat.zero_le 3)]; exact mem_singleton_self X)
  rw [hρ.labelConfig_congr hX (EqOnBondsIn.refl _ _)
    (f' := fun _ ↦ (hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) V₀ U) hf]
  have h : hρ.labelConfig hL 𝔫 R s hX 𝒵 U.toConfig
      (fun _ ↦ (hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) V₀ U) =
        ((𝒵.label X).field 0).toConfig := by
    rw [← hpair, hc.data_eq, hc.coord_eq, AreSmallOld.labelConfig, H.box_eq,
      IsSmallOld.starForms_newBackgroundFields]
    rfl
  rw [h, ← hc.isBackgroundCentre.restrict_field 0 (P.oldOrder_le n)]
  exact (eqOnBondsIn_toConfig_extend_restrict _ _ _).symm

end IsNewBackgroundBodyCentre

/-- **The configurations of `def:wilson-part` at the new background** (Core, `lem:wilson-part`,
`prop:chain-real`), for the data `V` of the label, a transformation `v` into the gauge of the boxes,
the field `V_n` after the operation, a continuation `U` of `U_n`, the fields `f` of the term and the
forms `H₁`, `H₂`, `H₃` of the links: on the bonds which the actions of the Wilson part read, they
are the transform of the background `U^{(0)}_n` of the label by `v` at the centres of the blocks,
`U_n`, the background `U^r_0` of the box and `U_{n,X}(V_n)`; and the configuration `c^{(0)}_X` of
`def:label-data` is the one with values in `G`. -/
structure HasNewBackgroundConfigs {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (v : Site C.size → G.carrier) (Vn : GField G (C.cellNum n)) (U : GField G C.size)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) : Prop where
  /-- `c₁` is the transform of the background of the label, on the bonds in `𝖻_X`. -/
  body_eq : EqOnBondsIn (ℓ.bodyDomain X 0) (hρ.bodyConfig hL 𝔫 R s X 𝒵 U.toConfig f H₁ H₂ H₃)
    ((ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v)).toConfig
  /-- `c₃^full = U_n`. -/
  full_eq : hρ.fullConfig hL 𝔫 X 𝒵 U.toConfig = U.toConfig
  /-- The configuration of the box is `U^r_0`, on the bonds in `X`. -/
  box_eq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (𝒵.boxConfig 𝔫 R s X U.toConfig)
    ((ℓ.boxMinimiserAt P X 𝔫 (R X) s Vn).extend 1).toConfig
  /-- The minimiser with free data is `U_{n,X}(V_n)`. -/
  free_eq : 𝒵.freeConfig 𝔫 X U.toConfig = ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) Vn).extend 1).toConfig
  /-- The configuration `c^{(0)}_X` of `def:label-data`, which the local Wilson part of
  `lem:wilson-tail` reads, is that of the recursion with values in `G`, on the bonds in `X`. -/
  label_eq : ∀ hX : X ∈ ρ.treated, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
    (hρ.labelConfig hL 𝔫 R s hX 𝒵 U.toConfig f)
    (((hρ X hX).realLabelConfig hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0).extend 1).toConfig

/-- **The value of the Wilson part at the new background** (Core, `lem:wilson-part`), from the
values of the configurations of `def:wilson-part`. -/
theorem HasNewBackgroundConfigs.wilsonPart_eq {ρ : ℓ.RChoice}
    {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {V : Data G C.toScales}
    {v : Site C.size → G.carrier} {Vn : GField G (C.cellNum n)} {U : GField G C.size}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {H₁ H₂ H₃ : Form1 N C.size}
    (H : HasNewBackgroundConfigs hρ hL 𝔫 R s V v Vn U X 𝒵 f H₁ H₂ H₃) (φ : ℕ → Site C.size → ℝ) :
    hρ.wilsonPart hL 𝔫 R s X φ 𝒵 U.toConfig f H₁ H₂ H₃ =
      -weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator
          (invCouplingSq 𝔫.g φ n)) (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).toConfig +
        weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator
          fun _ ↦ (𝔫.g n ^ 2)⁻¹) U.toConfig +
        ((𝔫.g n ^ 2)⁻¹ * ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 (R X) s Vn) -
          (𝔫.g n ^ 2)⁻¹ * ℓ.boxWeightAction X 𝔫 Vn : ℝ) := by
  have h₁ := weightedAction_congr_of_bondsIn (w := (ℓ.componentNbhd X 1 : Set _).indicator
    (invCouplingSq 𝔫.g φ n)) H.body_eq fun x hx μ ν hμν ↦
      plaqCorners_subset_bodyDomain (Set.mem_of_indicator_ne_zero hx) hμν.ne
  have h₂ : ((𝔫.g n ^ 2)⁻¹ : ℝ) * weightedAction ((ℓ.componentNbhd X 1 : Set _).indicator 1)
      U.toConfig = weightedAction ((ℓ.componentNbhd X 1 : Set _).indicator
        fun _ ↦ (𝔫.g n ^ 2)⁻¹) U.toConfig := by
    rw [← weightedAction_smul]
    congr 1
    funext x
    by_cases hx : x ∈ (ℓ.componentNbhd X 1 : Set (Site C.size)) <;> simp [hx]
  have h₃ := plaquetteAction_congr_of_eqOnBondsIn (ζ := ℓ.boxActionWeight X)
    (fun _ ↦ boxActionWeight_eq_zero_of_not_subset) H.box_eq
  rw [AreSmallOld.wilsonPart, h₁, H.full_eq, h₂, h₃, H.free_eq, GField.toConfig_gauge,
    weightedAction_gauge]
  push_cast
  rw [ofReal_boxWeightAction, ofReal_boxWeightAction, add_sub_assoc]
  rfl

/-- **`lem:wilson-part`, the second statement, at the fields of a term** (Core), for the data `V` of
the label, the block field `Vt`, centres `z` of the boxes, a transformation `v` into the gauge of
the boxes and reference data `W₀`, as in `RChoice.IsChainRealTerm`, and the cutoffs `φ` of the
coupling function of the label.

Let `V_n` be a field after the operation, `X` a treated component and `U` a continuation of `U_n`.
Then there is a centre of the body at the new background (`IsNewBackgroundBodyCentre`), and at it,
at the fields of the term in `X` and at the forms of `prop:chain-real`, the configurations of
`def:wilson-part` have their values (`HasNewBackgroundConfigs`), and the Wilson part is
`-A(g''_n(·)⁻²χ_𝖻, U^{(0)}_n) + A(g_n⁻²χ_𝖻, U_n) + g_n⁻² (A(ζ_X, U^r_0) - A(ζ_X, U_{n,X}(V_n)))`,
where `U^{(0)}_n` is the background of the label and `U^r_0 = U_{n,X}(V^r_Λ)` that of the box. -/
def IsWilsonPartTerm {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (φ : ℕ → Site C.size → ℝ) (Kd : BackgroundFieldNumbers)
    (Kc : CriticalExpansionNumbers) (ε₁ α₁ ε ε' : ℝ) (v : Site C.size → G.carrier)
    (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
  ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated),
  ∀ {U : GField G C.size}, restrict (ℓ.chainNewSupport ρ.treated) U =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG,
    IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε'
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (ρ.boxesBackground 𝔫 R s P Vt) Vn U X 𝒵 ∧
    ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {A : ℓ.ChainArguments N},
      (hρ X hX).FieldsAgree hL (f X)
        ((hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) (V.gauge v) U) →
      ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd Kc ε₁ α₁
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        (ρ.boxesBackground 𝔫 R s P Vt) Vn U A →
      HasNewBackgroundConfigs hρ hL 𝔫 R s V v Vn U X 𝒵 f A.form₁ A.form₂ A.form₃ ∧
      hρ.wilsonPart hL 𝔫 R s X φ 𝒵 U.toConfig f A.form₁ A.form₂ A.form₃ =
        -weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator
            (invCouplingSq 𝔫.g φ n)) (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).toConfig +
          weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator
            fun _ ↦ (𝔫.g n ^ 2)⁻¹) U.toConfig +
          ((𝔫.g n ^ 2)⁻¹ * ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 (R X) s Vn) -
            (𝔫.g n ^ 2)⁻¹ * ℓ.boxWeightAction X 𝔫 Vn : ℝ)

/-- **`lem:wilson-part`, the second statement, where `prop:chain-regular` and `prop:chain-real`
hold** (Core): there are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`, with the following
property.  Let `prop:chain-regular` and `prop:chain-real` hold at the fields of a term
(`IsChainRegularTerm`, `IsChainRealTerm`) with the numbers of the chain, and let `A B₃ε₁ ≤ ε'` and
`C'_dε' ≤ a^v_1`.  Then the second statement of `lem:wilson-part` holds at the term, for all cutoffs
`φ` (`IsWilsonPartTerm`). -/
theorem exists_isWilsonPartTerm {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {ε ε' : ℝ}, A * (K'.B₃ * ε₁) ≤ ε' → Kd.Cd' * ε' ≤ K'.a₁v →
      IsChainRealTerm hρ hL 𝔫 R s z Vt V Kd Kc ε₁ α₁ ε v W₀ →
      ∀ φ : ℕ → Site C.size → ℝ, IsWilsonPartTerm hρ hL 𝔫 R s z Vt V φ Kd Kc ε₁ α₁ ε ε' v W₀ := by
  obtain ⟨c₁, hc₁, Havg⟩ := ChainHyp.exists_complexAverages_eq_averages hr L
  obtain ⟨c₂, hc₂, Hnew⟩ := ChainHyp.exists_complexAverages_eq_newField hr L
  obtain ⟨c₃, hc₃, Hlabel⟩ := IsChainRegularTerm.exists_labelDataHyp (G := G) hr L
  refine ⟨min (min c₁ c₂) c₃, max 1 (2 * (L : ℝ) ^ 2), lt_min (lt_min hc₁ hc₂) hc₃,
    le_max_left _ _, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ H PN hN
    hO hK ε ε' hAε hε' Hreal φ Vn hVn X hX U hU
  subst hCL
  have Hinv := H.chainInvariantHyp Vn hVn
  have hT := hO.minimiserSetting.cubeTest_eq
  obtain rfl : 𝔫.cubeTest.eMc = eMc := ((K'.eq_cubeTestParams_iff).1 hT).2.1
  have Hc := H.chainHyp hK hVn
  have hmin := hO.minimiserSetting.isMinimalOrbit
  have h𝔱 := hO.usesMeanTransports.transport_eq
  have hBε : 0 ≤ K'.B₃ * ε₁ := mul_nonneg K'.B₃_nonneg Hc.ε₁_pos.le
  have hB₃ε : K'.B₃ * ε₁ ≤ min c₁ c₂ := (mul_le_mul_of_nonneg_left
    (Hc.ε₁_le_a₁v.trans_eq Hinv.isOfMinimiser.a₁v_eq) K'.B₃_nonneg).trans
      (hN.B₃_mul_a₁v_le.trans (min_le_left _ _))
  have hε : 2 * ((C.L : ℝ) ^ 2 * (K'.B₃ * ε₁)) ≤ ε' := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hBε).trans hAε
  have hε₁ : ε₁ ≤ ε' := (le_mul_of_one_le_left Hc.ε₁_pos.le K'.one_le_B₃).trans
    ((le_mul_of_one_le_left hBε (le_max_left _ _)).trans hAε)
  -- `U` is a continuation of the new background of the data in the gauge of the boxes
  have hU' := hU.trans H.chainNewMember_gauge.symm
  have havg := Havg rfl h𝔫 Hc hmin (hB₃ε.trans (min_le_left _ _)) hU'
    (Y := ℓ.bodyDomain X 2) isUnion_bodyDomain
  have hnew := Hnew rfl h𝔫 Hc hmin (hB₃ε.trans (min_le_right _ _)) hU' hX
  have hVt := fun b ↦ H.newField_eq_field (b := b) hVn hX
  -- the centres
  have hfull := Hc.isRegularCentre_averages hmin hN.hasSupportMovedMinimiser h𝔱 hε
    (hε'.trans_eq Hinv.isOfMinimiser.a₁v_eq.symm) hU' (Y := ℓ.bodyDomain X 2) isUnion_bodyDomain
  have hfree := hN.hasSupportMovedMinimiser.isRegularCentre_freeMinimiser hmin rfl hT
    Hinv.isOfMinimiser.L_mul_R₂_mul_M₁_le hO.minimiserSetting.eMc_le_eM₂ (hn := ℓ.ord_le)
    (CubeGrid.isUnion_unionSites X) (Hc.ε₁_pos.le.trans hε₁) hε'
    fun p hp ↦ (Hc.plaqSmallOn_newField hX p hp).trans hε₁
  obtain ⟨ZX, Z, hZ, hchain⟩ := Hreal hVn (hρ.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams)
    (hρ.bodyDomain_subset_chainNewSupport hX le_rfl) hU (F := V) fun _ _ _ _ _ _ _ ↦ rfl
  have H𝒵 : IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε'
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (ρ.boxesBackground 𝔫 R s P Vt) Vn U X ⟨Z, ZX, z, _, _⟩ :=
    ⟨hZ, rfl, rfl, hfull, by rw [h𝔱], hfree⟩
  refine ⟨_, H𝒵, fun {f A} hf hA ↦ ?_⟩
  -- the arguments with the forms of `A` and the data of the label
  let A' : ℓ.ChainArguments N := { A with
    labelData := fun X' ↦ if h : X' ∈ ρ.treated then (hρ X' h).pairLabelData hL 𝔫 (ZX X')
      (ZX X').data.toComplex (ZX X').coord.toForms 0 else 1 }
  have hA' : ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd Kc ε₁ α₁
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (ρ.boxesBackground 𝔫 R s P Vt) Vn U A' :=
    ⟨hA.config_eq, hA.boxField_eq, hA.cutReference_eq, hA.form₃_eq, hA.form₂_eq, hA.form₁_eq⟩
  have hlabel : A'.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated (ℓ.bodyDomain X 0))
      (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1) hL 𝔫 ZX (fun X ↦ (ZX X).data.toComplex)
        (fun X ↦ (ZX X).coord.toForms) := fun X' hX' ↦ dite_eq_left (mem_componentsIn.1 hX').1
  have HB := H.isInGaugeOfBoxes.isBoxAt X hX
  -- the data of the label at the centre
  obtain ⟨hlast, hdata⟩ := Hlabel rfl h𝔫 H hmin (hN.B₃_mul_a₁v_le.trans (min_le_right _ _)) hK hVn
    hU hX
  have hdata := hdata (F := V) fun _ _ _ _ _ ↦ rfl
  have hcentre := hZ.isLabelDataCentre X
    (by rw [hρ.componentsIn_bodyDomain hX (Nat.zero_le 3)]; exact mem_singleton_self X)
  have hbody := H𝒵.bodyConfig_eq hX HB hnew hVt (fun b hb ↦ boxesBackground_of_mem hρ hX hb)
    ((H.isNewFieldAtBoxes Vn hVn).reference_eq X hX) hA' hlabel hf
  refine (and_iff_left_of_imp fun HW ↦ HW.wilsonPart_eq φ).2
    ⟨?_, H𝒵.fullConfig_eq havg, H𝒵.boxConfig_eq HB hnew hVt, H𝒵.freeConfig_eq hnew,
      fun _ ↦ H𝒵.labelConfig_eq hX (hN.isLabelPairConstant.pairLabelConfig_newBackground _ _
        hN.isStageFieldConstant hO hlast hdata hcentre (P.oldOrder_le n)) hf⟩
  rw [show A.form₁ = A'.form₁ from rfl, show A.form₂ = A'.form₂ from rfl,
    show A.form₃ = A'.form₃ from rfl, hbody]
  exact (hchain hA' hlabel).thirdConfig_eq.mono (subset_inter subset_rfl ((bodyDomain_mono
    (Nat.zero_le 3)).trans (hρ.bodyDomain_subset_chainNewSupport hX le_rfl)))

end RChoice

end CoreLean.WilsonLoop.Label
