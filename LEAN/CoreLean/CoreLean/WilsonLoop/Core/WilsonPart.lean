module

public import CoreLean.WilsonLoop.Core.BoxPairBackgroundNear
public import CoreLean.WilsonLoop.Core.ChainLocality
public import CoreLean.WilsonLoop.Core.ComponentBody
public import CoreLean.WilsonLoop.Core.GluedBoxes
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground

/-!
# The Wilson part of a component

The Wilson part `𝖶_X` of a treated component `X` of a term (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:wilson-part`) is a function of a pair with the
configuration `𝐔`, of the fields of the term in `X` and of the forms of the chain.  It is the sum of
four actions: that of the third configuration `c₁` of the chain on the body of `X`
(`Core/ComponentBody.lean`), with the coupling function of the label; that of the minimiser
`c₃^full` for all the averages of `𝐔`; and those of the two configurations `U^r_0[𝐔]` and
`U_{n,X}(M^n(𝐔))` of the box, with the weight `ζ_X`.  This file defines it and proves the first
statement of `lem:wilson-part`, at given forms.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.centredMinimiser`: the minimiser in the axial gauge about a centre
  for data given on a support.
* `CoreLean.WilsonLoop.Label.ComponentFields`: the fields of a term in a component.
* `CoreLean.WilsonLoop.Label.BodyCentre`: the centres of all the configurations of the body.
* `CoreLean.WilsonLoop.Label.AreSmallOld.pairArguments`: the arguments of the chain at a
  configuration `𝐔`, the fields of the term, and three forms.
* `CoreLean.WilsonLoop.Label.AreSmallOld.bodyConfig`, `.fullConfig`, `Label.BodyCentre.freeConfig`,
  `.boxConfig`: the configurations `c₁`, `c₃^full`, `U_{n,X}(M^n(𝐔))` and `U^r_0[𝐔]`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.wilsonPart`: the Wilson part.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.wilsonPart_congr`: the Wilson part reads the configuration
  on `𝖻_X^{∼2}`, the three forms on `𝖻_X`, `𝖻_X^∼` and `𝖻_X^{∼2}`, and the fields of the term in
  `X`.

## Implementation notes

* **The forms and the parameters.**  In the Core the three forms are the fields `𝐇_i(s_i)` of the
  chain with parameters at the pair (`def:chain-fields`), and the Wilson part is a function of the
  pair, the fields and the parameters `s`.  Here the forms are arguments.  The two statements of
  `lem:wilson-part` are tentative in the source: exactness holds at the fields of `prop:chain-real`,
  locality at truncated parameters, and the two are not the same parameters.  So
  `AreSmallOld.wilsonPart_congr` states the locality at given forms.  The Wilson part with the
  fields of the chain, and its dependence on the pair on `𝖻_X^{∼3}` through them, are in
  `Core/WilsonPartFields.lean` and `Core/WilsonPartLocality.lean`.
* **The values off the conditions.**  All the configurations are total functions.  They are those of
  the text where the data lie in the polydiscs of the centres
  (`DomainSeq.IsComplexAxialMinimiserDefined`) and on the bonds of the supports; the definition asks
  neither this nor that the centres are regular.
* **The fields of the term.**  `ComponentFields` holds functions on all the bonds.  Only their
  values on the bonds named there enter (`IsSmallOld.FieldsAgree`): the coordinates are cut to
  `D*_j` (`ComponentFields.starForms`), and the data of the last stage read the others there only.

## References

* Core `def:wilson-part`, `lem:wilson-part`, `def:chain-pair`, `def:label-data`, `def:box-pair`,
  `eq:box-weight`, `eq:box-denominator`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The minimiser in the axial gauge about a centre -/

section CentredMinimiser

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (hG : G.LieInput) (Y' : Finset (Site S.size)) (Z : MinimiserCentre G S)

/-- **The minimiser in the axial gauge `U^{ax}_{Y'}(𝖣)` about a centre** (Core,
`def:chain-pair`(ii), `eq:localised-minimiser`): the data `𝖣` are read on the bonds with both ends
in `Y'`, and elsewhere they are the regular data of the centre.  The configuration of a link of the
chain is that of the data of the link (`linkMinimiser_eq_centredMinimiser`). -/
def DomainSeq.centredMinimiser (V : ComplexData N S) : Config N S.size :=
  D.complexAxialMinimiser hG Y' Z.data Z.field Z.radius Z.bound
    ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') V Z.data.toComplex).toLayer D)

variable {D hG Y' Z}

theorem DomainSeq.linkMinimiser_eq_centredMinimiser {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R']
    {D₀ : DomainSeq S e' he' R'} {V : ComplexData N S} {H : Form1 N S.size} {U : Config N S.size} :
    D₀.linkMinimiser D hG Y' Z V H U = D.centredMinimiser hG Y' Z (D₀.linkData V H U) :=
  rfl

/-- **The minimiser about a centre reads its data on the bonds of the layers with both ends in the
support** (Core, `def:chain-pair`(ii)). -/
theorem DomainSeq.centredMinimiser_congr {V V' : ComplexData N S}
    (h : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → V i b.1 b.2 = V' i b.1 b.2) :
    D.centredMinimiser hG Y' Z V = D.centredMinimiser hG Y' Z V' :=
  (linkMinimiser_eq_of_eqOn (D := D) (V := V) (H := 0) (U := 1) fun _ hi _ hb _ ↦
    linkData_of_mem hi hb).symm.trans (linkMinimiser_eq_of_eqOn fun i hi b hb hbY ↦
      (linkData_of_mem hi hb).trans (h i hi b hb hbY))

end CentredMinimiser

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-! ### The fields of the term and the centre -/

/-- **The fields of the term in one component `X`** (Core, `def:chain-pair`, `def:label-data`): the
field `F` of the label, the field `B'` of the box and the coordinates `g_jB_j` of the stages. -/
structure ComponentFields (C : CubeSystem) (n : ℕ) (P : OperationParams) (G : GaugeGroup N) where
  /-- The field `F` of the label, read on the bonds of the layers of the label with an end in
  `W_h^{∼1}`. -/
  old : Data G C.toScales
  /-- The field `B'` of the box, read on `𝐁_0`. -/
  box : ∀ i, Fin 4 × Site (C.cellNum i) → Mat
  /-- The coordinates `g_jB_j`, `j = h + m`, read on `D*_j`. -/
  coord : StageForms N C n P

/-- **The coordinates as forms, zero off `D*_j`** (Core, `def:label-data`). -/
def ComponentFields.starForms {P : OperationParams} {G : GaugeGroup N}
    (f : ComponentFields C n P G) (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    StageForms N C n P := fun m hm μ y ↦
  ((ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds : Set _).indicator
    (fun b ↦ f.coord m hm b.1 b.2) (μ, y)

/-- **The centres of the configurations of the body** (Core, `def:chain-pair`(ii), the last
sentence): those of the links of the chain, of the stages of the data of the label, of the boxes,
and of the two minimisers of `def:wilson-part`.  They are unconstrained, as `MinimiserCentre` is. -/
structure BodyCentre (ℓ : Label C n) (P : OperationParams) (G : GaugeGroup N) (hG : G.LieInput)
    where
  /-- The centre of the chain. -/
  chain : ℓ.ChainCentre G
  /-- The centres of the data of the label in the components. -/
  label : ∀ X, ℓ.RealCentre P X hG
  /-- The centres of the boxes. -/
  box : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G
  /-- The centre of `c₃^full`. -/
  full : MinimiserCentre G C.toScales
  /-- The centre of `U_{n,X}(M^n(𝐔))`. -/
  free : MinimiserCentre G C.toScales

variable {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {G : GaugeGroup N}

/-- The centre of the chain with the field `F` of the label of the fields `f` of a component. -/
def BodyCentre.chainAt {P : OperationParams} {hG : G.LieInput} (𝒵 : ℓ.BodyCentre P G hG)
    (f : ComponentFields C n P G) : ℓ.ChainCentre G :=
  { 𝒵.chain with oldField := f.old }

variable [CompactSpace G.carrier] [NeZero N]

/-! ### The configurations and the Wilson part -/

section Configurations

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (φ : ℕ → Site C.size → ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)

open Classical in
/-- **The arguments of the chain at a configuration `𝐔`, the fields `f` of the term, and three
forms** (Core, `def:chain-pair`(i), `def:label-data`): `V^r_Λ[𝐔]` and `V_0[𝐔]` in the box of each
component, and the data `𝖵^{(0)}_X[𝐔]` of the label in each component.  Off the boxes and for sets
which are not components the values have no meaning, and the chain does not read them. -/
def AreSmallOld.pairArguments (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) : ℓ.ChainArguments N where
  config := U
  boxField := ℓ.glueBoxes P 𝒳
    (fun X ↦ ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
      (C.complexAverages U n)
  cutReference := ComplexData.ofLayer n (ℓ.glueBoxes P 𝒳
    (fun X ↦ ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n) n)
      (C.complexAverages U n))
  labelData X := if hX : X ∈ 𝒳 then
    (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
      (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
        (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 else 1
  form₁ := H₁
  form₂ := H₂
  form₃ := H₃

/-- **The third configuration `c₁` of the chain of the body** (Core, `def:wilson-part`,
`def:chain-pair`(v)), on the domains `𝖻_X`, `𝖻_X^∼` and `𝖻_X^{∼2}`. -/
def AreSmallOld.bodyConfig (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) : Config N C.size :=
  h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 0) (ℓ.bodyDomain X 1)
    (ℓ.bodyDomain X 2) (𝒵.chainAt (f X)) (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃)

/-- **The configuration `c₃^full`** (Core, `def:wilson-part`): the minimiser in the axial gauge of
the new sequence localised to `𝖻_X^{∼2}`, for the averages of `𝐔` on all the bonds of its layers. -/
def AreSmallOld.fullConfig (U : Config N C.size) : Config N C.size :=
  (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).centredMinimiser 𝔫.cubeTest.hG
    (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝒵.full (C.complexAverages U)

/-- **The configuration `U_{n,X}(M^n(𝐔))`** (Core, `def:wilson-part`, `eq:box-weight`): the
minimiser with free data on `X`, at the averages of the order `n` of `𝐔`. -/
def BodyCentre.freeConfig (U : Config N C.size) : Config N C.size :=
  (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).centredMinimiser
    𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites X) 𝒵.free
      (C.complexStraightData n ℓ.ord_le (C.complexAverages U n))

/-- **The configuration `U^r_0[𝐔]` of the box of `X`** (Core, `def:wilson-part`,
`def:box-pair`(ii), `eq:box-denominator`). -/
def BodyCentre.boxConfig (U : Config N C.size) : Config N C.size :=
  𝔫.cubeTest.boxPairConfig 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (𝒵.box X)
      (C.complexAverages U n)

/-- **The Wilson part `𝖶_X` of a component** (Core, `def:wilson-part`), at a configuration `𝐔`, the
fields `f` of the term and three forms, for the cutoffs `φ` of the coupling function `g''_n(·)` of
the label (`invCouplingSq`):
`-A(g''_n(·)⁻²χ_𝖻, c₁) + g_n⁻² A(χ_𝖻, c₃^full) + g_n⁻² A(ζ_X, U^r_0[𝐔]) - g_n⁻² A(ζ_X, U_{n,X})`,
`χ_𝖻` the indicator of the plaquettes based in the inner part of `X`.  It has the meaning of the
text where the four configurations have it (see the module docstring).

It depends on the centre `𝒵`.  The Core fixes the centres (`def:chain-pair`, the last paragraph):
the regular data of each minimiser is that of the same configuration at the real part `(U, J(U))` of
the pair, at `𝐇₁ = 𝐇₂ = 𝐇₃ = 0` and the same fields of the term.  Here `𝒵` is any centre; that the
value is the same for two centres whose polydiscs contain the data is not proved. -/
def AreSmallOld.wilsonPart (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) : ℂ :=
  -weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator (invCouplingSq 𝔫.g φ n))
      (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) +
    ((𝔫.g n ^ 2)⁻¹ : ℝ) * weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator 1)
      (h𝒳.fullConfig hL 𝔫 X 𝒵 U) +
    ((𝔫.g n ^ 2)⁻¹ : ℝ) * plaquetteAction (ℓ.boxActionWeight X) (𝒵.boxConfig 𝔫 R s X U) -
    ((𝔫.g n ^ 2)⁻¹ : ℝ) * plaquetteAction (ℓ.boxActionWeight X) (𝒵.freeConfig 𝔫 X U)

end Configurations

/-! ### What the Wilson part reads -/

/-- **The fields of the term in `X` agree where they are given** (Core, `def:chain-pair`,
`def:label-data`). -/
structure IsSmallOld.FieldsAgree {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (f f' : ComponentFields C n P.toOperationParams G) : Prop where
  /-- `F` agrees on the bonds of the layers of the label with an end in `W_h^{∼1}`. -/
  old : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → f.old i b.1 b.2 = f'.old i b.1 b.2
  /-- `B'` agrees on `𝐁_0`. -/
  box : ∀ i hi, ∀ b ∈ hX.boxBonds hL i hi, f.box i b = f'.box i b
  /-- `g_jB_j` agrees on `D*_j`. -/
  coord : ∀ m hm, ∀ b ∈ (ℓ.stageCoordinateSets P.toOperationParams X
    (P.oldOrder n + m) hm).starBonds, f.coord m hm b.1 b.2 = f'.coord m hm b.1 b.2

section Congr

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {φ : ℕ → Site C.size → ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {U U' : Config N C.size}
  {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size}
  {f f' : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}

variable (ℓ P) in
omit [CompactSpace G.carrier] [NeZero N] in
/-- The averages of the order `n` on the bonds in `X` with no end in `Λ_X`, for configurations which
agree in `X`. -/
theorem complexAverages_eq_of_mem_outerBonds
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') :
    ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
      C.complexAverages U n b.1 b.2 = C.complexAverages U' n b.1 b.2 := fun _ hb ↦
  Scales.complexAverages_congr (isUnion_cells_unionSites ℓ X) hU le_rfl
    (Scales.mem_outerBonds.1 hb).1

/-- **A bond of the boxes with both ends in a domain of the body of `X` is one of the box of `X`**
(Core, `def:wilson-part`): no other component meets the domain. -/
theorem AreSmallOld.mem_treatedBoxBonds_of_mem_bodyDomain (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hX : X ∈ 𝒳) {k : ℕ} (hk : k ≤ 3) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k))
    (hbΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    b ∈ ℓ.treatedBoxBonds P X := by
  obtain ⟨X', hX', hbX'⟩ := exists_mem_treatedBoxBonds hbΛ
  rcases eq_or_ne X' X with rfl | hne
  · exact hbX'
  · exact (disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain (h𝒳 X' hX').mem_largeComponents hne hk)
      (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1
        ((h𝒳 X' hX').treatedBoxBonds_subset_bondsWithin hbX')).1).elim

/-- **The data `𝖵^{(0)}_X[𝐔]` of the label read the configuration in `X` and the fields of the term
in `X`** (Core, `def:label-data`). -/
theorem AreSmallOld.labelData_pairArguments_congr (hX : X ∈ 𝒳)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U')
    (hf : (h𝒳 X hX).FieldsAgree hL (f X) (f' X)) :
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X =
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 U' f' H₁' H₂' H₃').labelData X := by
  have hout := complexAverages_eq_of_mem_outerBonds ℓ P hU
  have hcoord : (f X).starForms ℓ X = (f' X).starForms ℓ X := by
    funext m hm μ y
    exact congrFun (Set.indicator_congr (hf.coord m hm)) (μ, y)
  simp only [pairArguments, dite_eq_left hX, hcoord]
  exact congrArg (fun W ↦ (h𝒳 X hX).pairLabelData hL 𝔫 _ W _ 0)
    ((h𝒳 X hX).lastStageData_congr hL 𝔫 hout (fun i hi b hb ↦
      CubeTestParams.boxPairReference_apply_congr (isUnion_cells_unionSites ℓ X) hout
        ((h𝒳 X hX).le_and_mem_bondsWithin_of_mem hL (R := R X) (.inr hb)).2) hf.box
      fun i hi b hb hbW ↦ congrArg Subtype.val (hf.old i hi b hb hbW))

/-- **The fields of the boxes at a pair read the configuration in the component** (Core,
`def:box-pair`(i)). -/
theorem AreSmallOld.boxField_pairArguments_congr (hX : X ∈ 𝒳)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.treatedBoxBonds P X) :
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).boxField b.1 b.2 =
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 U' f' H₁' H₂' H₃').boxField b.1 b.2 := by
  simp only [pairArguments]
  rw [h𝒳.glueBoxes_of_mem hX hb, h𝒳.glueBoxes_of_mem hX hb]
  exact CubeTestParams.boxPairBackground_apply_congr (complexAverages_eq_of_mem_outerBonds ℓ P hU)
    ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hb)

/-- **The reference data of the boxes at a pair read the configuration in the component** (Core,
`def:box-pair`(iii)). -/
theorem AreSmallOld.cutReference_pairArguments_congr (hX : X ∈ 𝒳)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.treatedBoxBonds P X) :
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).cutReference n b.1 b.2 =
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 U' f' H₁' H₂' H₃').cutReference n b.1 b.2 := by
  simp only [pairArguments, ComplexData.ofLayer, Pi.mulSingle_eq_same]
  rw [h𝒳.glueBoxes_of_mem hX hb, h𝒳.glueBoxes_of_mem hX hb]
  exact CubeTestParams.boxPairReference_apply_congr (isUnion_cells_unionSites ℓ X)
    (complexAverages_eq_of_mem_outerBonds ℓ P hU)
      ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hb)

/-- **The configuration `c₃` of the chain of the body reads the pair and the form `𝐇₃` on
`𝖻_X^{∼2}`** (Core, `lem:wilson-part`, the first statement). -/
theorem AreSmallOld.firstConfig_pairArguments_congr {Z : ℓ.ChainCentre G} (hX : X ∈ 𝒳)
    (hU : EqOnBondsIn (ℓ.bodyDomain X 2) U U')
    (h₃ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2), H₃ b.1 b.2 = H₃' b.1 b.2) :
    h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 2) Z
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) =
      h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 2) Z
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U' f' H₁' H₂' H₃') :=
  firstConfig_congr isUnion_cells_bodyDomain hU (fun _ hb hbΛ ↦
    boxField_pairArguments_congr hX (hU.mono unionSites_subset_bodyDomain)
      (h𝒳.mem_treatedBoxBonds_of_mem_bodyDomain hX (by norm_num) hb hbΛ)) h₃

/-- The first configuration does not read the field `F` of the label: at the centre of the chain
with the field of the component it is that at the centre of the chain (Core, `def:chain-pair`(iii);
the field `F` enters the second link only). -/
theorem AreSmallOld.firstConfig_chainAt (𝔟 : BoundaryParams C G) {Wp Y₃ : Finset (Site C.size)}
    {hG : G.LieInput} (𝒵 : ℓ.BodyCentre P.toOperationParams G hG)
    (f : ComponentFields C n P.toOperationParams G) (A : ℓ.ChainArguments N) :
    h𝒳.firstConfig 𝔟 hL Wp Y₃ (𝒵.chainAt f) A = h𝒳.firstConfig 𝔟 hL Wp Y₃ 𝒵.chain A :=
  rfl

/-- **The configuration `c₂` of the chain of the body reads the pair on `𝖻_X^{∼2}`, the form `𝐇₃` on
`𝖻_X^{∼2}` and `𝐇₂` on `𝖻_X^∼`** (Core, `lem:wilson-part`, the first statement). -/
theorem AreSmallOld.secondConfig_pairArguments_congr {Z : ℓ.ChainCentre G} (hX : X ∈ 𝒳)
    (hU : EqOnBondsIn (ℓ.bodyDomain X 2) U U')
    (h₂ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 1), H₂ b.1 b.2 = H₂' b.1 b.2)
    (h₃ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2), H₃ b.1 b.2 = H₃' b.1 b.2) :
    h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) Z
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) =
      h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) Z
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U' f' H₁' H₂' H₃') :=
  secondConfig_congr isUnion_cells_bodyDomain (firstConfig_pairArguments_congr hX hU h₃)
    (hU.mono (bodyDomain_mono one_le_two)) (fun _ hb hbΛ ↦
      cutReference_pairArguments_congr hX (hU.mono unionSites_subset_bodyDomain)
        (h𝒳.mem_treatedBoxBonds_of_mem_bodyDomain hX (by norm_num) hb hbΛ)) h₂

/-- **The configuration `c₁` of the body reads the pair on `𝖻_X^{∼2}`, the forms on the domains, and
the fields of the term in `X`** (Core, `lem:wilson-part`, the first statement): `X` is the only
component in the domains. -/
theorem AreSmallOld.bodyConfig_congr (hX : X ∈ 𝒳) (hU : EqOnBondsIn (ℓ.bodyDomain X 2) U U')
    (hf : (h𝒳 X hX).FieldsAgree hL (f X) (f' X))
    (h₁ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 0), H₁ b.1 b.2 = H₁' b.1 b.2)
    (h₂ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 1), H₂ b.1 b.2 = H₂' b.1 b.2)
    (h₃ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2), H₃ b.1 b.2 = H₃' b.1 b.2) :
    h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃ = h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U' f' H₁' H₂' H₃' := by
  have hUX : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U' :=
    hU.mono unionSites_subset_bodyDomain
  have hF : ∀ A : ℓ.ChainArguments N,
      h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 0) (ℓ.bodyDomain X 1)
        (ℓ.bodyDomain X 2) (𝒵.chainAt (f X)) A =
      h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 0) (ℓ.bodyDomain X 1)
        (ℓ.bodyDomain X 2) (𝒵.chainAt (f' X)) A := fun A ↦
    thirdConfig_congr_oldField fun i hi b hb hbW ↦ hf.old i hi b hb (by
      rwa [h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3), chainNbhd, singleton_biUnion] at hbW)
  rw [bodyConfig, bodyConfig, hF]
  refine thirdConfig_congr isUnion_cells_bodyDomain (secondConfig_pairArguments_congr hX hU h₂ h₃)
    (hU.mono (bodyDomain_mono (Nat.zero_le 2))) (fun X' hX' ↦ ?_) h₁
  rw [h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3), mem_singleton] at hX'
  subst hX'
  exact h𝒳.labelData_pairArguments_congr hX hUX hf

omit [CompactSpace G.carrier] in
/-- **The configuration `c₃^full` reads the pair on `𝖻_X^{∼2}`** (Core, `lem:wilson-part`). -/
theorem AreSmallOld.fullConfig_congr (hU : EqOnBondsIn (ℓ.bodyDomain X 2) U U') :
    h𝒳.fullConfig hL 𝔫 X 𝒵 U = h𝒳.fullConfig hL 𝔫 X 𝒵 U' :=
  DomainSeq.centredMinimiser_congr fun _ _ _ hb hbY ↦
    Scales.complexAverages_congr isUnion_cells_bodyDomain hU
      (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb)
      (Scales.bondsWithin_mono inter_subset_left hbY)

omit [CompactSpace G.carrier] in
/-- **The configurations of the box read the pair in `X`** (Core, `lem:wilson-part`: they "read the
averages on the bonds of `X`"). -/
theorem BodyCentre.freeConfig_congr (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') :
    𝒵.freeConfig 𝔫 X U = 𝒵.freeConfig 𝔫 X U' :=
  have hX := isUnion_cells_unionSites ℓ X
  DomainSeq.centredMinimiser_congr fun _ _ _ hb hbX ↦ Scales.complexStraightData_congr hX
    (fun _ hc ↦ Scales.complexAverages_congr hX hU le_rfl hc)
      (CubeTestParams.le_of_mem_layerBonds_freeSeq hb) hbX

@[inherit_doc BodyCentre.freeConfig_congr]
theorem BodyCentre.boxConfig_congr (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') :
    𝒵.boxConfig 𝔫 R s X U = 𝒵.boxConfig 𝔫 R s X U' :=
  CubeTestParams.boxPairConfig_congr (isUnion_cells_unionSites ℓ X)
    (complexAverages_eq_of_mem_outerBonds ℓ P hU)

/-- **The Wilson part reads the pair on `𝖻_X^{∼2}`, the forms on the domains, and the fields of the
term in `X`** (Core, `lem:wilson-part`, the first statement), at given forms: the configuration `𝐔`
on `𝖻_X^{∼2}`, the form `𝐇₁` on `𝖻_X`, `𝐇₂` on `𝖻_X^∼`, and `𝐇₃` on `𝖻_X^{∼2}`.  In the Core the
forms are functions of the pair on `𝖻_X^{∼3}` (`AreSmallOld.wilsonPartOf_congr`). -/
theorem AreSmallOld.wilsonPart_congr (hX : X ∈ 𝒳) (hU : EqOnBondsIn (ℓ.bodyDomain X 2) U U')
    (hf : (h𝒳 X hX).FieldsAgree hL (f X) (f' X))
    (h₁ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 0), H₁ b.1 b.2 = H₁' b.1 b.2)
    (h₂ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 1), H₂ b.1 b.2 = H₂' b.1 b.2)
    (h₃ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2), H₃ b.1 b.2 = H₃' b.1 b.2) :
    h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃ =
      h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 U' f' H₁' H₂' H₃' := by
  have hUX : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U' :=
    hU.mono unionSites_subset_bodyDomain
  rw [wilsonPart, wilsonPart, h𝒳.bodyConfig_congr hX hU hf h₁ h₂ h₃, h𝒳.fullConfig_congr hU,
    BodyCentre.boxConfig_congr hUX, BodyCentre.freeConfig_congr hUX]

end Congr

end Label

end CoreLean.WilsonLoop
