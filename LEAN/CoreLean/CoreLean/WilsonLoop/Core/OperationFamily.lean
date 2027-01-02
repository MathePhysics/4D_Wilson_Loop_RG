module

public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.AverageRadius
public import CoreLean.WilsonLoop.Core.BaseStepGauge
public import CoreLean.WilsonLoop.Core.FrameMinimiser
public import CoreLean.WilsonLoop.Core.LayerCurrents
public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.LocalTermsTheorem
public import CoreLean.WilsonLoop.Core.PointFamily
public import CoreLean.WilsonLoop.Core.SecondLinkRadius
public import CoreLean.WilsonLoop.Core.SmallSystems
public import CoreLean.WilsonLoop.Core.StepRadiiOf

/-!
# The points of the chain of an operation

Core, `prop:chain-membership`(iii), `prop:membership-operation`: the hypotheses which the statements on the third configuration of an operation have in common.

* `OperationBase`, `OperationConstants`: the constants chosen before the couplings.
* `OperationFamily`: an operation of the order `n`, the points of its chain over a family of pairs, a stage, and parameters in the polydisc.
* `ForSmallOperations`: a property which holds for all such families, if the couplings are small. `ForSmallOperations.and` and `ForSmallOperations.mono` combine such properties.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp

variable {N : ℕ} [NeZero N]

/-- **The numbers of the minimiser and of the background field**, which are fixed with `L` and `G` (Core, `def:admissible`, `thm:background-field`). The block size `M_c` and the number `ε` of the bases are chosen after them. -/
structure OperationBase (G : GaugeGroup N) [CompactSpace G.carrier] where
  L : ℕ
  hL : 28 ≤ L
  r : ℝ
  hr : G.IsLogRadius r
  hG : G.LieInput
  Kₘ : MinimiserConstants G r L
  hKₘ : Kₘ.IsMinimalOrbit hr hG
  Kd : BackgroundFieldNumbers
  moved : HasSupportMovedMinimiser Kₘ hr hG Kd
  ha₀ : Kₘ.a₀v ≤ flowGaugeRadius hr hG L
  ha₀' : Kₘ.a₀v ≤ averageRadius hr hG L
  ha₀'' : Kₘ.a₀v ≤ secondLinkRadius hr hG L
  /-- The number `C_R` of the reference fields (Core, `lem:local-reference`(i)), which does not depend on the block size `M_c`. -/
  CR : ℝ
  href : ∀ eMc : ℕ, L * (Kₘ.R₂ + 1) * Kₘ.M₁ ≤ L ^ eMc → ∃ cR : ℝ, Kₘ.IsLocalReferenceConstants hG eMc cR CR
  /-- The Hölder exponent `β_d` of the evaluation pairs. -/
  βd : ℝ
  hβd : 0 < βd ∧ βd < 1
  /-- The rate `δ` of the decay of the flow, which depends on `L` and `G` only (Core, `def:minimal-sequence`). -/
  rate : ℝ
  hrate : 0 < rate

/-- The other constants of an operation, chosen before the thresholds and the couplings: the block sizes, and the numbers of the bases, the walks, and the links. -/
structure OperationConstants (G : GaugeGroup N) [CompactSpace G.carrier] (B : OperationBase G) where
  /-- The block sizes `M_c = L^{eMc}` and `M = L^e`. -/
  eMc : ℕ
  e : ℕ
  /-- The numbers of the condition on a base. -/
  nb : BaseNumbers
  hKd : nb.Kd = B.Kd
  hϱ : nb.ϱ ≤ ((27 * B.L ^ eMc : ℕ) : ℝ)
  hε : 0 < nb.ε ∧ nb.Kd.Cd' * nb.ε ≤ B.Kₘ.a₁v
  hη : 0 < nb.η
  Wc : LocalisationWalkConstants B.L
  κ₁ : ℝ
  γw : ℝ
  CJ : ℝ
  Cα : ℝ
  Kreg : ℝ
  /-- The numbers of the free data in the boxes. -/
  c₉ : ℝ
  B₈ : ℝ
  /-- The bound of the first link and of the sources of the second link by `ρ₀(n)`, which depends on the block size. -/
  Cς : ℝ
  /-- The constant of the boundary fields (Core, `eq:boundary-field-condition`), chosen before the block size `M`. -/
  cb : ℝ
  hcb : 0 < cb
  hκ₁ : 1 ≤ κ₁
  hγw : 0 < γw
  hCJ : 1 ≤ CJ
  hCα : 1 ≤ Cα
  hKreg : 1 ≤ Kreg
  /-- Half of `Kreg` is a constant for the currents of the critical gauge fields, and `Kreg` bounds the currents at the bonds of the layer zero by the six plaquettes of a bond (Core, `def:evaluation-pairs`(i)). -/
  hcur : (∃ c₁ : ℝ, 0 < c₁ ∧ LayerCurrentHold (N := N) B.hG B.L c₁ (Kreg / 2)) ∧ 6 * (N : ℝ) ≤ Kreg
  /-- A lower bound of the number `ϖ` of the regularity radii, which is chosen before the couplings. -/
  ϖ₀ : ℝ
  hϖ₀ : 0 < ϖ₀
  hCς : 0 ≤ Cς
  hfree : B.Kₘ.IsFreeDataConstants B.hr B.hG eMc c₉ B₈
  /-- The bound of the number `M₀` of the cut-offs of the boxes, which is chosen after the block size and before the couplings. -/
  M₀ : ℝ
  hM₀ : 0 ≤ M₀
  /-- The bound of the ratio `C^α₁/C^α₀` of the thresholds, which is given before the block sizes. -/
  Cρ : ℝ
  ν : FlowNumbers
  m : SecondLinkNumbers
  /-- The numbers of the flow are those of the minimiser (Core, `lem:collar-flow`, `lem:chain-link`). -/
  hν : ν.a₀v = B.Kₘ.a₀v ∧ ν.a₁v = B.Kₘ.a₁v ∧ 0 ≤ ν.rate ∧ 0 ≤ ν.bound ∧ ν.βd = B.βd
  hνr : ν.rate = B.rate
  /-- The polydisc and the bound of the flow are those of the centres (Core, `lem:support-moved-minimiser`, `lem:collar-flow`). -/
  hνZ : 0 < ν.radius ∧ ν.radius ≤ nb.Kd.Cd * nb.ε ∧ ν.bound = nb.Kd.B₆
  hcol : B.Kₘ.IsCollarFlowConstants B.hr B.hG eMc ν m.ϑcol m.Cfl m.cg m.Cβ
  hlink : B.Kₘ.IsChainLinkConstants B.hr B.hG eMc ν m.ϑcol m.ϑf m.ϑ m.Cl
  hm : 0 ≤ m.cg ∧ 0 ≤ m.Cβ ν.βd ∧ 0 ≤ m.C₂₈
  hC₄₀ : 0 ≤ m.C₄₀

/-- **The numbers of the walks of the parameter fields fit** (Core, `def:block-size`, `prop:parameter-field`, `lem:argument-admissible`): the block size of the walks is above the cutoff `w₀`, the radius of the second entries is below the thresholds of the walks, and
the block size `M_c` is one for them. -/
structure OperationConstants.AreWalkNumbers {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} (K : OperationConstants G B) (w₀ : ℕ) : Prop where
  cutoff : w₀ ≤ K.Wc.w
  radius : K.γw ≤ K.Wc.γ₀ ∧ K.γw * Real.exp (112 * K.κ₁) ≤ K.Wc.c₁₂
  blockSize : (K.Wc.data 0).IsBlockSize 1 (B.L ^ K.eMc)

/-- The constants before the choice of `C₂₈`, `C₄₀`, and `C_ς`, which are chosen last, at least as large as a number which depends on the others (Core, `prop:second-configuration`). -/
def OperationConstants.sourceFree {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} (K : OperationConstants G B) : OperationConstants G B :=
  { K with
    Cς := 0
    hCς := le_rfl
    m := { K.m with C₂₈ := 0, C₄₀ := 0 }
    hcol := K.hcol
    hlink := K.hlink
    hm := ⟨K.hm.1, K.hm.2.1, le_rfl⟩
    hC₄₀ := le_rfl }

/-- The constants before the choice of the block size `M = L^e`, which is chosen so large that the boundary fields have the constant `cb` (Core, `eq:boundary-constants`). -/
def OperationConstants.sizeFree {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} (K : OperationConstants G B) : OperationConstants G B :=
  { K.sourceFree with
    e := 0
    M₀ := 0
    hM₀ := le_rfl }

/-- The constants before the choice of the constant `cb` of the boundary fields, which is chosen before the block size `M`. -/
def OperationConstants.boundaryFree {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} (K : OperationConstants G B) : OperationConstants G B :=
  { K.sizeFree with
    cb := 1
    hcb := one_pos }

/-- **A number which is chosen before the constant `cb` of the boundary fields**: it depends only on the constants which precede `cb` in the order of the choices, so that `cb` can be chosen small against it. -/
def OperationConstants.IsBoundaryFree {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} (κ : OperationConstants G B → ℝ) : Prop :=
  ∀ K : OperationConstants G B, κ K.boundaryFree = κ K

/-- **An operation of the order `n`** on a term of a fresh density, with the chain of its pieces and the numbers of the construction (Core, `def:r-operation`, `def:term-pieces`). -/
structure OperationSetting (G : GaugeGroup N) [CompactSpace G.carrier] {B : OperationBase G} (K : OperationConstants G B) (T : ThresholdData) (f c ϖ : ℝ) (a : StepNumbers) (C : CubeSystem) (n : ℕ) where
  hCL : C.L = B.L
  hCe : C.eM = K.e
  heMc : K.eMc ≤ C.eM₂
  Φ : StepFrame C G
  hΦ : Φ.HasClass
  hnum : StepPairNums Φ
  hs : Φ.s = a
  hρ : Φ.ρ = a.radii C.k f c (1 / 2) (1 / 8) K.CJ K.Cα ϖ K.Kreg
  hmin : Φ.c.HasMinimiser B.Kₘ K.eMc
  /-- The averages use the mean transports `m` (Core, `sec:fluctuation-field`), a condition of every step of the density. -/
  hmean : Φ.c.historyTests.UsesMeanTransports
  hnb : Φ.nb = K.nb
  moved : HasSupportMovedMinimiser Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.nb.Kd
  hβd : K.ν.βd = Φ.Q₀.βd
  /-- The radii of the rotations, of the boundary fields, and of the anchors (`StepFrame.IsFor`), with the one number `c`, which is chosen after the thresholds. -/
  hturn : ∀ i, Φ.c.rotationRadius i = a.turnRadius C.k c i ∧ Φ.c.boundaryFieldRadius i = a.bdFieldRadius C.k c i
  hanchor : ∀ i ≤ C.k, Φ.c.collection.ρ₂ i = c * (a.α₀ i / f)
  /-- The plaquettes of the critical gauge fields among the roots are at most the numbers of the regularity (Core, `def:evaluation-pairs`(i), `lem:regular-membership`). -/
  hαr : ∀ l ≤ C.k, Φ.αr l ≤ Φ.ρ.reg l
  hϖ : K.ϖ₀ ≤ ϖ
  /-- The bounds of the backgrounds of the terms in the layers are small against the numbers of the regularity (Core, `prop:history-regular`(ii), `eq:cascade-factor`). The factor `L²` is for the plaquettes which start in a layer and have a corner in the layer before it. -/
  hlay : ∀ l ≤ n, 64 * K.Kreg * (B.L : ℝ) ^ 2 * Φ.lay n l ≤ Φ.ρ.reg l
  /-- The data of the terms are regular with the constant of the new data of a step (Core, `prop:history-regular`(i)). -/
  hδd : ∀ j ≤ C.k, Φ.δd j ≤ Φ.c.historyTests.newDataConstant (max (a.ε j) (T.admissibleConstants.cascadeThreshold C.L a.ĝ j))
  /-- The thresholds and the softness of the tests are those of the system of parameters (`StepFrame.IsFor`). -/
  hε : ∀ j ≤ C.k, Φ.c.ε j = ENNReal.ofReal (a.ε j)
  hκs : 0 < Φ.c.κs ∧ Φ.c.κs ≤ 1 / 4
  op : ℕ → ROperationParams
  β : ℝ
  M₀ : ℝ
  hM₀ : 0 ≤ M₀ ∧ M₀ ≤ K.M₀
  aStar : ℝ
  hop : Φ.IsOperationNumbers op T β M₀ aStar
  /-- The term and the chain of the operation. -/
  hn : n ≤ Φ.D₀.toSeqDom.k
  t : FormedTerm C G n
  Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)
  Dc : DensityCouplings N C
  ht : Φ.IsStepTerm hn Rf Dc t.1
  /-- The data of the term are averages off the domains of the label, and its datum of the order `n` is the block field (`Run.hasAveragedData_after`). -/
  averaged : t.1.HasAveragedData Φ.c.hr
  ξ : t.1.label.RChoice
  /-- The relic regions of the label are isolated (Core, `def:treated-components`(v), for the labels of a sequence of densities). -/
  isolated : t.1.label.IsolatedRelics
  μs : LumpedNumbers
  A : t.1.label.TermPieceChain G (op n) ξ.treated
  one_le : 1 ≤ (op n).oldOrder n
  lt : (op n).oldOrder n < n
  h𝔫 : A.𝔫 = Φ.c.stageNumbers Φ.s.g
  hsize : A.size = μs.smallness ∧ A.size = K.c₉ * (C.M : ℝ)⁻¹ ^ 10
  hκ : A.κ = K.κ₁
  hE : A.E.IsSupplied K.Wc K.γw
  hY₁ : A.Y₁ = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le t.1.label.ord_le)).enlargeSites 1 ((C.pi n t.1.label.ord_le).unionSites (pieceBase (fun X : ξ.treated ↦ X.val) A.D))

/-- **The centre of a chain at its real background** (Core, the last sentence of `def:chain-pair`, `prop:chain-real`): the data of the three links are regular with the constant `ε`, and the centre of each link is the minimal configuration
of its data, with the radius `C_dε` and the bound `B₆`. -/
structure Label.TermPieceChain.IsRealCentre {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier] {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (A : TermPieceChain ℓ G P 𝒳) (Kd : BackgroundFieldNumbers) (ε : ℝ)
    (D : ℓ.ChainDomains) (Z : ℓ.ChainCentre G) : Prop where
  isChainCentre : A.h𝒳.IsChainCentre A.𝔫.toBoundaryParams A.hL ℓ.linkSupport D.Y₁ ((C.pi n ℓ.ord_le).unionSites D.Y₂) ((C.pi n ℓ.ord_le).unionSites D.Y₃) Z
  regular₃ : IsRegularData A.𝔫.cubeTest.hr (A.h𝒳.newSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (A.h𝒳.firstLink A.𝔫.toBoundaryParams A.hL Z).data ε
  centre₃ : (A.h𝒳.newSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).IsCentreAt A.𝔫.cubeTest.hr A.𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) A.𝔫.cubeTest.a₀v A.𝔫.cubeTest.a₁v Kd ε
    (A.h𝒳.firstLink A.𝔫.toBoundaryParams A.hL Z).data (A.h𝒳.firstLink A.𝔫.toBoundaryParams A.hL Z)
  regular₂ : IsRegularData A.𝔫.cubeTest.hr (A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (A.h𝒳.secondLink A.𝔫.toBoundaryParams A.hL Z).data ε
  centre₂ : (A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).IsCentreAt A.𝔫.cubeTest.hr A.𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) A.𝔫.cubeTest.a₀v A.𝔫.cubeTest.a₁v Kd ε
    (A.h𝒳.secondLink A.𝔫.toBoundaryParams A.hL Z).data (A.h𝒳.secondLink A.𝔫.toBoundaryParams A.hL Z)
  regular₁ : IsRegularData A.𝔫.cubeTest.hr (ℓ.labelSeqOn A.𝔫.toBoundaryParams D.Y₁) (D.Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 A.𝔫.toBoundaryParams D.Y₁ Z).data ε
  centre₁ : (ℓ.labelSeqOn A.𝔫.toBoundaryParams D.Y₁).IsCentreAt A.𝔫.cubeTest.hr A.𝔫.cubeTest.hG (D.Y₁ ∩ ℓ.linkSupport) A.𝔫.cubeTest.a₀v A.𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P.toOperationParams 𝒳 A.𝔫.toBoundaryParams D.Y₁ Z).data (ℓ.thirdLink P.toOperationParams 𝒳 A.𝔫.toBoundaryParams D.Y₁ Z)

/-- **The fields of a treated component at a point of the operation** (Core, `def:box-fluctuation`(iv), (v), `def:label-data`, `def:chain-pair`(i)): the fields are those of the new background, with the old data in the gauge `v` of the boxes, and the centres of
the stages of the component are those at the new background. Outside this gauge the field of the box is not small. -/
structure OperationSetting.IsComponentPoint {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n)
    {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) (x : S.t.1.Field) (V : GField G (C.cellNum n)) (v : Site C.size → G.carrier) (φ : ComponentFields C n (S.op n).toOperationParams G) : Prop where
  point : S.Φ.IsOperationPoint S.A.hL S.op S.μs S.t S.A.R S.ξ x V
  gauge : RChoice.IsGaugeOfBoxes (P := S.op n) (ρ := S.ξ) S.A.h𝒳 S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box (S.t.1.data x) (fun _ ↦ S.t.1.outerVariables x) v
  fields_eq : φ = (S.A.h𝒳 X hX).newBackgroundFields (P := S.op n) S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) ((S.t.1.data x).gauge v) (S.Φ.operationBackground S.A.hL S.t S.ξ x V)
  label : (S.A.h𝒳 X hX).IsLabelDataCentre (P := S.op n) S.A.hL S.A.𝔫 ((S.t.1.data x).gauge v) ((S.t.1.data x).gauge v) (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n)
    (S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n)) (S.A.centre.label X)
  labelRadius : (S.A.centre.label X).radius = K.nb.Kd.Cd * K.nb.ε ∧ (S.A.centre.label X).bound = K.nb.Kd.B₆
  labelData_eq : S.A.centre.chain.labelData X = (S.A.h𝒳 X hX).realLabelData S.A.hL S.A.𝔫 (S.A.centre.label X).data (S.A.centre.label X).coord 0

/-- **The fields of a treated component over a gauge field** (Core, `prop:membership-operation`, `def:chain-pair`(i), `def:label-data`): the fields `φ` of the component are real and small, with the averages `V₁` of the gauge field on the layer `n`, and the centre of the stages of the component is formed with them at `V₁`; the old fields are those of a field of the term.
The gauge field need not be the background of a point of the operation: the fields of the component are independent variables. -/
structure OperationSetting.IsComponentField {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n)
    {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) (φ : ComponentFields C n (S.op n).toOperationParams G) (ε : ℝ) (V₁ : GField G (C.cellNum n)) : Prop where
  isRealFields : (S.A.h𝒳 X hX).IsRealFields S.A.hL S.A.𝔫 ε V₁ φ.old φ.box (S.A.centre.label X).coord
  /-- The coordinates of the centre are those of the fields. -/
  starForms_eq : φ.starForms S.t.1.label X = (S.A.centre.label X).coord.toForms
  /-- The data of the centre are those of the last stage at the averages. -/
  data_eq : (S.A.centre.label X).data.toComplex = (S.A.h𝒳 X hX).lastStageDataAt (P := S.op n) S.A.hL S.A.𝔫 B.Kₘ B.Kd K.c₉ K.B₈ ε (S.A.R X) V₁ V₁.toConfig φ.box φ.old.toComplex
  isBackgroundCentre : (S.A.h𝒳 X hX).IsBackgroundCentre (P := (S.op n).toOperationParams) S.A.hL S.A.𝔫 (S.A.centre.label X)
  labelRadius : (S.A.centre.label X).radius = K.nb.Kd.Cd * K.nb.ε ∧ (S.A.centre.label X).bound = K.nb.Kd.B₆
  labelData_eq : S.A.centre.chain.labelData X = (S.A.h𝒳 X hX).realLabelData S.A.hL S.A.𝔫 (S.A.centre.label X).data (S.A.centre.label X).coord 0
  /-- The old fields are the data of a field of the term at which its test function does not vanish, in a gauge (Core, `lem:last-test-background`). -/
  old_eq : ∃ (x : S.t.1.Field) (w : Site C.size → G.carrier), x ∈ S.t.1.history ∧ S.t.1.testFunction S.Φ.c x ≠ 0 ∧ φ.old = (S.t.1.data x).gauge w
  /-- The old field of the layer `h` of the old region is close to `1` on the bonds of the box (Core, `def:box-fluctuation`, `lem:label-data-real`). -/
  old_le : ∀ (hh : (S.op n).oldOrder n ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL ((S.op n).oldOrder n) hh, ‖((φ.old ((S.op n).oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (K.Cς * S.Φ.ρ.ρ₀ n * (C.spacing ((S.op n).oldOrder n) / C.spacing n) + K.Cς * a.ε n)

/-- **The points of the chain of an operation of the order `n` over a family of pairs** (Core, `prop:chain-membership`(iii)), with a stage `D` and parameters `s` in the polydisc. -/
structure OperationFamily (G : GaugeGroup N) [CompactSpace G.carrier] {B : OperationBase G} (K : OperationConstants G B) (T : ThresholdData) (f c ϖ : ℝ) (a : StepNumbers) (C : CubeSystem) (n : ℕ) extends OperationSetting G K T f c ϖ a C n where
  /-- The points over the family of the argument, for the stages with the domain of the pair. -/
  𝒟 : Set t.1.label.ChainDomains
  Yp : Finset (C.pi n t.1.label.ord_le).Idx
  h𝒟 : ∀ D ∈ 𝒟, A.IsPieceStage D ∧ D.Y = Yp
  p : PairData Φ.D₀.toSeqDom N
  Pz : ℂ → PairData Φ.D₀.toSeqDom N
  Fz : ℂ → BaseForms N Φ.D₀.toSeqDom
  v : ℂ → A.TermPiecePoint
  t₀ : ℝ
  /-- The bound of the third field, of the data of the label, and of the field of the second link. It is of the order of `a_⋆`, while `t₀` is of the order of `ρ_{0,n}`. -/
  t₁ : ℝ
  τ₀ : ℝ
  e₃ : ℝ
  ς : ℝ
  ht₀ : 0 ≤ t₀
  ht₁ : t₀ ≤ t₁
  he₃ : 0 ≤ e₃ ∧ e₃ ≤ K.Cς * Φ.ρ.ρ₀ n
  hς : ς ≤ K.Cς * Φ.ρ.ρ₀ n
  hv : Φ.IsPointFamily A 𝒟 (Real.exp K.κ₁) K.ν K.m (flowGaugeRadius B.hr B.hG B.L) K.cb (fun j ↦ K.Cς * a.ε j) t₀ t₁ τ₀ e₃ ς p Pz Fz v
  hpj : p.j = n
  hpΩ : ∀ i, p.Ω i = C.toScales.toTorus ((A.h𝒳.chainNewSeq A.hL).Ω i)
  /-- The pair is a pair on `Y ∩ W` with the treated components in `Y` (Core, `def:label`), and it is continued by its gauge field. -/
  hpX : p.X = C.toScales.toTorus ((C.pi n t.1.label.ord_le).unionSites Yp ∩ (t.1.label.support ∪ t.1.label.treatedRegion ξ.treated))
  hpoff : ∀ z, ∀ b ∉ bondsIn ((C.pi n t.1.label.ord_le).unionSites Yp ∩ (t.1.label.support ∪ t.1.label.treatedRegion ξ.treated)), (v z).F.pairConfig b.1 b.2 = (A.centre.chainOf ξ.treated (v Complex.I).f).base.toConfig b.1 b.2
  hpU : p.U = (A.centre.chainOf ξ.treated (v Complex.I).f).base.toConfig.cast Φ.D₀.size_eq_N0
  /-- The real centre is the chain of an operation. -/
  hcentre : ∀ D ∈ 𝒟, A.IsRealCentre K.nb.Kd K.nb.ε D (A.centre.chainOf ξ.treated (v Complex.I).f) ∧
    ∀ X (hX : X ∈ ξ.treated), X ⊆ D.Y₂ → ∃ (ε : ℝ) (V₁ : GField G (C.cellNum n)), toOperationSetting.IsComponentField hX ((v Complex.I).f X) ε V₁
  /-- The stage and the parameters. -/
  D : t.1.label.ChainDomains
  hD : D ∈ 𝒟
  s : Fin 3 → (C.pi n t.1.label.ord_le).Idx → ℂ
  hs_mem : s ∈ ball (0 : Fin 3 → (C.pi n t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The order of the term. -/
abbrev OperationFamily.n {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (_ : OperationFamily G K T f c ϖ a C n) : ℕ := n

/-- **A property of the operations for small couplings**: first the block size `M_c` is large and the number `ε` of the bases is small, and the constant `cb` of the boundary fields is small against the constants which are chosen before it, then the bounds `f₀`, `c₀`, `ϑ₀` are chosen before the thresholds, and then the couplings are
small. The number `a_⋆` of the test of the half box is a constant below `ϑ₀`, chosen before the couplings (Core, `eq:a-star`). This is the order of the choices in `exists_localTerms`. -/
def ForSmallOperations (B : OperationBase G)
    (Q : ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}, OperationFamily G K T f c ϖ a C n → Prop) : Prop :=
  ∃ (m₀ : ℕ) (ε₀ : ℝ) (b₀ : OperationConstants G B → ℝ), 0 < ε₀ ∧ (∀ K, 0 < b₀ K) ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.cb ≤ b₀ K.boundaryFree →
    ∃ f₀ c₀ ϑ₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < ϑ₀ ∧ ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationFamily G K T f c ϖ a C n), S.t₁ ≤ ϑ₀ → S.τ₀ ≤ ϑ₀ → S.aStar ≤ ϑ₀ → Q S

variable {B : OperationBase G} {P Q : ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}, OperationFamily G K T f c ϖ a C n → Prop}

/-- Two properties hold together for small couplings. -/
theorem ForSmallOperations.and (h : ForSmallOperations B P) (h' : ForSmallOperations B Q) : ForSmallOperations B fun S ↦ P S ∧ Q S := by
  obtain ⟨m₁, ε₁, b₁, hε₁, hb₁, G₁⟩ := h
  obtain ⟨m₂, ε₂, b₂, hε₂, hb₂, G₂⟩ := h'
  refine ⟨max m₁ m₂, min ε₁ ε₂, fun K ↦ min (b₁ K) (b₂ K), lt_min hε₁ hε₂, fun K ↦ lt_min (hb₁ K) (hb₂ K), fun K hm hε hb ↦ ?_⟩
  obtain ⟨f₁, c₁, ϑ₁, hf₁, hc₁, hϑ₁, H₁⟩ := G₁ K ((le_max_left _ _).trans hm) (hε.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  obtain ⟨f₂, c₂, ϑ₂, -, hc₂, hϑ₂, H₂⟩ := G₂ K ((le_max_right _ _).trans hm) (hε.trans (min_le_right _ _)) (hb.trans (min_le_right _ _))
  refine ⟨max f₁ f₂, min c₁ c₂, min ϑ₁ ϑ₂, hf₁.trans (le_max_left _ _), lt_min hc₁ hc₂, lt_min hϑ₁ hϑ₂, fun T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ ↦ ?_⟩
  exact ((H₁ T f c ϖ ((le_max_left _ _).trans hf) hc (hc'.trans (min_le_left _ _)) hϖ h₁ h₂ h₃).and (H₂ T f c ϖ ((le_max_right _ _).trans hf) hc (hc'.trans (min_le_right _ _)) hϖ h₁ h₂ h₃)).mono
    fun _ _ H n S ht hτ ha ↦ ⟨H.1 n S (ht.trans (min_le_left _ _)) (hτ.trans (min_le_left _ _)) (ha.trans (min_le_left _ _)), H.2 n S (ht.trans (min_le_right _ _)) (hτ.trans (min_le_right _ _)) (ha.trans (min_le_right _ _))⟩

/-- A consequence of a property which holds for small couplings. -/
theorem ForSmallOperations.mono (h : ForSmallOperations B P)
    (hPQ : ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n), P S → Q S) : ForSmallOperations B Q := by
  obtain ⟨m₀, ε₀, b₀, hε₀, hb₀, H⟩ := h
  refine ⟨m₀, ε₀, b₀, hε₀, hb₀, fun K hm hε hb ↦ ?_⟩
  obtain ⟨f₀, c₀, ϑ₀, hf₀, hc₀, hϑ₀, H⟩ := H K hm hε hb
  exact ⟨f₀, c₀, ϑ₀, hf₀, hc₀, hϑ₀, fun T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ ↦ (H T f c ϖ hf hc hc' hϖ h₁ h₂ h₃).mono fun _ _ H n S ht hτ ha ↦ hPQ S (H n S ht hτ ha)⟩

end CoreLean.WilsonLoop

end
