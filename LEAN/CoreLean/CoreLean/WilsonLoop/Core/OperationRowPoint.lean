module

public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.WilsonPartReal
public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.OperationSources
public import CoreLean.WilsonLoop.Core.OuterOperationSetup

/-!
# The points at which the links of an operation are compared

Core, `prop:third-configuration`, `prop:chain-excess`: the comparison of the third with the second configuration holds at the members of the family and at the real centre, for the same reasons. A point has the values of the second link, and its facts are those which the comparison uses.

* `OperationFamily.PointValues`: the values of the second link at one point, with the arguments of the chain.
* `OperationFamily.SecondLink.IsPoint`: the facts on the link, on the data of the components, and on the third field near the boundary of `Y₁`.
* `OperationFamily.PointValues.HasSource`: the profile of the source of the second link.
* `OperationFamily.SecondLink.member`, `OperationFamily.SecondLink.centreValues`: the members and the real centre.
* `OperationFamily.HasCentreComponents`: the data of the components at the gauge field of the centre.
* `OperationFamily.SecondLink.isPoint_member`, `OperationFamily.forSmall_isPoint_centre`: the members and the real centre are points.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

/-- **The values of the second link at one point** (Core, `prop:second-configuration`), with the arguments of the chain. -/
structure PointValues (S : OperationFamily G K T f c ϖ a C n) where
  args : S.ℓ.ChainArguments N
  Bf : FlowBase N C.toScales
  𝔄 : Form1 N C.size
  y₃ : Form1 N C.size
  𝒜 : Form1 N C.size
  y₂ : Form1 N C.size
  J : LinkArgument N C.toScales
  E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales
  u₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  υ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : OperationFamily G K T f c ϖ a C n}

/-- The third configuration at the point. -/
abbrev PointValues.config₁ (V : S.PointValues) : Config N C.size := S.A.h𝒳.thirdConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.D.Y₁ S.Y₂ S.Y₃ S.centre V.args

/-- The second configuration at the point. -/
abbrev PointValues.config₂ (V : S.PointValues) : Config N C.size :=
  S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₂ S.Y₃ S.centre V.args

/-- The data of the last stage of a component at the point, with the reference field of the box at the averages of the configuration (Core, `def:label-data`). -/
abbrev PointValues.lastStage (V : S.PointValues) {X : Finset (C.pi n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) : ComplexData N C.toScales :=
  (S.A.h𝒳 X hX).lastStageData (P := S.ops) S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages V.args.config n)) ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex

/-- **The data of the components at the gauge field of the centre** (Core, `lem:label-data-background`, `prop:chain-real`): they have the bounds of the members, and the reference field of the cut is that of the boxes at the averages of this gauge field. -/
structure HasCentreComponents (S : OperationFamily G K T f c ϖ a C n) : Prop where
  component : ∀ X (hX : X ∈ S.ξ.treated), (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → S.A.IsComponentBounded hX K.nb.Kd K.nb.ε S.ς S.ς (fun j ↦ K.Cς * a.ε j) S.centre.base.toConfig ((S.v Complex.I).f X)
  cutReference : ∀ X ∈ S.ξ.treated, (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ b ∈ C.bondsMeeting n S.ℓ.ord_le (S.ℓ.treatedBox S.ops X),
    S.centre.cutReference.toComplex n b.1 b.2 = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages S.centre.base.toConfig n) n b.1 b.2
  /-- The data of the last stage at this gauge field are those of the centre of the component. -/
  data_eq : ∀ X (hX : X ∈ S.ξ.treated), (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → (S.A.h𝒳 X hX).lastStageData (P := S.ops) S.A.hL S.A.𝔫 (C.complexAverages S.centre.base.toConfig n)
    (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages S.centre.base.toConfig n)) ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex = (S.A.centre.label X).data.toComplex
  /-- At the points of the operation the averages of the new background are the data of the last stage on the bonds of a component with no end in its box (`forSmall_averages_operationBackground`). -/
  averages : ∀ (x : S.t.1.Field) (V : GField G (C.cellNum n)), S.Φ.IsOperationPoint S.A.hL S.op S.μs S.t S.A.R S.ξ x V →
    ∀ X ∈ S.ξ.treated, ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X),
      C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2 = (S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr (S.t.1.data x) (S.op n).depth n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- **The facts at a point which the comparison of the links uses** (Core, `prop:third-configuration`, `prop:chain-excess`). -/
structure SecondLink.IsPoint (L : S.SecondLink) (V : S.PointValues) : Prop where
  output : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς V.Bf V.𝔄
    V.args L.h₀ L.v₀ L.A₀ L.θ V.u₀ V.y₃ V.k₃ L.χ₂ V.J V.h V.𝒜 V.E V.υ V.y₂ V.g₂ V.k₂
  input : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς V.Bf V.𝔄 V.args V.y₃ V.k₃ V.J
  gauge_eq : V.k₂ = fun x ↦ V.h (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * V.υ (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (V.g₂ x)⁻¹
  profile : S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.centre S.Φ.ρ.ρ₀ K.cb V.𝔄 V.args V.J L.χ₂ V.𝒜
  frame : S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν S.D.Y₂ S.centre.base K.m.C₄₀ S.t₀ S.τ₀ S.ς L.v₀ L.A₀ V.Bf V.𝒜 V.E V.y₂ V.h
  /-- The transformation `h` is close to `1` away from the components. -/
  near_one : S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre K.m.Cfl K.m.Cl S.e₃ (2 * K.m.cg) V.𝔄 V.args.form₃ V.h
  /-- The pair is the move of the base. -/
  argument_eq : V.args.config = expMul (C.spacing 0 : ℂ) V.𝔄 V.J.config
  /-- The data of the components. -/
  component : ∀ X (hX : X ∈ S.ξ.treated), (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → S.A.IsComponentBounded hX K.nb.Kd K.nb.ε S.ς S.ς (fun j ↦ K.Cς * a.ε j) V.args.config ((S.v Complex.I).f X)
  cutReference : ∀ X ∈ S.ξ.treated, (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ b ∈ C.bondsMeeting n S.ℓ.ord_le (S.ℓ.treatedBox S.ops X),
    V.args.cutReference n b.1 b.2 = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages V.args.config n) n b.1 b.2
  /-- The data of the label in a component. -/
  labelData : ∀ X (hX : X ∈ S.ξ.treated), (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ →
    V.args.labelData X = (S.A.h𝒳 X hX).pairLabelData (P := S.ops) S.A.hL S.A.𝔫 (S.A.centre.label X) (V.lastStage hX) (((S.v Complex.I).f X).starForms S.ℓ X) 0

/-- **The source of the second link at the point has the profile of the layers** (Core, `lem:second-pair-frame`). -/
def PointValues.HasSource (V : S.PointValues) : Prop :=
  ∀ x, S.setting₂.linkSource K.ν.rate K.ν.βd S.realField V.𝒜 V.E x ≤ S.secondProfile x

/-- The values at the member `z`. -/
def SecondLink.member (L : S.SecondLink) (z : ℂ) : S.PointValues where
  args := S.args z
  Bf := L.Bf z
  𝔄 := L.𝔄 z
  y₃ := L.y₃ z
  𝒜 := L.𝒜 z
  y₂ := L.y₂ z
  J := L.J z
  E := L.E z
  u₀ := L.u₀ z
  k₃ := L.k₃ z
  h := L.h z
  υ := L.υ z
  g₂ := L.g₂ z
  k₂ := L.k₂ z

/-- The values at the real centre, whose arguments have vanishing fields (Core, `lem:third-exists`). -/
def SecondLink.centreValues (L : S.SecondLink) : S.PointValues where
  args := S.centre.arguments
  Bf := L.Bc
  𝔄 := 0
  y₃ := L.yc₃
  𝒜 := L.𝒜c
  y₂ := L.yc₂
  J := L.Jc
  E := L.Ec
  u₀ := L.uc₀
  k₃ := L.kc₃
  h := L.hc
  υ := L.υc
  g₂ := L.gc₂
  k₂ := L.kc₂

/-- **The members are points.** -/
theorem SecondLink.isPoint_member (L : S.SecondLink) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : L.IsPoint (L.member (y * Complex.I)) := by
  have hf : (S.v (y * Complex.I)).f = (S.v Complex.I).f := (S.hv.fields (y * Complex.I)).1
  exact {
    near_one := L.near_one y hy
    argument_eq := L.argument_eq y hy
    output := L.output y hy
    input := (L.near y hy).self_of_nhds.2.1
    gauge_eq := L.gauge_eq (y * Complex.I)
    profile := L.profile y hy
    frame := L.frame y hy
    component := fun X hX hXY ↦ by
      have h := S.hv.component S.D S.hD y hy X (mem_componentsIn.2 ⟨hX, hXY⟩) hX
      rw [S.hnb, hf] at h
      exact h
    cutReference := fun X hX hXY b hb ↦ by
      change ComplexData.ofLayer n (S.ℓ.glueBoxes (S.op n) S.ξ.treated (fun X ↦ S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n) n) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n)) n b.1 b.2 = _
      simp only [ComplexData.ofLayer, Pi.mulSingle_eq_same]
      exact Label.AreSmallOld.glueBoxes_of_mem S.A.h𝒳 hX hb
    labelData := fun X hX hXY ↦ by
      have h : (S.args (y * Complex.I)).labelData X = (S.A.h𝒳 X hX).pairLabelData (P := S.ops) S.A.hL S.A.𝔫 (S.A.centre.label X) ((S.A.h𝒳 X hX).lastStageData (P := S.ops) S.A.hL S.A.𝔫 (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n)
          (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n)) ((S.v (y * Complex.I)).f X).box ((S.v (y * Complex.I)).f X).old.toComplex) (((S.v (y * Complex.I)).f X).starForms S.ℓ X) 0 := dite_eq_left hX
      rw [hf] at h
      exact h }

/-- **The real centre is a point** (Core, `prop:chain-excess`, at the pair of the gauge field with its own current and with vanishing fields): for small couplings the recursion of the stages at the data and the coordinates of the centre gives the data of the label at the centre. -/
theorem forSmall_isPoint_centre (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ S.HasCentreComponents → ∀ L : S.SecondLink, L.IsPoint L.centreValues := by
  obtain ⟨c₀, hc₀, H⟩ := Label.IsSmallOld.exists_pairLabelData_eq B.Kₘ B.hr B.hG
  have hsmall : ForSmallOperations B fun {K _ _ _ _ a _ n} S ↦ 2 * S.aStar ≤ c₀ ∧ ∀ j ≤ n, K.Cς * a.ε j ≤ c₀ := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, c₀ / 2, le_rfl, one_pos, half_pos hc₀, fun T f c' ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    have hCς : 0 < K.Cς + 1 := by linarith only [(K.hCς : 0 ≤ K.Cς)]
    refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (τ := c₀ / (K.Cς + 1)) (div_pos hc₀ hCς) 0).mono fun a C h n S _ _ ha ↦ ⟨by linarith only [ha], fun j hj ↦ ?_⟩
    have hjk : j ≤ C.k := hj.trans S.ℓ.ord_le
    have hε₀ : 0 < a.ε j := (h.1 j hjk).2.2.1
    have hε₁ : a.ε j ≤ c₀ / (K.Cς + 1) := (h.2.1 j hjk).2.1
    have h₄ : (K.Cς + 1) * a.ε j ≤ c₀ := (le_div_iff₀' hCς).1 hε₁
    linarith only [h₄, hε₀]
  refine ((forSmall_constants B 0 one_pos).and hsmall).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨hMc, _, _⟩, haS, hεS⟩ hS L
  have hset : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  exact {
    near_one := L.near_one_centre
    argument_eq := by
      change S.centre.base.toConfig = expMul (C.spacing 0 : ℂ) 0 L.Jc.config
      rw [L.input_centre.config_eq, L.base_centre, expMul_zero_left]
    output := L.output_centre
    input := L.input_centre
    gauge_eq := L.gauge_centre
    profile := L.profile_centre
    frame := L.frame_centre
    component := hS.component
    cutReference := hS.cutReference
    labelData := fun X hX hXY ↦ by
      have hcomp : S.A.IsComponentBounded hX K.nb.Kd K.nb.ε S.ς S.ς (fun j ↦ K.Cς * a.ε j) S.centre.base.toConfig ((S.v Complex.I).f X) := hS.component X hX hXY
      obtain ⟨x, V, w, hpt⟩ : ∃ x V w, S.toOperationSetting.IsComponentPoint hX x V w ((S.v Complex.I).f X) := (S.hcentre S.D S.hD).2 X hX (CubeGrid.unionSites_subset_unionSites.1 hXY)
      have hcoord : ((S.v Complex.I).f X).starForms S.ℓ X = (S.A.centre.label X).coord.toForms := by
        rw [hpt.fields_eq, Label.IsSmallOld.starForms_newBackgroundFields, hpt.label.coord_eq]
      have hstage : (S.A.h𝒳 X hX).pairLabelData (P := S.ops) S.A.hL S.A.𝔫 (S.A.centre.label X) (S.A.centre.label X).data.toComplex (S.A.centre.label X).coord.toForms 0 =
          ((S.A.h𝒳 X hX).realLabelData (P := S.ops) S.A.hL S.A.𝔫 (S.A.centre.label X).data (S.A.centre.label X).coord 0).toComplex :=
        (H S.A.𝔫 hset (S.A.h𝒳 X hX) S.A.hL hpt.label.isBackgroundCentre
          (fun m hm ↦ (hcomp.regular (m + 1) hm).mono ((congrArg (fun t : ℝ ↦ 2 * t) (S.hop.aStar_eq n)).trans_le haS))
          (fun m hm ↦ (hcomp.coord_le m hm).trans (hεS (S.old + m) hm.le)) 0).1
      have hlab : S.centre.labelData X = (S.A.h𝒳 X hX).realLabelData (P := S.ops) S.A.hL S.A.𝔫 (S.A.centre.label X).data (S.A.centre.label X).coord 0 := hcomp.labelData_eq
      change (S.centre.labelData X).toComplex = (S.A.h𝒳 X hX).pairLabelData (P := S.ops) S.A.hL S.A.𝔫 (S.A.centre.label X) ((S.A.h𝒳 X hX).lastStageData (P := S.ops) S.A.hL S.A.𝔫 (C.complexAverages S.centre.base.toConfig n)
        (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages S.centre.base.toConfig n)) ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex) (((S.v Complex.I).f X).starForms S.ℓ X) 0
      rw [hS.data_eq X hX hXY, hcoord, hstage, hlab] }

/-- The sources at the members and at the real centre. -/
theorem forSmall_hasSource (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ ∀ L : S.SecondLink, (∀ y ∈ Set.Icc (-1 : ℝ) 1, (L.member (y * Complex.I)).HasSource) ∧ L.centreValues.HasSource :=
  (forSmall_secondSource B).mono fun _ H L ↦ ⟨fun y hy x ↦ (H L x).1 y hy, fun x ↦ (H L x).2⟩

end OperationFamily

end CoreLean.WilsonLoop
