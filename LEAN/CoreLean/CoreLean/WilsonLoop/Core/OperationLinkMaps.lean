module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.OperationFirstField
public import CoreLean.WilsonLoop.Core.OperationFlowBase
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.PointFamily
public import CoreLean.WilsonLoop.Core.SecondLinkRadius
public import CoreLean.WilsonLoop.Core.UnitBoundaryCutoff

/-!
# The maps of the first two links of an operation

Core, `prop:membership-operation`, `prop:first-configuration`, `prop:second-configuration`: for an operation the collar flow and the link map of the first two links are chosen once on the domains of a stage, as functions of the base, the move, and the boundary fields, and not for each pair of an argument.

* `OperationSetting.LinkMaps`: the maps, the gauges of the boxes, and the cut-offs.
* `OperationSetting.IsLinkMaps`: their properties.
* `forSmall_linkMaps`: **the maps exist for small couplings**.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages PairConcrete Cubes Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the first two links** (Core, `prop:first-configuration`, `prop:second-configuration`), which are chosen before the block size `M`: the bounds `ϑ₁`, `ϑ₄` of the conditions `eq:first-smallness`, `eq:second-smallness`, and the constants of the conclusions. -/
structure LinkNumbers where
  ϑ₁ : ℝ
  ϑ₄ : ℝ
  C₃ : ℝ
  C₂₄ : ℝ
  C₂₈ : ℝ
  K₁ : ℝ
  pos : 0 < ϑ₁ ∧ 0 < ϑ₄
  one_le : 1 ≤ C₃ ∧ 1 ≤ C₂₄ ∧ 1 ≤ C₂₈ ∧ 1 ≤ K₁
  /-- The room in the exponents near the old region (Core, `prop:second-configuration`(iv)). -/
  small : 200000 * (N * (C₂₈ * ϑ₄)) ≤ 1

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationSetting

variable (S : OperationSetting G K T f c ϖ a C n)

/-- **The maps of the first two links on the domains of a stage** (Core, `lem:collar-flow`, `lem:chain-link`, `prop:second-configuration`): the centres of the reference fields, the cut-offs, the field `𝔶`, the transformation `g`, the form `𝒜`, the function `E` and the transformation `υ` of each link, the gauges `h₀`, `v` of the boxes with the form `A₀`, and the function `θ_∂`. -/
structure LinkMaps (S : OperationSetting G K T f c ϖ a C n) where
  Zr : MinimiserCentre G C.toScales
  Zr₂ : MinimiserCentre G C.toScales
  χ₃ : Site C.size → ℝ
  χ₂ : Site C.size → ℝ
  y₁ : FlowArgument N C.toScales → Form1 N C.size
  g₁ : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  𝒜₁ : LinkArgument N C.toScales → Form1 N C.size
  E₁ : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales
  υ₁ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  y₂ : FlowArgument N C.toScales → Form1 N C.size
  g₂ : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  𝒜₂ : LinkArgument N C.toScales → Form1 N C.size
  E₂ : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales
  υ₂ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  h₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)
  v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  A₀ : Form1 N C.size
  θ : Site C.size → ℝ

namespace LinkMaps

variable {S} (m : S.LinkMaps) (D : S.t.1.label.ChainDomains)

/-- The field `𝔶₃` of the first configuration at the base `B`, the move `𝔄`, and the boundary field `𝐇₃` (Core, `prop:first-configuration`). -/
def firstForm (B₀ : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) : Form1 N C.size :=
  m.y₁ (S.t.1.label.firstFlowArgument (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box m.𝒜₁ m.E₁ B₀ 𝔄 H₃)

/-- The transformation `k₃` of the first configuration. -/
def firstGauge (B₀ : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  S.A.h𝒳.firstTransform S.A.hL S.A.𝔫 S.A.R S.A.size D.Y₃ S.A.centre.box m.𝒜₁ m.E₁ m.υ₁ m.g₁ B₀ 𝔄 H₃

/-- The data `J` of the second link (Core, `prop:second-configuration`), for the transformation `g` of the base of the refinement. -/
def secondData (B₀ : FlowBase N C.toScales) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔄 : Form1 N C.size) (A : S.t.1.label.ChainArguments N) : LinkArgument N C.toScales :=
  S.t.1.label.secondPairArgument (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box D.Y₂ m.v m.A₀ m.θ B₀ g A (m.firstForm B₀ 𝔄 A.form₃) (m.firstGauge D B₀ 𝔄 A.form₃)

/-- The transformation `h` of the data of the second link. -/
def secondTransform (B₀ : FlowBase N C.toScales) (𝔄 : Form1 N C.size) (A : S.t.1.label.ChainArguments N) : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  S.t.1.label.secondPairTransform (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box m.v A (m.firstGauge D B₀ 𝔄 A.form₃)

/-- The data of the flow of the second link. -/
def secondFlow (J : LinkArgument N C.toScales) : FlowArgument N C.toScales := ⟨J.toFlowBase, m.𝒜₂ J, m.E₂ J⟩

end LinkMaps

/-- **The properties of the maps of the first two links** (Core, `prop:first-configuration`, `prop:second-configuration`), for the numbers `ε`, `t`, `t_Λ` of the gauge field of the argument, of the reference field, and of the boxes, and for the numbers `e` and `ϑ` of the two errors of the boxes. -/
structure IsLinkMaps (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (D : S.t.1.label.ChainDomains) (ν : LinkNumbers (N := N)) (ε t tΛ : ℝ) (m : S.LinkMaps) : Prop where
  cutoff : IsUnitCutoff C.toScales n 1 m.χ₂
  boundary_cutoff : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsBoundaryCutoff S.A.𝔫.toBoundaryParams.M₁ n ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) m.χ₂
  linkMap : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsChainLinkMap n ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG K.ν K.m.ϑcol K.m.ϑf K.m.ϑ K.m.Cl
    (SupportField.restrict _ (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ m.χ₂ m.𝒜₂ m.E₂ m.υ₂
  flowMap : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsCollarFlowMap S.A.𝔫.cubeTest.hG K.ν K.m.ϑcol K.m.Cfl K.m.cg K.m.Cβ (SupportField.restrict _ (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ t m.y₂ m.g₂
  boxes : S.t.1.label.IsSecondBoxes (S.op n) S.ξ.treated D.Y₂ ((1 + K.ν.βd) / 2) tΛ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig m.h₀ m.v m.A₀
  hole : IsHoleCutoff C.toScales S.A.𝔫.toBoundaryParams.eMc ((S.op n).oldOrder n) (S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2) m.θ
  /-- The first configuration is holomorphic in the data, and real at real data. -/
  firstMap : S.A.h𝒳.IsFirstConfigMap S.A.hL S.A.𝔫 D.Y₃
    (S.A.h𝒳.IsFirstAdmissible S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t ε ν.ϑ₁) m.firstForm (m.firstGauge D)
  /-- The second configuration is holomorphic in the data, and real at real data. -/
  secondMap : S.A.h𝒳.IsSecondConfigMap S.A.hL S.A.𝔫 S.A.R S.A.size D.Y₃ D.Y₂ S.A.centre.box m.v m.A₀ m.θ
    (S.A.h𝒳.IsSecondAdmissible S.A.hL S.A.𝔫 S.A.R S.A.size D.Y₃ D.Y₂ S.A.centre.box m.Zr m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) K.ν B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t tΛ ε ν.ϑ₁ (ν.C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ν.ϑ₄ (m.firstGauge D))
    m.firstForm (m.firstGauge D) (fun J ↦ m.y₂ (m.secondFlow J)) (S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂)
  /-- The conclusions of the first link at an argument. -/
  firstOutput : ∀ (τ₀ ς : ℝ) (B₀ : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size) (A : S.t.1.label.ChainArguments N),
    S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t τ₀ ε ν.ϑ₁ B₀ 𝔄 A' A →
    (∀ X ∈ S.ξ.treated, X ⊆ D.Y₂ → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, A.cutReference n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages A.config n) n b.1 b.2) →
    ∀ m₃, 0 ≤ m₃ → S.A.h𝒳.IsSourceBound S.A.hL S.A.𝔫 K.ν D.Y₃ (S.A.centre.chainOf S.ξ.treated fc) 𝔄 A.form₃ m₃ → τ₀ + m₃ + 32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε ≤ ς → ς ≤ ν.ϑ₁ →
    S.A.h𝒳.IsFirstOutput S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ν.K₁ (ν.C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς B₀ 𝔄 A m.h₀
      (m.firstForm B₀ 𝔄 A.form₃) (m.firstGauge D B₀ 𝔄 A.form₃)
  /-- Outside the components the transformation of the first link is close to `1`, with a constant which does not depend on the block size (Core, `lem:kept-anchors`(ii)). -/
  firstNear : ∀ (τ₀ ς : ℝ) (B₀ : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size) (A : S.t.1.label.ChainArguments N),
    S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t τ₀ ε ν.ϑ₁ B₀ 𝔄 A' A →
    (∀ X ∈ S.ξ.treated, X ⊆ D.Y₂ → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, A.cutReference n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages A.config n) n b.1 b.2) →
    ∀ m₃, 0 ≤ m₃ → S.A.h𝒳.IsSourceBound S.A.hL S.A.𝔫 K.ν D.Y₃ (S.A.centre.chainOf S.ξ.treated fc) 𝔄 A.form₃ m₃ → τ₀ + m₃ + 32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε ≤ ς → ς ≤ ν.ϑ₁ →
    S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) (2 * |K.m.cg|) 𝔄 A.form₃ (m.firstGauge D B₀ 𝔄 A.form₃)
  /-- The conclusions of the second link at an argument. -/
  secondOutput : ∀ (τ₀ ς : ℝ) (B₀ : FlowBase N C.toScales) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔄 A' : Form1 N C.size) (A : S.t.1.label.ChainArguments N),
    S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t τ₀ ε ν.ϑ₁ B₀ 𝔄 A' A →
    S.A.h𝒳.IsSecondArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ tΛ (ν.C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ς B₀ g 𝔄 A (m.firstGauge D B₀ 𝔄 A.form₃) →
    C.M * ς ≤ ν.ϑ₄ →
    S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ν.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ t τ₀ ς B₀ 𝔄 A m.h₀ m.v m.A₀ m.θ
      (S.t.1.label.referenceTransform (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box A.config) (m.firstForm B₀ 𝔄 A.form₃) (m.firstGauge D B₀ 𝔄 A.form₃) m.χ₂ (m.secondData D B₀ g 𝔄 A) (m.secondTransform D B₀ 𝔄 A)
      (m.𝒜₂ (m.secondData D B₀ g 𝔄 A)) (m.E₂ (m.secondData D B₀ g 𝔄 A)) (m.υ₂ (m.secondData D B₀ g 𝔄 A)) (m.y₂ (m.secondFlow (m.secondData D B₀ g 𝔄 A))) (m.g₂ (m.secondFlow (m.secondData D B₀ g 𝔄 A)))
      (S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂ (m.secondData D B₀ g 𝔄 A) (m.secondTransform D B₀ 𝔄 A))

end OperationSetting

/-- The maps of the first two links of an operation (Core, `prop:first-configuration`, `prop:second-configuration`), with the conditions on the couplings as hypotheses. The numbers depend on the constants before the block size `M` only. -/
theorem OperationConstants.exists_linkMaps [ConnectedSpace G.carrier] (K' : OperationConstants G B) (hm : B.Kₘ.eM₁ + B.Kₘ.R₂ + 1 ≤ K'.eMc) :
    ∃ (ν : LinkNumbers (N := N)) (c₀ : ℝ), 0 < c₀ ∧ ∀ K : OperationConstants G B, K.sizeFree = K' → (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ secondLinkRadius B.hr B.hG B.L →
      ∀ ⦃T : ThresholdData⦄ ⦃f c ϖ : ℝ⦄ ⦃a : StepNumbers⦄ ⦃C : CubeSystem⦄ ⦃n : ℕ⦄ (S : OperationSetting G K T f c ϖ a C n) {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}, S.IsArgumentChain Cb 𝒟 Yp fc → 8 ≤ C.R n →
      ∀ D ∈ 𝒟, ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₀ → (C.M : ℝ) ^ 7 * ε ≤ c₀ → ∀ (Zr Zr₂ : MinimiserCentre G C.toScales) (t tΛ : ℝ), Zr.radius = B.Kd.Cd * K.nb.ε → t ≤ ν.ϑ₁ → 0 ≤ tΛ →
        S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated fc) t →
        S.A.h𝒳.IsSecondCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₂ S.A.centre.box Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t tΛ →
        ∃ m : S.LinkMaps, m.Zr = Zr ∧ m.Zr₂ = Zr₂ ∧ S.IsLinkMaps fc D ν ε t tΛ m := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  obtain ⟨-, H⟩ := (MinimiserConstants.exists_isSecondConfig_isFirstOutput (G := G) B.hr B.hG B.L).choose_spec
  have hr₁ : secondLinkRadius B.hr B.hG B.L ≤ (MinimiserConstants.exists_isSecondConfig_isFirstOutput (G := G) B.hr B.hG B.L).choose := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = (MinimiserConstants.exists_isSecondConfig_isFirstOutput (G := G) B.hr B.hG B.L).choose := ⟨_, rfl⟩
  rw [← ha₀] at H hr₁
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K'.eMc := by
    have e₁ : B.Kₘ.R₂ ≤ B.L ^ B.Kₘ.R₂ := (Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le hL)).le
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K'.eMc := Nat.pow_le_pow_right hL₀ hm
  have hMc' : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K'.eMc := B.Kₘ.R₂_mul_M₁_le_pow ((Nat.le_succ _).trans hm)
  obtain ⟨c₁₀, C₁₄, hgen⟩ := box_general (G := G) B.hr B.hG B.Kₘ B.hKₘ K'.eMc hMc' K'.hfree
  obtain ⟨d, c₁₄, C₂₄, hd, -, hc₁₄, hC₂₄, hbox⟩ := B.moved.exists_boxPairProperty hL B.hKₘ hMc K'.hfree hgen
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c₂, hc₂, C₃, hC₃, C₂₈, hC₂₈, K₁, hK₁, hsmall, H⟩ := H (K := B.Kₘ) (eMc := K'.eMc) (ν := K'.ν) (Kd := B.Kd) (c₉ := K'.c₉) (B₈ := K'.B₈) (c₁₀ := d) (c₁₄ := c₁₄) (C₂₄ := C₂₄) (ϑcol := K'.m.ϑcol) (ϑf := K'.m.ϑf) (ϑ := K'.m.ϑ) (Cl := K'.m.Cl) (Cfl := K'.m.Cfl) (cg := K'.m.cg) (Cβ := K'.m.Cβ)
    B.hKₘ hMc' K'.hν.1 K'.hν.2.1 K'.hν.2.2.1 K'.hν.2.2.2.1 (by rw [K'.hν.2.2.2.2]; exact B.hβd.1.le) (by rw [K'.hν.2.2.2.2]; exact B.hβd.2.le) K'.hfree hd (zero_le_one.trans hC₂₄) hbox K'.hcol K'.hlink
  have hC₂₄₀ : 0 < C₂₄ := one_pos.trans_le hC₂₄
  refine ⟨⟨ϑ₁, ϑ₄, C₃, C₂₄, C₂₈, K₁, ⟨hϑ₁, hϑ₄⟩, ⟨hC₃, hC₂₄, hC₂₈, hK₁⟩, hsmall⟩, min c₂ (c₁₄ / C₂₄), lt_min hc₂ (div_pos hc₁₄ hC₂₄₀), fun K hK hεr T f c ϖ a C n S Cb 𝒟 Yp fc hA hR D hD ε hε h16 h5 h7 Zr Zr₂ t tΛ hrad ht htΛ hZ hZ₂ ↦ ?_⟩
  subst hK
  -- the domains
  obtain ⟨-, hY₂, hY₃, hY₄, hu₂, hu₃, -⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) (hA.stage D hD).1
  have hY₂₀ : D.Y₂.Nonempty := by
    obtain ⟨d, hd⟩ := hA.nonempty
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d, subset_pieceBase hd⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₂ hx₁⟩
  have hY₂₃ : D.Y₂ ⊆ D.Y₃ := fun d hd ↦ by
    have hc : (C.pi n S.t.1.label.ord_le).centre d ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
    have hc' := CubeGrid.mem_unionSites.1 (hY₃ (CubeGrid.subset_enlargeSites _ 1 _ hc))
    rwa [CubeGrid.cubeOf_centre] at hc'
  have hdom : S.t.1.label.AreConfigDomains S.ξ.treated S.t.1.label.linkSupport D.Y₂ D.Y₃ := ⟨⟨hY₂₀, hu₂⟩, ⟨hY₂₀.mono hY₂₃, hu₃⟩, hY₃, rfl⟩
  -- the numbers of the minimiser and of the centres
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have h𝔱 : S.A.𝔫.𝔱 = TransportRule.ofRetained C.toScales B.hr B.hG .mean := by
    rw [TransportRule.ofRetained_mean, ← huse.mean_eq, S.h𝔫]
    exact S.hmean
  have hcen := (hA.centre D hD).centre₃
  have hZr : (S.A.centre.chainOf S.ξ.treated fc).radius = B.Kd.Cd * K.nb.ε := K.hKd ▸ hcen.radius_eq
  have hZb : (S.A.centre.chainOf S.ξ.treated fc).bound = B.Kd.B₆ := K.hKd ▸ hcen.bound_eq
  have hZb₀ : 0 ≤ B.Kd.B₆ := hZb ▸ hZ.bound_eq ▸ K.hν.2.2.2.1
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have e₁ : B.Kd.Cd * K.nb.ε ≤ (|B.Kd.Cd| + 1) * K.nb.ε := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hε₀.le
  have e₂ : 0 ≤ (|B.Kd.Cd| + 1) * K.nb.ε := by positivity
  have e₃ : 0 ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) := by positivity
  have e₄ : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) := (mul_le_mul_of_nonneg_left e₁ hZb₀).trans (mul_le_mul_of_nonneg_right (le_abs_self _) e₂)
  have hnum : (S.A.centre.chainOf S.ξ.treated fc).HasSmallNumbers Zr K.ν.a₀v a₀ := by
    refine ⟨⟨(K.hν.1.trans_le B.ha₀'').trans hr₁, ?_, ?_⟩, ?_⟩
    · rw [hZr]
      linarith only [e₁, e₂, e₃, hεr, hr₁]
    · rw [hZr, hZb]
      linarith only [e₂, e₄, hεr, hr₁]
    · rw [hrad, hZ.isReferenceCentre.bound_eq, K.hνZ.2.2, K.hKd]
      linarith only [e₂, e₄, hεr, hr₁]
  have h14 : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h7.trans (min_le_right _ _)) hC₂₄₀.le).trans (mul_div_cancel₀ c₁₄ hC₂₄₀.ne').le
  -- the cut-offs
  have hL' : 11 ≤ C.L := (by norm_num : 11 ≤ 28).trans S.A.hL
  have hM₁ : S.A.𝔫.cubeTest.M₁ ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.toBoundaryParams.M₁_le
  have h1e : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  obtain ⟨χ₃, hχ₃⟩ := LocalisedSetting.exists_isBoundaryCutoff (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)) (M₁ := S.A.𝔫.cubeTest.M₁) (n := n) hL' hM₁ h1e S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)
  obtain ⟨χ₂, hχ, hχ₂⟩ := LocalisedSetting.exists_isUnitCutoff_isBoundaryCutoff (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (M₁ := S.A.𝔫.cubeTest.M₁) (n := n) hL' hM₁ h1e S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)
  have hsz : S.A.size = K.sizeFree.c₉ * (C.M : ℝ)⁻¹ ^ 10 := S.hsize.2
  have HM := H C S.A.𝔫 huse S.heMc .mean h𝔱 n S.t.1.label (S.op n) S.ξ.treated S.A.h𝒳 S.A.hL D.Y₃ D.Y₂ S.t.1.label.linkSupport S.one_le S.lt hdom rfl ε hε (h16.trans (min_le_left _ _)) (h5.trans (min_le_left _ _)) h14 S.A.R t tΛ S.A.centre.box Zr Zr₂ (S.A.centre.chainOf S.ξ.treated fc) ht htΛ
  rw [← hsz] at HM
  obtain ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ, -, -, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := HM hZ hZ₂ hnum χ₃ χ₂ hχ₃ hχ₂
  exact ⟨⟨Zr, Zr₂, χ₃, χ₂, y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ⟩, rfl, rfl, {
    cutoff := hχ
    boundary_cutoff := hχ₂
    linkMap := h₅
    flowMap := h₄
    boxes := h₆
    hole := h₇
    firstMap := h₃
    secondMap := h₈
    firstOutput := fun τ₀ ς B₀ 𝔄 A' A h hV m₃ hm₃ hm hς hς' ↦ (h₉ τ₀ ς B₀ 𝔄 A' A h hV m₃ hm₃ hm hς hς' 7 (.inl rfl)).1
    firstNear := fun τ₀ ς B₀ 𝔄 A' A h hV m₃ hm₃ hm hς hς' ↦ (h₉ τ₀ ς B₀ 𝔄 A' A h hV m₃ hm₃ hm hς hς' 7 (.inl rfl)).2
    secondOutput := fun τ₀ ς B₀ g 𝔄 A' A h h' hς ↦ h₁₀ τ₀ ς B₀ g 𝔄 A' _ _ A rfl rfl h h' hς 7 (.inl rfl) _ _ rfl rfl }⟩

/-- **The maps of the first two links exist for small couplings** (Core, `prop:first-configuration`, `prop:second-configuration`, `prop:membership-operation`): there are numbers, which depend on the constants before the block size `M` only, such that for the numbers `C_bρ_{1,n}` of the gauge field of an argument, and for all centres of the first two links with the constants `t ≤ ϑ₁` and `t_Λ`, the links have maps with the properties of the two propositions. -/
theorem forSmall_linkMaps [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ (m₀ : ℕ) (ε₀ : ℝ) (ν : OperationConstants G B → LinkNumbers (N := N)), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 < Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G), S.IsArgumentChain Cb 𝒟 Yp fc →
          ∀ D ∈ 𝒟, ∀ (Zr Zr₂ : MinimiserCentre G C.toScales) (t tΛ : ℝ), Zr.radius = B.Kd.Cd * K.nb.ε → t ≤ (ν K.sizeFree).ϑ₁ → 0 ≤ tΛ →
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated fc) t →
            S.A.h𝒳.IsSecondCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₂ S.A.centre.box Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t tΛ →
            ∃ m : S.LinkMaps, m.Zr = Zr ∧ m.Zr₂ = Zr₂ ∧ S.IsLinkMaps fc D (ν K.sizeFree) (Cb * S.Φ.ρ.ρ₁ n) t tΛ m := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = secondLinkRadius B.hr B.hG B.L := ⟨_, rfl⟩
  have hr₀' : 0 < r₀ := hr₀ ▸ secondLinkRadius_pos B.hr B.hG B.L
  have he₀ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
  have hdef : ∃ _ : LinkNumbers (N := N), True := ⟨⟨1, 1 / (200000 * N), 1, 1, 1, 1, ⟨one_pos, by positivity⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_of_eq (by field_simp)⟩, trivial⟩
  have key (K : OperationConstants G B) : ∃ (ν : LinkNumbers (N := N)) (c₀ : ℝ), 0 < c₀ ∧ ∀ hm : B.Kₘ.eM₁ + B.Kₘ.R₂ + 1 ≤ K.eMc, ν = (K.exists_linkMaps hm).choose ∧ c₀ = (K.exists_linkMaps hm).choose_spec.choose := by
    by_cases hm : B.Kₘ.eM₁ + B.Kₘ.R₂ + 1 ≤ K.eMc
    · exact ⟨(K.exists_linkMaps hm).choose, (K.exists_linkMaps hm).choose_spec.choose, (K.exists_linkMaps hm).choose_spec.choose_spec.1, fun _ ↦ ⟨rfl, rfl⟩⟩
    · exact ⟨hdef.choose, 1, one_pos, fun h ↦ absurd h hm⟩
  choose ν c₀ hc₀ hν using key
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂ + 1, r₀ / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1)), ν, div_pos hr₀' he₀, fun K hm hε Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ ?_⟩
  obtain ⟨hν₁, hν₂⟩ := hν K.sizeFree hm
  have H := (K.sizeFree.exists_linkMaps hm).choose_spec.choose_spec.2 K rfl ((mul_le_mul_of_nonneg_left hε he₀.le).trans ((mul_div_cancel₀ r₀ he₀.ne').trans hr₀).le)
  rw [hν₁]
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = c₀ K.sizeFree := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm' ▸ hc₀ K.sizeFree
  have hmc := hm'.trans hν₂
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (M ^ 16 + M ^ 5 + M ^ 7) * Cb := ⟨_, rfl⟩
  have hq₁ : 0 < M ^ 16 * Cb := by positivity
  have hq₂ : 0 < M ^ 5 * Cb := by positivity
  have hq₃ : 0 < M ^ 7 * Cb := by positivity
  have hQ' : Q = M ^ 16 * Cb + M ^ 5 * Cb + M ^ 7 * Cb := by rw [hQ]; ring
  have hQ₀ : 0 < Q := by linarith only [hQ', hq₁, hq₂, hq₃]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and (forSmall_width_mul_radius T hL₀ hτ)).mono fun a C hnum n S 𝒟 Yp fc hA D hD Zr Zr₂ t tΛ hrad ht htΛ hZ hZ₂ ↦ ?_
  obtain ⟨⟨hpos, hsm, -, -, hR⟩, hwid⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hρ : S.Φ.ρ.ρ₁ n = a.α₁ n / f := by rw [S.hρ]; change a.α₁ (min n C.k) / f = _; rw [min_eq_left hn]
  have hα : 0 < a.α₁ n := (hpos n hn).2.2.2.2.2
  have hρ₀ : 0 < S.Φ.ρ.ρ₁ n := by rw [hρ]; exact div_pos hα hf₀
  have hρα : S.Φ.ρ.ρ₁ n ≤ a.α₁ n := by rw [hρ]; exact div_le_self hα.le hf
  have hρ₁ : S.Φ.ρ.ρ₁ n ≤ m / Q := hρα.trans (hsm n hn).2.2.2.2
  have hRρ : (C.R n : ℝ) * S.Φ.ρ.ρ₁ n ≤ m / Q := (mul_le_mul_of_nonneg_left hρα (Nat.cast_nonneg _)).trans (hwid S.hCL n hn)
  refine H S hA (hR n hn) D hD (Cb * S.Φ.ρ.ρ₁ n) (mul_pos hCb hρ₀) ?_ ?_ ?_ Zr Zr₂ t tΛ hrad ht htΛ hZ hZ₂
  · rw [hCM, ← mul_assoc]
    exact (hle hρ₁ hq₁.le (by linarith only [hQ', hq₂, hq₃])).trans_eq hmc
  · rw [hCM, show M ^ 5 * (C.R n : ℝ) * (Cb * S.Φ.ρ.ρ₁ n) = M ^ 5 * Cb * ((C.R n : ℝ) * S.Φ.ρ.ρ₁ n) by ring]
    exact (hle hRρ hq₂.le (by linarith only [hQ', hq₁, hq₃])).trans_eq hmc
  · rw [hCM, ← mul_assoc]
    exact (hle hρ₁ hq₃.le (by linarith only [hQ', hq₁, hq₂])).trans_eq hmc

end CoreLean.WilsonLoop

end
