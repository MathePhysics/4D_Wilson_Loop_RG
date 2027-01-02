module

public import CoreLean.WilsonLoop.Core.OperationBoxesDefined
public import CoreLean.WilsonLoop.Core.OperationFirstFieldReal
public import CoreLean.WilsonLoop.Core.OperationLinkFamily
public import CoreLean.WilsonLoop.Core.OperationLinkReal
public import CoreLean.WilsonLoop.Core.OperationSecondCentre
public import CoreLean.WilsonLoop.Core.PieceParameterLine

/-!
# The second link along the family of an argument of an operation

Core, `prop:membership-operation`, `prop:second-configuration`, `lem:third-exists`: the points of the chain over the family of an argument have the second link of the clause `second` of `StepFrame.IsPointFamily`, with its values at the real centre.

* `forSmall_secondClause`: **the clause of the second link**.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Cubes Label Label.TermPieceChain PairConcrete SequenceAverages SequenceIndex RetainedSmallField Transports ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Point

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationSetting G K T f c ϖ a C n} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {D : S.t.1.label.ChainDomains}
  {ν : LinkNumbers (N := N)} {ε t tΛ τ₀ ς : ℝ} {m : S.LinkMaps}

/-- **The second link is holomorphic in the data** (Core, `prop:second-configuration`, its last sentence, `lem:chain-link`, `lem:collar-flow`): along a family of arguments of both links with a holomorphic base, move, first configuration, and second field, the data of the flow of the second link, its field `𝔶₂`, and its transformation `k₂` are holomorphic. -/
theorem OperationSetting.IsLinkMaps.analyticAt_second {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] (hm : S.IsLinkMaps fc D ν ε t tΛ m) (hY : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (hτ₀ : τ₀ ≤ K.m.ϑ) (hς : C.M * ς ≤ ν.ϑ₄)
    {z₀ : 𝓔} {B₀ : 𝓔 → FlowBase N C.toScales} {g : 𝓔 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 : 𝓔 → Form1 N C.size} {A : 𝓔 → S.t.1.label.ChainArguments N}
    (hA : ∀ᶠ z in 𝓝 z₀, (∃ A' : Form1 N C.size, S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t τ₀ ε ν.ϑ₁ (B₀ z) (𝔄 z) A' (A z)) ∧
      S.A.h𝒳.IsSecondArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ tΛ (ν.C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ς (B₀ z) (g z) (𝔄 z) (A z) (m.firstGauge D (B₀ z) (𝔄 z) (A z).form₃))
    (hW : ∀ μ x, AnalyticAt ℂ (fun z ↦ ((B₀ z).config μ x : Matrix (Fin N) (Fin N) ℂ)) z₀) (h𝔄 : ∀ μ x, AnalyticAt ℂ (fun z ↦ 𝔄 z μ x) z₀) (h₃ : ∀ μ x, AnalyticAt ℂ (fun z ↦ (A z).form₃ μ x) z₀) (h₂ : ∀ μ x, AnalyticAt ℂ (fun z ↦ (A z).form₂ μ x) z₀)
    (hy : ∀ b ∈ bondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X, AnalyticAt ℂ (fun z ↦ m.firstForm (B₀ z) (𝔄 z) (A z).form₃ b.1 b.2) z₀) (hk : ∀ x, AnalyticAt ℂ (fun z ↦ (m.firstGauge D (B₀ z) (𝔄 z) (A z).form₃ x : Matrix (Fin N) (Fin N) ℂ)) z₀) :
    (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsHolomorphicAt (fun z ↦ m.secondFlow (m.secondData D (B₀ z) (g z) (𝔄 z) (A z))) z₀ ∧
      (∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X, AnalyticAt ℂ (fun z ↦ m.y₂ (m.secondFlow (m.secondData D (B₀ z) (g z) (𝔄 z) (A z))) b.1 b.2) z₀) ∧
      ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, AnalyticAt ℂ (fun z ↦ (S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂ (m.secondData D (B₀ z) (g z) (𝔄 z) (A z)) (m.secondTransform D (B₀ z) (𝔄 z) (A z)) x : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
  have hH : ∀ (μ : Fin 4) (x : Site C.size), AnalyticAt ℂ (fun z ↦ AdF1 (fun x ↦ (m.firstGauge D (B₀ z) (𝔄 z) (A z).form₃ x)⁻¹) (A z).form₂ μ x) z₀ := fun μ x ↦ analyticAt_Ad_inv (hk x) (h₂ μ x)
  obtain ⟨h₁, h₂', -, -, h₅, h₆⟩ := hm.secondMap.holomorphic 𝓔 B₀ g 𝔄 A z₀ (hA.mono fun z hz ↦ by
      obtain ⟨⟨A', hA₁⟩, hA₂⟩ := hz
      exact ⟨τ₀, ς, A', hA₁, hA₂, hς⟩)
    (fun b _ ↦ hW b.1 b.2) (fun b _ ↦ h𝔄 b.1 b.2) (fun b _ ↦ h₃ b.1 b.2) (fun b _ ↦ hH b.1 b.2)
    (fun z ↦ m.secondData D (B₀ z) (g z) (𝔄 z) (A z)) (fun z ↦ m.secondTransform D (B₀ z) (𝔄 z) (A z)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨h₇, h₈, -⟩ := hm.linkMap.holomorphic 𝓔 (fun z ↦ m.secondData D (B₀ z) (g z) (𝔄 z) (A z)) z₀ (hA.mono fun z hz ↦ by
      obtain ⟨⟨A', hA₁⟩, hA₂⟩ := hz
      exact ⟨τ₀, hτ₀, (hm.secondOutput τ₀ ς (B₀ z) (g z) (𝔄 z) A' (A z) hA₁ hA₂ hς).linkArgument⟩)
    { config := fun b _ ↦ hW b.1 b.2
      fluctuation := fun b hb ↦ hy b (bondsIn_mono (AreSmallOld.secondSetting_X_subset_firstSetting_X hY) hb)
      inner := h₁
      outer := fun b _ ↦ hH b.1 b.2
      exponent := h₂' }
  exact ⟨{ config := fun b _ ↦ hW b.1 b.2, move := h₇, exponent := h₈ }, h₅, h₆⟩

/-- **The profile of the second link at a pair of an argument** (Core, `lem:factor-field`(ii), `eq:boundary-field-condition`, `prop:boundary-fields`, `lem:chain-link`): the move of the pair and the boundary fields of a point of the chain with the properties of the first two links have the profile of the layers. -/
theorem OperationSetting.IsLinkPoint.hasProfile {Cb b₀ : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {q : PairSize} {P : PairData S.Φ.D₀.toSeqDom N} {F : BaseForms N S.Φ.D₀.toSeqDom} (hP : S.IsMember q Cb 𝒟 Yp fc P F) (hR : 8 ≤ C.R n) (hc : 0 ≤ c) (hc' : 15 * c ≤ K.cb) (hD : D ∈ 𝒟)
    (hm : S.IsLinkMaps fc D ν ε t tΛ m) {W : Config N C.size} {form 𝔄 : Form1 N C.size} {g₀ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {u : S.A.TermPiecePoint} {s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} (hu : S.IsLinkPoint fc D ν m b₀ ε t tΛ τ₀ ς ⟨W, form, g₀⟩ g 𝔄 u s)
    (hform : form = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom P.X) F.base)) (hW : W = expMul (C.spacing 0 : ℂ) form (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) (h𝔄 : 𝔄 = logForm (S := C.toScales) W (P.Ub.cast S.Φ.D₀.size_eq_N0.symm))
    (hlink : ∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X, m.𝒜₂ (m.secondData D ⟨W, form, g₀⟩ g 𝔄 (u.outerPieceArguments D s)) b.1 b.2 =
      movedForm (C.spacing 0) (scaleForm (fun x ↦ (m.χ₂ x : ℂ)) (m.secondData D ⟨W, form, g₀⟩ g 𝔄 (u.outerPieceArguments D s)).outer) (movedForm (C.spacing 0) (m.secondData D ⟨W, form, g₀⟩ g 𝔄 (u.outerPieceArguments D s)).inner (m.secondData D ⟨W, form, g₀⟩ g 𝔄 (u.outerPieceArguments D s)).fluctuation) b.1 b.2) :
    S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.Φ.ρ.ρ₀ K.cb 𝔄 (u.outerPieceArguments D s) (m.secondData D ⟨W, form, g₀⟩ g 𝔄 (u.outerPieceArguments D s)) m.χ₂ (m.𝒜₂ (m.secondData D ⟨W, form, g₀⟩ g 𝔄 (u.outerPieceArguments D s))) := by
  obtain ⟨-, h₂, -, h₄⟩ := hP.move hR hc hc' hD (W₀ := W) (𝔄₀ := 𝔄) (by rw [hW, hform]) h𝔄
  exact {
    cutoff := hm.cutoff
    boundary_cutoff := hm.boundary_cutoff
    link_move := hlink
    move_le := h₄
    move_norm_le := fun b _ ↦ (h₂ b).2.1
    first_le := hu.first_le
    second_le := hu.second_le }

/-- **The second link at the real centre** (Core, `lem:third-exists`, `prop:second-configuration`, its last sentence): if the gauge field with vanishing fields is an argument of both links, and the transformations of its two bases have values in `G`, then the maps of the links give real values there, and the vanishing fields have the profile of the layers. -/
theorem OperationSetting.IsLinkMaps.exists_centre (hm : S.IsLinkMaps fc D ν ε t tΛ m) (hρ : ∀ i, 0 ≤ S.Φ.ρ.ρ₀ i) (hς : C.M * ς ≤ ν.ϑ₄) {e C₂₈ C₄₀ : ℝ} {gc₀ gc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hgc : ∀ x, gc₀ x ∈ G.carrier ∧ gc x ∈ G.carrier) {B₀ : FlowBase N C.toScales} (hB₀ : B₀ = ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩)
    (hA₁ : S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t τ₀ ε ν.ϑ₁ B₀ 0 0 (S.A.centre.chainOf S.ξ.treated fc).arguments)
    (hA₂ : S.A.h𝒳.IsSecondArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ tΛ (ν.C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ς B₀ gc 0 (S.A.centre.chainOf S.ξ.treated fc).arguments (m.firstGauge D B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃))
    {J : LinkArgument N C.toScales} {h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hJ : J = m.secondData D B₀ gc 0 (S.A.centre.chainOf S.ξ.treated fc).arguments) (hh : h = m.secondTransform D B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments)
    (hO : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl e C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ t τ₀ ς B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments m.h₀ m.v m.A₀ m.θ
      (S.t.1.label.referenceTransform (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box (S.A.centre.chainOf S.ξ.treated fc).arguments.config) (m.firstForm B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃) (m.firstGauge D B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃) m.χ₂ J h (m.𝒜₂ J) (m.E₂ J) (m.υ₂ J) (m.y₂ (m.secondFlow J)) (m.g₂ (m.secondFlow J)) (S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂ J h))
    (hI : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ ς B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments (m.firstForm B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃) (m.firstGauge D B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃) J)
    (hF : S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν D.Y₂ (S.A.centre.chainOf S.ξ.treated fc).base C₄₀ t τ₀ ς m.v m.A₀ B₀ (m.𝒜₂ J) (m.E₂ J) (m.y₂ (m.secondFlow J)) h)
    (hl : ∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X, m.𝒜₂ J b.1 b.2 = movedForm (C.spacing 0) (scaleForm (fun x ↦ (m.χ₂ x : ℂ)) J.outer) (movedForm (C.spacing 0) J.inner J.fluctuation) b.1 b.2)
    (hN : S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) K.m.Cfl K.m.Cl e (2 * K.m.cg) 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃ h) :
    ∃ (Bc : FlowBase N C.toScales) (yc₃ 𝒜c yc₂ : Form1 N C.size) (Jc : LinkArgument N C.toScales) (Ec : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales) (uc₀ kc₃ hc υc gc₂ kc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl e C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ t τ₀ ς Bc 0 (S.A.centre.chainOf S.ξ.treated fc).arguments m.h₀ m.v m.A₀ m.θ uc₀ yc₃ kc₃ m.χ₂ Jc hc 𝒜c Ec υc yc₂ gc₂ kc₂ ∧
      S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ ς Bc 0 (S.A.centre.chainOf S.ξ.treated fc).arguments yc₃ kc₃ Jc ∧
      (kc₂ = fun x ↦ hc (SmallFieldBlocks.bc (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D'.toDomSeq x) * υc (SmallFieldBlocks.bc (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D'.toDomSeq x) * (gc₂ x)⁻¹) ∧ (∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X, Jc.config b.1 b.2 ∈ G.carrier ∧ yc₂ b.1 b.2 ∈ G.lie) ∧ (∀ y ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, kc₂ y ∈ G.carrier) ∧
      S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.Φ.ρ.ρ₀ K.cb 0 (S.A.centre.chainOf S.ξ.treated fc).arguments Jc m.χ₂ 𝒜c ∧
      S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν D.Y₂ (S.A.centre.chainOf S.ξ.treated fc).base C₄₀ t τ₀ ς m.v m.A₀ Bc 𝒜c Ec yc₂ hc ∧
      Bc.config = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig ∧ Bc.form = 0 ∧ S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) K.m.Cfl K.m.Cl e (2 * K.m.cg) 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃ hc := by
  have hU : ∀ (μ : Fin 4) (x : Site C.size), (S.A.centre.chainOf S.ξ.treated fc).base.toConfig μ x ∈ G.carrier := fun μ x ↦ GField.isGField_toConfig _ μ x
  have hz : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := G.zero_mem_lie
  obtain ⟨-, -, -, -, h₅, h₆⟩ := hm.secondMap.real B₀ gc 0 (S.A.centre.chainOf S.ξ.treated fc).arguments ⟨τ₀, ς, 0, hA₁, hA₂, hς⟩ (fun b _ ↦ by rw [hB₀]; exact hU b.1 b.2) (fun x _ ↦ by rw [hB₀]; exact (hgc x).1) (fun x _ ↦ (hgc x).2) (fun _ _ ↦ ⟨hz, hz⟩) (fun _ _ ↦ hz) J h hJ hh
  have hp (x : Site C.size) : 0 ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := mul_nonneg K.hcb.le (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _) (hρ _))
  have hJo : J.outer = 0 := by rw [hJ]; exact AdF1_zero (fun x ↦ (m.firstGauge D B₀ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃ x)⁻¹)
  refine ⟨B₀, _, _, _, J, _, _, _, h, _, _, _, hO, hI, funext fun _ ↦ rfl, fun b hb ↦ ⟨?_, h₅ b hb⟩, h₆, {
    cutoff := hm.cutoff
    boundary_cutoff := hm.boundary_cutoff
    link_move := hl
    move_le := fun x _ ↦ unitNorm_zero.le.trans (hp x)
    move_norm_le := fun b _ ↦ ?_
    first_le := fun x _ _ ↦ ?_
    second_le := fun x _ _ ↦ ?_ }, hF, by rw [hB₀], by rw [hB₀], hN⟩
  · rw [hJ]
    change B₀.config b.1 b.2 ∈ G.carrier
    rw [hB₀]
    exact hU b.1 b.2
  · change C.spacing 0 * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ _
    rw [norm_zero, mul_zero]
    exact hp b.2
  · change unitNorm _ (0 : Form1 N C.size) _ x + LocalisedSetting.unitHolder _ _ _ (0 : Form1 N C.size) x ≤ _
    rw [unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
    exact hp x
  · rw [hJo, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
    exact hp x

end Point

/-- **The second link along the family of an argument** (Core, `prop:membership-operation`, `prop:second-configuration`, `prop:boundary-fields`, `lem:third-exists`): let `m` be the maps of the first two links of a stage, with the bases, the moves, and the first frames `F₃` of the family of an argument, as `forSmall_argumentLinks` gives them. Then the points `v` of the chain over the family, whose second frame has near the boundary of `Y₁` the transformation `k₂` of the second link where the third field is not zero, have the second link of the clause `second` of `StepFrame.IsPointFamily`, for all parameters of the pieces. The bound `ϑ₀` of the numbers `t` and `τ₀` is chosen before the numbers `ν` of the links. The constants `C₂₈` and `C₄₀` of the operation are at least numbers which are chosen before them. -/
theorem forSmall_secondClause [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ ϑ₀ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₀ K) ∧ ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (Cs : OperationConstants G B → ℝ → ℝ) {b₀ : OperationConstants G B → ℝ}, (∀ K, 16 ≤ b₀ K) →
    ∃ (m₀ e₁ : ℕ) (ε₀ : ℝ) (Cr C₄₀ : OperationConstants G B → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₁ ≤ K.e → K.nb.ε ≤ ε₀ → (ν K.sizeFree).C₂₈ ≤ K.m.C₂₈ → C₄₀ K.sourceFree ≤ K.m.C₄₀ →
      ∀ Cb : ℝ, 0 ≤ Cb → Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 15 * c ≤ K.cb → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), C.M * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (ν K.sizeFree).ϑ₄ →
          ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
          ∀ D ∈ 𝒟, ∀ (t tΛ τ₀ : ℝ), t ≤ ϑ₀ K → 0 ≤ tΛ → τ₀ ≤ ϑ₀ K → ∀ m : S.LinkMaps, m.Zr₂.radius = B.Kd.Cd * K.nb.ε → S.IsLinkMaps fc D (ν K.sizeFree) (Cb * S.Φ.ρ.ρ₁ n) t tΛ m →
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) t →
            S.A.h𝒳.IsSecondCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t tΛ →
          ∀ gc₀ gc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, gc₀ x ∈ G.carrier ∧ gc₂ x ∈ G.carrier) → (∀ x, ‖(gc₀ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀ ∧ ‖(gc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀) →
            (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr τ₀ ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩ →
            (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ τ₀ ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₂⟩ →
          ∀ (W : ℂ → Config N C.size) (form 𝔄 : ℂ → Form1 N C.size) (g₀ g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (F₃ : ℂ → ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size),
            S.IsLinkFamily fc D (ν K.sizeFree) m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) Yp Pz Fz W form 𝔄 g₀ g₂ F₃ →
          ∀ v : ℂ → S.A.TermPiecePoint, (∀ z, (v z).f = fc) → (∀ z, (v z).F = S.firstFrame Yp (Pz z) (Fz z)) → (∀ z, (v z).frame₃ D = F₃ z) →
          ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
            (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ siteNbhd D.Y₁ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)), x ∈ siteNbhd D.Y₁ᶜ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
              ∀ μ, Ad (S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂
                (m.secondData D ⟨W (y * Complex.I), form (y * Complex.I), g₀ (y * Complex.I)⟩ (g₂ (y * Complex.I)) (𝔄 (y * Complex.I)) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))))
                (m.secondTransform D ⟨W (y * Complex.I), form (y * Complex.I), g₀ (y * Complex.I)⟩ (𝔄 (y * Complex.I)) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I)))) x)⁻¹ (((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁ μ x) = Ad (((v (y * Complex.I)).pieceFrames D (pieceParameterLine s (y * Complex.I))).second.gauge x)⁻¹ (((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁ μ x)) →
            ∃ (Zr : MinimiserCentre G C.toScales) (h₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
              (v₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size) (θ χ₂ : Site C.size → ℝ) (B₀ : ℂ → FlowBase N C.toScales) (𝔄₁ y₃ 𝒜 y₂ : ℂ → Form1 N C.size) (J : ℂ → LinkArgument N C.toScales)
              (E : ℂ → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales) (u₀ k₃ h υ gJ k₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
            -- the gauges and the form of the boxes, and the transformation `k₂`, are those of the maps
            (h₀ = m.h₀ ∧ v₀ = m.v ∧ A₀ = m.A₀ ∧ ∀ z, k₂ z = S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂
              (m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z))) (m.secondTransform D ⟨W z, form z, g₀ z⟩ (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)))) ∧
            let 𝔖 := S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)
            let Q := fun z ↦ S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ t τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) (B₀ z) (𝔄₁ z)
              ((v z).outerPieceArguments D (pieceParameterLine s z)) h₀ v₀ A₀ θ (u₀ z) (y₃ z) (k₃ z) χ₂ (J z) (h z) (𝒜 z) (E z) (υ z) (y₂ z) (gJ z) (k₂ z)
            let I := fun z ↦ S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) (B₀ z) (𝔄₁ z) ((v z).outerPieceArguments D (pieceParameterLine s z)) (y₃ z) (k₃ z) (J z)
            (0 ≤ Zr.bound ∧ Zr.bound * Zr.radius ≤ flowGaugeRadius B.hr B.hG B.L ∧ 𝔖.IsReferenceCentre S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict 𝔖.X (S.A.centre.chainOf S.ξ.treated fc).base) Zr) ∧ (∀ z, k₂ z = fun x ↦ h z (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * υ z (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * (gJ z x)⁻¹) ∧
            (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), Q z ∧ I z ∧ (v z).F.pairConfig = expMul (C.spacing 0 : ℂ) (𝔄₁ z) (J z).config ∧ (J z).form = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom p.X) (Fz z).base)) ∧
              𝔖.IsHolomorphicAt (fun z ↦ (⟨(J z).toFlowBase, 𝒜 z, E z⟩ : FlowArgument N C.toScales)) (y * Complex.I) ∧
              (∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun z ↦ y₂ z b.1 b.2) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄₁ z b.1 b.2) (y * Complex.I)) ∧ (∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun z ↦ (k₂ z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))) ∧
            (∀ y ∈ Set.Icc (-1 : ℝ) 1, S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.Φ.ρ.ρ₀ K.cb (𝔄₁ (y * Complex.I)) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))) (J (y * Complex.I)) χ₂ (𝒜 (y * Complex.I)) ∧
              S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν D.Y₂ (S.A.centre.chainOf S.ξ.treated fc).base K.m.C₄₀ t τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) v₀ A₀ (B₀ (y * Complex.I)) (𝒜 (y * Complex.I)) (E (y * Complex.I)) (y₂ (y * Complex.I)) (h (y * Complex.I)) ∧
              S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (2 * K.m.cg) (𝔄₁ (y * Complex.I)) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₃ (h (y * Complex.I)) ∧
              ∀ x ∈ siteNbhd D.Y₁ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)), x ∈ siteNbhd D.Y₁ᶜ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) → ∀ μ, Ad (k₂ (y * Complex.I) x)⁻¹ (((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁ μ x) = Ad (((v (y * Complex.I)).pieceFrames D (pieceParameterLine s (y * Complex.I))).second.gauge x)⁻¹ (((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).form₁ μ x)) ∧
            (∀ᶠ x : ℝ in 𝓝 0, Q x ∧ (∀ b ∈ bondsIn 𝔖.X, (J x).config b.1 b.2 ∈ G.carrier ∧ y₂ x b.1 b.2 ∈ G.lie ∧ 𝔄₁ x b.1 b.2 ∈ G.lie) ∧ ∀ y ∈ 𝔖.Y, k₂ x y ∈ G.carrier) ∧
            ∃ (Bc : FlowBase N C.toScales) (yc₃ 𝒜c yc₂ : Form1 N C.size) (Jc : LinkArgument N C.toScales) (Ec : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales) (uc₀ kc₃ hc υc gc₂ kc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
              S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ t τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) Bc 0
                (S.A.centre.chainOf S.ξ.treated fc).arguments h₀ v₀ A₀ θ uc₀ yc₃ kc₃ χ₂ Jc hc 𝒜c Ec υc yc₂ gc₂ kc₂ ∧
              S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) Bc 0 (S.A.centre.chainOf S.ξ.treated fc).arguments yc₃ kc₃ Jc ∧
              (kc₂ = fun x ↦ hc (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * υc (SmallFieldBlocks.bc 𝔖.D'.toDomSeq x) * (gc₂ x)⁻¹) ∧ (∀ b ∈ bondsIn 𝔖.X, Jc.config b.1 b.2 ∈ G.carrier ∧ yc₂ b.1 b.2 ∈ G.lie) ∧ (∀ y ∈ 𝔖.Y, kc₂ y ∈ G.carrier) ∧
              S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.Φ.ρ.ρ₀ K.cb 0 (S.A.centre.chainOf S.ξ.treated fc).arguments Jc χ₂ 𝒜c ∧
              S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν D.Y₂ (S.A.centre.chainOf S.ξ.treated fc).base K.m.C₄₀ t τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) v₀ A₀ Bc 𝒜c Ec yc₂ hc ∧
              Bc.config = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig ∧ Bc.form = 0 ∧ S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (2 * K.m.cg) 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃ hc := by
  obtain ⟨c₀, hc₀, H₂⟩ := AreSmallOld.exists_centreArguments (G := G) B.hr B.L
  refine ⟨fun K ↦ min c₀ K.m.ϑ, fun K ↦ lt_min hc₀ K.hlink.pos, fun ν Cs {b₀} hb₀ ↦ ?_⟩
  obtain ⟨C₄₀, H₁⟩ := exists_secondPoint B ν
  obtain ⟨m₁, e₁, ε₁, hε₁, H₃⟩ := forSmall_linkFamily B ν Cs
  obtain ⟨m₂, e₂, ε₂, hε₂, H₄⟩ := forSmall_linkReal B ν Cs
  obtain ⟨Cr, H₅⟩ := forSmall_areBoxFieldsDefined B
  have hcF : 0 < flowGaugeRadius B.hr B.hG B.L := flowGaugeRadius_pos B.hr B.hG B.L
  have hd₀ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
  refine ⟨max m₁ m₂, max e₁ e₂, min (min ε₁ ε₂) (flowGaugeRadius B.hr B.hG B.L / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1))), Cr, C₄₀, lt_min (lt_min hε₁ hε₂) (div_pos hcF hd₀), fun K hmc he hε hC₂₈ hC₄₀ Cb hCb hCr T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hτ : 0 < 1 / (16 * c) := by positivity
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hb₁ : 1 ≤ b₀ K := (by norm_num : (1 : ℝ) ≤ 16).trans (hb₀ K)
  have G₃ := H₃ K ((le_max_left m₁ m₂).trans hmc) ((le_max_left e₁ e₂).trans he) (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) Cb hCb T f c ϖ hf h₁ h₂ h₃
  have G₄ := H₄ K ((le_max_right m₁ m₂).trans hmc) ((le_max_right e₁ e₂).trans he) (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) Cb hCb T f c ϖ hf h₁ h₂ h₃
  have G₅ := H₅ K Cb hCr T f c ϖ hf hϖ h₁ h₂ h₃
  refine (((G₃.and G₄).and G₅).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8)).mono fun a C hall n S hMς 𝒟 Yp fc p Pz Fz hArg D hD t tΛ τ₀ htϑ htΛ hτϑ m hr₂ hlm hZ hZ₂ gc₀ gc₂ hgc hgc' hself₁ hself₂ W form 𝔄 g₀ g₂ F₃ hLF v hvf hvF hv₃ s hs hgauge ↦ ?_
  obtain ⟨⟨⟨g₃, g₄⟩, g₅⟩, hpos, hsm, -, -, hRw⟩ := hall
  -- the numbers
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hR : 8 ≤ C.R n := hRw n hn
  have hρ₀ (i : ℕ) : 0 < S.Φ.ρ.ρ₀ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1 hf₀
  have hρ₁ (i : ℕ) : 0 < S.Φ.ρ.ρ₁ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have hρ₀' : S.Φ.ρ.ρ₀ n ≤ 1 / (16 * c) := by
      rw [S.hρ]
      exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ c * (1 / (16 * c)) := mul_le_mul_of_nonneg_left hρ₀' hc.le
    have k₂ : c * (1 / (16 * c)) = 1 / 16 := by field_simp
    linarith only [k₁, k₂]
  have hε' : 0 ≤ Cb * S.Φ.ρ.ρ₁ n := mul_nonneg hCb (hρ₁ n).le
  have hdom : S.t.1.label.AreConfigDomains S.ξ.treated S.t.1.label.linkSupport D.Y₂ D.Y₃ := hArg.areConfigDomains hR hD
  have hX : p.X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)) := hArg.set
  have hτm : τ₀ ≤ K.m.ϑ := hτϑ.trans (min_le_right _ _)
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx₀ : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hU (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [hvF z, (S.pair_firstFrame Yp (Pz z) (Fz z)).1, Config.cast_cast, Config.cast_rfl]
  -- the members of the family, and the points over them
  have hmem {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : S.IsMember .strict Cb 𝒟 Yp fc (Pz (y * Complex.I)) (Fz (y * Complex.I)) := hArg.isMember hc.le hcρ hy
  have hmemz {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), S.IsMember .large Cb 𝒟 Yp fc (Pz z) (Fz z) := hArg.eventually_isMember hc hcρ (fun i _ ↦ hρ₀ i) (fun i _ ↦ hρ₁ i) hy
  have hline {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), pieceParameterLine s z ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) :=
    (continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun i ↦ (analyticAt_pieceParameterLine s ((y : ℂ) * Complex.I) j i).continuousAt).eventually (isOpen_ball.mem_nhds (pieceParameterLine_mem_ball hs hy))
  have hpoint {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ s' ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
      S.IsLinkPoint fc D (ν K.sizeFree) m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) (v z) s' :=
    (hLF.point y hy).mono fun z hz ↦ hz (v z) (hvF z) (hvf z) (hv₃ z)
  have hkey {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) := ((hpoint hy).and ((hline hy).and (hLF.gauge_le y hy))).mono fun z hz ↦ by
    obtain ⟨A', hA₁⟩ : ∃ A' : Form1 N C.size, S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t τ₀ (Cb * S.Φ.ρ.ρ₁ n) (ν K.sizeFree).ϑ₁ ⟨W z, form z, g₀ z⟩ (𝔄 z) A' ((v z).outerPieceArguments D (pieceParameterLine s z)) := (hz.1 (pieceParameterLine s z) hz.2.1).firstArgument
    exact H₁ K hC₂₈ hC₄₀ S hArg.toIsArgumentChain hR D hD hε' htΛ hlm hZ hZ₂ hMς (B₀ := ⟨W z, form z, g₀ z⟩) (g := g₂ z) (𝔄 := 𝔄 z) (A' := A') (A := (v z).outerPieceArguments D (pieceParameterLine s z)) hA₁ (hz.1 (pieceParameterLine s z) hz.2.1).secondArgument hz.2.2
  have hJform (z : ℂ) : form z = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom p.X) (Fz z).base) := by
    rw [hLF.form_eq z, (hArg.fixed z).2.2.1]
  -- the first field is holomorphic, and real at the real members
  have hfirst {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ ((v z).outerPieceArguments D (pieceParameterLine s z)).form₃ μ x) (y * Complex.I) := by
    have hF := S.analyticAt_firstField hArg.toIsArgumentChain hR (X := p.X) hX (p := Pz) (F := Fz) (e₀ := (y : ℂ) * Complex.I)
      ((hmemz hy).mono fun z hz μ x ↦ by
        obtain ⟨-, -, k₃, k₄⟩ := hz.forms rfl rfl rfl
        have k₅ := congrFun (congrFun k₄ μ) (x.cast S.Φ.D₀.size_eq_N0.symm)
        rw [Config.cast_apply_cast] at k₅
        rw [k₅]
        exact expMul_mem_complexified B.hG (fun μ x ↦ G.carrier_le_complexified (GField.isGField_toConfig _ μ x)) (fun μ x ↦ (k₃ μ x).1) μ _)
      (hArg.analytic y hy).1 (hArg.analytic y hy).2.1 (hArg.analytic y hy).2.2.K (hArg.analytic y hy).2.2.ψ (g₅ n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) (hmem hy)) hD
      ((hpoint hy).mono fun z hz s' hs' ↦ by
        have k₁ := (hz s' hs').first 1 le_rfl hb₁
        rwa [hvF z] at k₁)
      (s := fun z ↦ pieceParameterLine s z) (pieceParameterLine_mem_ball hs hy) (fun j i ↦ analyticAt_pieceParameterLine s _ j i) μ x
    refine hF.congr (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [← hvF z]
    rfl
  obtain ⟨A₀', hA₀'⟩ : ∃ A' : Form1 N C.size, S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t τ₀ (Cb * S.Φ.ρ.ρ₁ n) (ν K.sizeFree).ϑ₁ ⟨W (((0 : ℝ) : ℂ) * Complex.I), form (((0 : ℝ) : ℂ) * Complex.I), g₀ (((0 : ℝ) : ℂ) * Complex.I)⟩ (𝔄 (((0 : ℝ) : ℂ) * Complex.I)) A' ((v (((0 : ℝ) : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine s (((0 : ℝ) : ℂ) * Complex.I))) := ((hpoint h0).self_of_nhds (pieceParameterLine s (((0 : ℝ) : ℂ) * Complex.I)) (pieceParameterLine_mem_ball hs h0)).firstArgument
  have hA₂' : S.A.h𝒳.IsSecondArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ tΛ ((ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (32000 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨W (((0 : ℝ) : ℂ) * Complex.I), form (((0 : ℝ) : ℂ) * Complex.I), g₀ (((0 : ℝ) : ℂ) * Complex.I)⟩ (g₂ (((0 : ℝ) : ℂ) * Complex.I)) (𝔄 (((0 : ℝ) : ℂ) * Complex.I)) ((v (((0 : ℝ) : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine s (((0 : ℝ) : ℂ) * Complex.I)))
      (m.firstGauge D ⟨W (((0 : ℝ) : ℂ) * Complex.I), form (((0 : ℝ) : ℂ) * Complex.I), g₀ (((0 : ℝ) : ℂ) * Complex.I)⟩ (𝔄 (((0 : ℝ) : ℂ) * Complex.I)) ((v (((0 : ℝ) : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine s (((0 : ℝ) : ℂ) * Complex.I))).form₃) := ((hpoint h0).self_of_nhds (pieceParameterLine s (((0 : ℝ) : ℂ) * Complex.I)) (pieceParameterLine_mem_ball hs h0)).secondArgument
  have hτ₀ : 0 ≤ τ₀ := hA₀'.nonneg
  -- the first configuration and the second field, then the second link, are holomorphic
  have hholo {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) := by
    obtain ⟨k₁, k₂, -, k₄⟩ := g₃ n S 𝒟 Yp fc hArg.toIsArgumentChain D hD (b₀ K) t tΛ τ₀ (hb₀ K) htΛ hτ₀ m hlm hZ (e₀ := (y : ℂ) * Complex.I) W form 𝔄 g₀ g₂ v (fun z ↦ pieceParameterLine s z) (hpoint hy) (pieceParameterLine_mem_ball hs hy) (fun j i ↦ analyticAt_pieceParameterLine s _ j i)
      (fun μ x ↦ by
        simp only [hU, Config.cast_apply_eq]
        exact (hArg.analytic y hy).1 μ _)
      (fun μ x ↦ ((hLF.analytic y hy).1 μ x).2.1) (fun μ x ↦ ((hLF.analytic y hy).1 μ x).2.2) (hfirst hy)
    exact hlm.analyticAt_second hdom.enlargeSites_subset hτm hMς (z₀ := (y : ℂ) * Complex.I) (B₀ := fun z ↦ ⟨W z, form z, g₀ z⟩) (g := g₂) (𝔄 := 𝔄) (A := fun z ↦ (v z).outerPieceArguments D (pieceParameterLine s z))
      (((hpoint hy).and (hline hy)).mono fun z hz ↦ ⟨(hz.1 (pieceParameterLine s z) hz.2).firstArgument, (hz.1 (pieceParameterLine s z) hz.2).secondArgument⟩)
      (fun μ x ↦ ((hLF.analytic y hy).1 μ x).2.1) (fun μ x ↦ ((hLF.analytic y hy).1 μ x).2.2) (hfirst hy) k₄ k₁ k₂
  refine ⟨m.Zr₂, m.h₀, m.v, m.A₀, m.θ, m.χ₂, fun z ↦ ⟨W z, form z, g₀ z⟩, 𝔄, fun z ↦ m.firstForm ⟨W z, form z, g₀ z⟩ (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)).form₃, fun z ↦ m.𝒜₂ (m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z))),
    fun z ↦ m.y₂ (m.secondFlow (m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)))), fun z ↦ m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)),
    fun z ↦ m.E₂ (m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z))), fun z ↦ S.t.1.label.referenceTransform (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box ((v z).outerPieceArguments D (pieceParameterLine s z)).config,
    fun z ↦ m.firstGauge D ⟨W z, form z, g₀ z⟩ (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)).form₃, fun z ↦ m.secondTransform D ⟨W z, form z, g₀ z⟩ (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)),
    fun z ↦ m.υ₂ (m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z))), fun z ↦ m.g₂ (m.secondFlow (m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z)))),
    fun z ↦ S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂ (m.secondData D ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z))) (m.secondTransform D ⟨W z, form z, g₀ z⟩ (𝔄 z) ((v z).outerPieceArguments D (pieceParameterLine s z))), ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩, ?_, fun z ↦ funext fun _ ↦ rfl, fun y hy ↦ ⟨?_, hholo hy |>.1, fun b hb ↦ ⟨(hholo hy).2.1 b hb, ((hLF.analytic y hy).1 b.1 b.2).2.2⟩, (hholo hy).2.2⟩, fun y hy ↦ ⟨?_, ?_, ?_, fun x hx hx' ↦ hgauge y hy x hx hx'⟩, ?_, ?_⟩
  · -- the polydisc of the centre
    have hbd : m.Zr₂.bound = B.Kd.B₆ := by rw [hZ₂.isReferenceCentre.bound_eq, K.hνZ.2.2, K.hKd]
    have hB₆ : 0 ≤ B.Kd.B₆ := by
      rw [← hbd, hZ₂.isReferenceCentre.bound_eq]
      exact K.hν.2.2.2.1
    rw [hbd, hr₂]
    refine ⟨hB₆, ?_, hZ₂.isReferenceCentre⟩
    have k₁ : K.nb.ε * ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1)) ≤ flowGaugeRadius B.hr B.hG B.L := (le_div_iff₀ hd₀).1 (hε.trans (min_le_right _ _))
    have k₂ : B.Kd.B₆ * B.Kd.Cd ≤ (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by
      have k₃ : B.Kd.B₆ * B.Kd.Cd ≤ |B.Kd.B₆| * |B.Kd.Cd| := (le_abs_self _).trans (abs_mul _ _).le
      have k₄ : 0 ≤ |B.Kd.B₆| := abs_nonneg _
      have k₅ : 0 ≤ |B.Kd.Cd| := abs_nonneg _
      linarith only [k₃, k₄, k₅, mul_add (|B.Kd.B₆| + 1) |B.Kd.Cd| 1, add_mul |B.Kd.B₆| 1 |B.Kd.Cd|]
    have k₃ : K.nb.ε * (B.Kd.B₆ * B.Kd.Cd) ≤ K.nb.ε * ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1)) := mul_le_mul_of_nonneg_left k₂ hε₀.le
    linarith only [k₁, k₃, mul_assoc B.Kd.B₆ B.Kd.Cd K.nb.ε, mul_comm K.nb.ε (B.Kd.B₆ * B.Kd.Cd)]
  · -- the output and the input near the point
    filter_upwards [hkey hy, hpoint hy, hline hy] with z hz hzp hzl
    obtain ⟨-, k₁, k₂, -, -⟩ := hz
    obtain ⟨A', hA₁⟩ : ∃ A' : Form1 N C.size, S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t τ₀ (Cb * S.Φ.ρ.ρ₁ n) (ν K.sizeFree).ϑ₁ ⟨W z, form z, g₀ z⟩ (𝔄 z) A' ((v z).outerPieceArguments D (pieceParameterLine s z)) := (hzp (pieceParameterLine s z) hzl).firstArgument
    exact ⟨k₁, k₂, hA₁.config_eq, hJform z⟩
  · -- the profile
    exact OperationSetting.IsLinkPoint.hasProfile (hmem hy) hR hc.le hc' hD hlm ((hpoint hy).self_of_nhds (pieceParameterLine s (y * Complex.I)) (pieceParameterLine_mem_ball hs hy)) (hLF.form_eq _) (hLF.config_eq _) (hLF.move_eq _) (hkey hy).self_of_nhds.2.2.2.2.1
  · exact (hkey hy).self_of_nhds.2.2.2.1
  · exact (hkey hy).self_of_nhds.2.2.2.2.2
  · -- the real members
    filter_upwards [hLF.real, hArg.real, hx₀.eventually (hpoint h0), hx₀.eventually (hline h0), hx₀.eventually (hmemz h0), hx₀.eventually (hkey h0)] with x hx hxr hxp hxl hxm hxk
    have hxu : S.IsLinkPoint fc D (ν K.sizeFree) m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨W x, form x, g₀ x⟩ (g₂ x) (𝔄 x) (v x) (pieceParameterLine s x) := hxp (pieceParameterLine s x) hxl
    have hpU : ∀ (μ : Fin 4) (w : Site C.size), (v x).F.pairConfig μ w ∈ G.carrier := fun μ w ↦ by
      rw [hU, Config.cast_apply_eq]
      exact (hxr.1 μ _).1
    have h₃ : ∀ (μ : Fin 4) (w : Site C.size), ((v x).outerPieceArguments D (pieceParameterLine s x)).form₃ μ w ∈ G.lie := fun μ w ↦ by
      obtain ⟨k₁, k₂⟩ := hxu.first 1 le_rfl hb₁
      rw [hvF x] at k₁ k₂
      have k₃ := S.firstField_mem_lie hArg.toIsArgumentChain hR (X := p.X) hX (p := Pz x) (F := Fz x) hxr.1 hxr.2 (g₅ n S 𝒟 Yp fc .large (Pz x) (Fz x) hxm) hD (s := pieceParameterLine s x) (pieceParameterLine_im s x) k₁.of_shrink k₂ μ w
      rw [← hvF x] at k₃
      exact k₃
    obtain ⟨-, -, -, h₂'⟩ := g₄ n S 𝒟 Yp fc hArg.toIsArgumentChain D hD (b₀ K) t tΛ τ₀ hb₁ htΛ hτ₀ m hlm hZ (W x) (form x) (𝔄 x) (g₀ x) (g₂ x) (v x) (pieceParameterLine s x) hxu (pieceParameterLine_im s x) hpU (fun μ w ↦ (hx.1 μ w).2.1) (fun w ↦ (hx.2 w).1) (fun μ w ↦ (hx.1 μ w).2.2) h₃
    obtain ⟨A', hA₁⟩ : ∃ A' : Form1 N C.size, S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t τ₀ (Cb * S.Φ.ρ.ρ₁ n) (ν K.sizeFree).ϑ₁ ⟨W x, form x, g₀ x⟩ (𝔄 x) A' ((v x).outerPieceArguments D (pieceParameterLine s x)) := hxu.firstArgument
    obtain ⟨-, -, -, -, k₅, k₆⟩ := hlm.secondMap.real ⟨W x, form x, g₀ x⟩ (g₂ x) (𝔄 x) ((v x).outerPieceArguments D (pieceParameterLine s x)) ⟨τ₀, _, A', hA₁, hxu.secondArgument, hMς⟩ (fun b _ ↦ (hx.1 b.1 b.2).2.1) (fun w _ ↦ (hx.2 w).1) (fun w _ ↦ (hx.2 w).2)
      (fun b _ ↦ ⟨(hx.1 b.1 b.2).2.2, h₃ b.1 b.2⟩) (fun b _ ↦ h₂' b.1 b.2) _ _ rfl rfl
    exact ⟨hxk.2.1, fun b hb ↦ ⟨(hx.1 b.1 b.2).2.1, k₅ b hb, (hx.1 b.1 b.2).2.2⟩, k₆⟩
  · -- the real centre
    have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
      rw [S.h𝔫]
      exact S.hmin.usesMinimiserConstants B.hr B.hG
    have hr𝔫 : S.A.𝔫.cubeTest.r = B.r := by rw [huse.cubeTest_eq]; rfl
    have hY₂₃ : D.Y₂ ⊆ D.Y₃ := CubeGrid.unionSites_subset_unionSites.1 (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans hdom.enlargeSites_subset)
    obtain ⟨m₃, hm₃, -, hle₁⟩ := hA₀'.exists_le
    obtain ⟨m₃', m₂', -, hm₃', hm₂', -, hle₂⟩ := hA₂'.exists_le
    have hς₀ : 0 ≤ Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n := (hkey h0).self_of_nhds.1
    obtain ⟨k₁, k₂⟩ := H₂ S.hCL (𝔫 := S.A.𝔫) (ℓ := S.t.1.label) (P := S.op n) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (R := S.A.R) (s := S.A.size) (ν := K.ν) (Y := D.Y₃) (Y₂ := D.Y₂) (z := S.A.centre.box) (Zr := m.Zr) (Zr₂ := m.Zr₂) (Z := S.A.centre.chainOf S.ξ.treated fc) (A' := A₀') (g := gc₀) (g₂ := gc₂) (ϑ := (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (e₃ := 32000 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (ς := Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n)
      (k₃ := m.firstGauge D ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩ 0 (S.A.centre.chainOf S.ξ.treated fc).arguments.form₃) hr𝔫 (htϑ.trans (min_le_left _ _)) hτ₀ hε' hY₂₃ hZ hZ₂ hself₁ hself₂ hA₀'.isBoxArgument (ν K.sizeFree).pos.1.le (by linarith only [hle₁, hm₃]) hς₀ (by linarith only [hle₂, hm₃', hm₂'])
    obtain ⟨-, k₃, k₄, k₅, k₆, k₇⟩ := H₁ K hC₂₈ hC₄₀ S hArg.toIsArgumentChain hR D hD hε' htΛ hlm hZ hZ₂ hMς k₁ k₂ hgc'
    exact hlm.exists_centre (fun i ↦ (hρ₀ i).le) hMς hgc rfl k₁ k₂ rfl rfl k₃ k₄ k₅ k₆ k₇

end CoreLean.WilsonLoop
