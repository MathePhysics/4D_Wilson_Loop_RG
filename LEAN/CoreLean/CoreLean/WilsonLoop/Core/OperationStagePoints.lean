module

public import CoreLean.WilsonLoop.Core.OperationArgumentRescale
public import CoreLean.WilsonLoop.Core.OperationSecondClause
public import CoreLean.WilsonLoop.Core.OperationThirdFamily

/-!
# The points of an operation over a family of pairs

Core, `prop:membership-operation`, `def:chain-entries`, `eq:second-pair-frame`: over a family of pairs the points of the chain consist of the pair with its first frame, the component fields, the inner configuration, and the frames of the two intermediate pairs. The second frame is the one glued from the second link and the inner configuration.

* `OperationSetting.StageLinks`: the maps of the first two links of a stage with the bases along the family.
* `OperationSetting.StageLinks.IsValid`: their properties, which the rescaled family has as well (`OperationSetting.StageLinks.IsValid.rescale`).
* `OperationSetting.IsSecondFrameAt`: a frame describes the glued pair at given parameters.
* `OperationSetting.IsGoodFrame`: the third field is defined with this frame at all parameters of the pieces.
* `OperationSetting.ArePoints`: the points over the family, with a good second frame wherever there is one. They exist (`OperationSetting.exists_arePoints`).
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Cubes Label Label.TermPieceChain PairConcrete SequenceAverages SequenceIndex RetainedSmallField Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationSetting

/-- **The first two links of a stage along a family of pairs** (Core, `prop:membership-operation`): the maps of the links, the configurations and the forms of the bases, the moves of the pairs over them, the transformations of the bases, and the first frames. -/
structure StageLinks (S : OperationSetting G K T f c ϖ a C n) where
  m : S.LinkMaps
  W : ℂ → Config N C.size
  form : ℂ → Form1 N C.size
  𝔄 : ℂ → Form1 N C.size
  g₀ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  F₃ : ℂ → ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size

variable {S : OperationSetting G K T f c ϖ a C n}

/-- The links along the family `z ↦ P(rz)`. -/
def StageLinks.rescale (Λ : S.StageLinks) (r : ℝ) : S.StageLinks where
  m := Λ.m
  W := fun z ↦ Λ.W (r * z)
  form := fun z ↦ Λ.form (r * z)
  𝔄 := fun z ↦ Λ.𝔄 (r * z)
  g₀ := fun z ↦ Λ.g₀ (r * z)
  g₂ := fun z ↦ Λ.g₂ (r * z)
  F₃ := fun z ↦ Λ.F₃ (r * z)

/-- The transformation `k₂` of the second configuration at the pair `z` and the arguments `A` (Core, `prop:second-configuration`). -/
def StageLinks.secondGauge (Λ : S.StageLinks) (D : S.t.1.label.ChainDomains) (z : ℂ) (A : S.t.1.label.ChainArguments N) : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ Λ.m.𝒜₂ Λ.m.E₂ Λ.m.υ₂ Λ.m.g₂ (Λ.m.secondData D ⟨Λ.W z, Λ.form z, Λ.g₀ z⟩ (Λ.g₂ z) (Λ.𝔄 z) A) (Λ.m.secondTransform D ⟨Λ.W z, Λ.form z, Λ.g₀ z⟩ (Λ.𝔄 z) A)

omit [NeZero N] in
/-- The map `z ↦ rz` near a point. -/
private theorem tendsto_ofReal_mul (r : ℝ) (z₀ : ℂ) : Tendsto (fun z : ℂ ↦ (r : ℂ) * z) (𝓝 z₀) (𝓝 ((r : ℂ) * z₀)) :=
  (continuous_const.mul continuous_id).tendsto z₀

/-- **The links of the rescaled family** (Core, `prop:membership-operation`): for `-1 ≤ r ≤ 1` the links along `z ↦ P(rz)` are those at the points `rz`. -/
theorem IsLinkFamily.rescale {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {D : S.t.1.label.ChainDomains} {ν : LinkNumbers (N := N)} {m : S.LinkMaps} {b₀ ε t tΛ τ₀ ς : ℝ} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx}
    {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom} {W : ℂ → Config N C.size} {form 𝔄 : ℂ → Form1 N C.size} {g₀ g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {F₃ : ℂ → ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size}
    (H : S.IsLinkFamily fc D ν m b₀ ε t tΛ τ₀ ς Yp Pz Fz W form 𝔄 g₀ g₂ F₃) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    S.IsLinkFamily fc D ν m b₀ ε t tΛ τ₀ ς Yp (fun z : ℂ ↦ Pz ((r : ℂ) * z)) (fun z : ℂ ↦ Fz ((r : ℂ) * z)) (fun z : ℂ ↦ W ((r : ℂ) * z)) (fun z : ℂ ↦ form ((r : ℂ) * z)) (fun z : ℂ ↦ 𝔄 ((r : ℂ) * z)) (fun z : ℂ ↦ g₀ ((r : ℂ) * z)) (fun z : ℂ ↦ g₂ ((r : ℂ) * z)) (fun z : ℂ ↦ F₃ ((r : ℂ) * z)) where
  form_eq z := H.form_eq ((r : ℂ) * z)
  config_eq z := H.config_eq ((r : ℂ) * z)
  move_eq z := H.move_eq ((r : ℂ) * z)
  analytic y hy := by
    have h := H.analytic (r * y) (mul_mem_Icc_neg_one_one hr hy)
    rw [← ofReal_mul_mul_I r y] at h
    exact ⟨fun μ x ↦ ⟨analyticAt_rescale (h := fun z ↦ form z μ x) (h.1 μ x).1, analyticAt_rescale (h := fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (h.1 μ x).2.1, analyticAt_rescale (h := fun z ↦ 𝔄 z μ x) (h.1 μ x).2.2⟩,
      fun x ↦ ⟨analyticAt_rescale (h := fun z ↦ (g₀ z x : Matrix (Fin N) (Fin N) ℂ)) (h.2 x).1, analyticAt_rescale (h := fun z ↦ (g₂ z x : Matrix (Fin N) (Fin N) ℂ)) (h.2 x).2⟩⟩
  point y hy := by
    have h := H.point (r * y) (mul_mem_Icc_neg_one_one hr hy)
    rw [← ofReal_mul_mul_I r y] at h
    exact (tendsto_ofReal_mul r ((y : ℂ) * Complex.I)).eventually h
  gauge_le y hy := by
    have h := H.gauge_le (r * y) (mul_mem_Icc_neg_one_one hr hy)
    rw [← ofReal_mul_mul_I r y] at h
    exact (tendsto_ofReal_mul r ((y : ℂ) * Complex.I)).eventually h
  real := by
    have h₀ : Tendsto (fun x : ℝ ↦ r * x) (𝓝 0) (𝓝 0) := (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero r)
    filter_upwards [h₀.eventually H.real] with x hx
    rwa [Complex.ofReal_mul] at hx

/-- **The number `ς` can be enlarged** (Core, `eq:second-smallness`): it bounds the sources of the second link from above. -/
theorem IsLinkPoint.mono_source {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {D : S.t.1.label.ChainDomains} {ν : LinkNumbers (N := N)} {m : S.LinkMaps} {b₀ ε t tΛ τ₀ ς ς' : ℝ} {B₀ : FlowBase N C.toScales} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 : Form1 N C.size}
    {u : S.A.TermPiecePoint} {s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} (H : S.IsLinkPoint fc D ν m b₀ ε t tΛ τ₀ ς B₀ g 𝔄 u s) (h : ς ≤ ς') : S.IsLinkPoint fc D ν m b₀ ε t tΛ τ₀ ς' B₀ g 𝔄 u s :=
  { H with
    secondArgument := { H.secondArgument with
      exists_le := by
        obtain ⟨m₃, m₂, h₁, h₂, h₃, h₄, h₅⟩ := H.secondArgument.exists_le
        exact ⟨m₃, m₂, h₁, h₂, h₃, h₄, h₅.trans h⟩
      norm_le := fun b hb ↦ (H.secondArgument.norm_le b hb).trans h } }

/-- The links along a family with a larger number `ς`. -/
theorem IsLinkFamily.mono_source {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {D : S.t.1.label.ChainDomains} {ν : LinkNumbers (N := N)} {m : S.LinkMaps} {b₀ ε t tΛ τ₀ ς ς' : ℝ} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx}
    {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom} {W : ℂ → Config N C.size} {form 𝔄 : ℂ → Form1 N C.size} {g₀ g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {F₃ : ℂ → ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size}
    (H : S.IsLinkFamily fc D ν m b₀ ε t tΛ τ₀ ς Yp Pz Fz W form 𝔄 g₀ g₂ F₃) (h : ς ≤ ς') : S.IsLinkFamily fc D ν m b₀ ε t tΛ τ₀ ς' Yp Pz Fz W form 𝔄 g₀ g₂ F₃ :=
  { H with point := fun y hy ↦ (H.point y hy).mono fun _ hz u h₁ h₂ h₃ s hs ↦ (hz u h₁ h₂ h₃ s hs).mono_source h }

/-- **The properties of the links of a stage along a family of an argument** (Core, `prop:membership-operation`, `def:chain-base`(iii)): the radii of the centres, the maps, the centres of the two links, the base of the gauge field over itself, and the family. -/
structure StageLinks.IsValid (Λ : S.StageLinks) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (D : S.t.1.label.ChainDomains) (ν : LinkNumbers (N := N)) (b₀ ε t tΛ τ₀ ς : ℝ) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx)
    (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) : Prop where
  radius : Λ.m.Zr.radius = B.Kd.Cd * K.nb.ε ∧ Λ.m.Zr₂.radius = B.Kd.Cd * K.nb.ε
  maps : S.IsLinkMaps fc D ν ε t tΛ Λ.m
  first : S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Λ.m.Zr (S.A.centre.chainOf S.ξ.treated fc) t
  second : S.A.h𝒳.IsSecondCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₂ S.A.centre.box Λ.m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t tΛ
  self : ∃ gc₀ gc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, gc₀ x ∈ G.carrier ∧ gc₂ x ∈ G.carrier) ∧ (∀ x, ‖(gc₀ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀ ∧ ‖(gc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀) ∧
    (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) Λ.m.Zr τ₀ ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩ ∧
    (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) Λ.m.Zr₂ τ₀ ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₂⟩
  family : S.IsLinkFamily fc D ν Λ.m b₀ ε t tΛ τ₀ ς Yp Pz Fz Λ.W Λ.form Λ.𝔄 Λ.g₀ Λ.g₂ Λ.F₃

/-- The links of the rescaled family are valid. -/
theorem StageLinks.IsValid.rescale {Λ : S.StageLinks} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {D : S.t.1.label.ChainDomains} {ν : LinkNumbers (N := N)} {b₀ ε t tΛ τ₀ ς : ℝ} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx}
    {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom} (H : Λ.IsValid fc D ν b₀ ε t tΛ τ₀ ς Yp Pz Fz) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    (Λ.rescale r).IsValid fc D ν b₀ ε t tΛ τ₀ ς Yp (fun z : ℂ ↦ Pz ((r : ℂ) * z)) (fun z : ℂ ↦ Fz ((r : ℂ) * z)) :=
  ⟨H.radius, H.maps, H.first, H.second, H.self, H.family.rescale hr⟩

/-- The links of a stage are valid with a larger number `ς`. -/
theorem StageLinks.IsValid.mono_source {Λ : S.StageLinks} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {D : S.t.1.label.ChainDomains} {ν : LinkNumbers (N := N)} {b₀ ε t tΛ τ₀ ς ς' : ℝ} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx}
    {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom} (H : Λ.IsValid fc D ν b₀ ε t tΛ τ₀ ς Yp Pz Fz) (h : ς ≤ ς') : Λ.IsValid fc D ν b₀ ε t tΛ τ₀ ς' Yp Pz Fz :=
  ⟨H.radius, H.maps, H.first, H.second, H.self, H.family.mono_source h⟩

/-- **The frame `F` describes the glued pair at the parameters `s`** (Core, `eq:second-pair-frame`): its transformation is `k₂ v⁻¹` on the domain of the second link and `1` elsewhere, its configuration is that of the second link outside of `𝒲₂` and the inner configuration at `𝒲₂`, and its second entry is the cut current. -/
structure IsSecondFrameAt (S : OperationSetting G K T f c ϖ a C n) (u : S.A.TermPiecePoint) (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (F : PairFrame N C.size) : Prop where
  gauge_eq : F.gauge = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ v k
  config_eq : F.pairConfig = S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated
    (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) (u.outerPieceArguments D s)) u.inner
  entry_eq : ∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = S.t.1.label.cutPairEntry (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.hG (S.t.1.label.chainCutoff (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2))
    (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) (u.outerPieceArguments D s)) u.inner
    (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) (u.outerPieceArguments D s))) μ x

/-- **The third field is defined with the frame `F` at all parameters of the pieces** (Core, `prop:parameter-field`, `lem:cut-source-size`), and the configuration of `F` has values in `G^c`. The data of the label do not depend on the parameters. -/
structure IsGoodFrame (S : OperationSetting G K T f c ϖ a C n) (u : S.A.TermPiecePoint) (D : S.t.1.label.ChainDomains) (F : PairFrame N C.size) : Prop where
  mem_complexified : ∀ μ x, F.config μ x ∈ G.complexified
  defined : ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
    (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F (Cubes.shrink 1 D.Y₂)
  small : ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
    (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F 16
      (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
      (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F.pairConfig)

/-- **The points of the chain over a family of pairs** (Core, `prop:membership-operation`): the pair with its first frame, the component fields of the argument, the inner configuration of the centre, the first frames of the links, and a second frame which describes the glued pair at all parameters. The frame is one with which the third field is defined, wherever there is one. -/
structure ArePoints (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom)
    (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) : Prop where
  pair_eq : ∀ z, (v z).F = S.firstFrame Yp (Pz z) (Fz z)
  fields_eq : ∀ z, (v z).f = fc
  inner_eq : ∀ z, (v z).inner = (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField).toConfig
  first_eq : ∀ z, ∀ D ∈ 𝒟, (v z).frame₃ D = (Λ D).F₃ z
  second : ∀ z, ∀ D ∈ 𝒟, ∀ s, S.IsSecondFrameAt (v z) D s (Λ D).m.v ((Λ D).secondGauge D z ((v z).outerPieceArguments D s)) ((v z).pieceFrames D s).second
  good : ∀ z, ∀ D ∈ 𝒟, ∀ s, (∃ F : PairFrame N C.size, S.IsSecondFrameAt (v z) D s (Λ D).m.v ((Λ D).secondGauge D z ((v z).outerPieceArguments D s)) F ∧ S.IsGoodFrame (v z) D F) → S.IsGoodFrame (v z) D ((v z).pieceFrames D s).second

/-- The arguments of the chain depend on the second frame and on the parameters `s₁` through the third field only. -/
private theorem outerPieceArguments_congr {u u' : S.A.TermPiecePoint} {D : S.t.1.label.ChainDomains} {s s' : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} (hF : u'.F = u.F) (hf : u'.f = u.f) (h₃ : u'.frame₃ D = u.frame₃ D)
    (hs₂ : (pieceParameters D s').s₂ = (pieceParameters D s).s₂) (hs₃ : (pieceParameters D s').s₃ = (pieceParameters D s).s₃) :
    ({ u'.outerPieceArguments D s' with form₁ := 0 } : S.t.1.label.ChainArguments N) = ({ u.outerPieceArguments D s with form₁ := 0 } : S.t.1.label.ChainArguments N) := by
  simp only [TermPiecePoint.outerPieceArguments, TermPiecePoint.pieceFrames, AreSmallOld.domainSecondField, AreSmallOld.domainFirstField, AreSmallOld.pairArguments, hF, hf, h₃, hs₂, hs₃]

/-- A frame of the glued pair at one point is one at every point with the same pair, fields, and first frame. -/
private theorem IsSecondFrameAt.congr {u u' : S.A.TermPiecePoint} {D : S.t.1.label.ChainDomains} {s s' : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} {v k k' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {F : PairFrame N C.size} (H : S.IsSecondFrameAt u D s v k F) (hf : u'.f = u.f) (hi : u'.inner = u.inner)
    (hA : ({ u'.outerPieceArguments D s' with form₁ := 0 } : S.t.1.label.ChainArguments N) = ({ u.outerPieceArguments D s with form₁ := 0 } : S.t.1.label.ChainArguments N)) (hk : k' = k) : S.IsSecondFrameAt u' D s' v k' F := by
  have hc : S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u'.f) (u'.outerPieceArguments D s') =
      S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) (u.outerPieceArguments D s) := by
    rw [hf]
    exact (congrArg (fun A : S.t.1.label.ChainArguments N ↦ S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) A) hA :)
  refine ⟨?_, ?_, fun μ x ↦ ?_⟩
  · rw [hk]
    exact H.gauge_eq
  · rw [hc, hi]
    exact H.config_eq
  · rw [hc, hi]
    exact H.entry_eq μ x

/-- The third field does not read the second frame of the point. -/
private theorem IsGoodFrame.congr {u u' : S.A.TermPiecePoint} {D : S.t.1.label.ChainDomains} {F : PairFrame N C.size} (H : S.IsGoodFrame u D F) (hf : u'.f = u.f)
    (hA : ∀ s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ, ({ u'.outerPieceArguments D s with form₁ := 0 } : S.t.1.label.ChainArguments N) = ({ u.outerPieceArguments D s with form₁ := 0 } : S.t.1.label.ChainArguments N)) : S.IsGoodFrame u' D F := by
  refine ⟨H.mem_complexified, H.defined, fun s hs ↦ ?_⟩
  have hV : (S.A.centre.chainOf S.ξ.treated u'.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u'.outerPieceArguments D s) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) =
      (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) := by
    rw [hf]
    exact (congrArg (fun A : S.t.1.label.ChainArguments N ↦ (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated A ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (hA s) :)
  rw [hV]
  exact H.small s hs

/-- **The points over a family of pairs exist** for any links: the configuration of the second link does not read the second frame, which can therefore be chosen after it. -/
theorem exists_arePoints (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom)
    (Λ : S.t.1.label.ChainDomains → S.StageLinks) : ∃ v : ℂ → S.A.TermPiecePoint, S.ArePoints 𝒟 Yp fc Pz Fz Λ v := by
  classical
  -- the points with an arbitrary second frame
  obtain ⟨w, hw⟩ : ∃ w : ℂ → S.A.TermPiecePoint, w = fun z ↦ ⟨S.firstFrame Yp (Pz z) (Fz z), fc, (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField).toConfig, fun D ↦ (Λ D).F₃ z, fun _ _ _ ↦ S.firstFrame Yp (Pz z) (Fz z)⟩ := ⟨_, rfl⟩
  have hex (z : ℂ) (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : ∃ F : PairFrame N C.size, S.IsSecondFrameAt (w z) D s (Λ D).m.v ((Λ D).secondGauge D z ((w z).outerPieceArguments D s)) F ∧
      ((∃ F' : PairFrame N C.size, S.IsSecondFrameAt (w z) D s (Λ D).m.v ((Λ D).secondGauge D z ((w z).outerPieceArguments D s)) F' ∧ S.IsGoodFrame (w z) D F') → S.IsGoodFrame (w z) D F) := by
    by_cases h : ∃ F' : PairFrame N C.size, S.IsSecondFrameAt (w z) D s (Λ D).m.v ((Λ D).secondGauge D z ((w z).outerPieceArguments D s)) F' ∧ S.IsGoodFrame (w z) D F'
    · obtain ⟨F', h₁, h₂⟩ := h
      exact ⟨F', h₁, fun _ ↦ h₂⟩
    · obtain ⟨k, hk⟩ : ∃ k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, k = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (Λ D).m.v ((Λ D).secondGauge D z ((w z).outerPieceArguments D s)) := ⟨_, rfl⟩
      obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Config N C.size, c₂ = S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (w z).f) ((w z).outerPieceArguments D s) := ⟨_, rfl⟩
      obtain ⟨J, hJ⟩ : ∃ J : Form1 N C.size, J = S.t.1.label.cutPairEntry (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.hG (S.t.1.label.chainCutoff (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) c₂ (w z).inner (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₂) := ⟨_, rfl⟩
      refine ⟨PairFrame.ofEntry (C.spacing 0 : ℂ) ((S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated c₂ (w z).inner).gauge k⁻¹) k J ⟨0, 0, 0⟩, ⟨hk, ?_, fun μ x ↦ ?_⟩, fun h' ↦ absurd h' h⟩
      · rw [← hc₂, PairFrame.pairConfig_ofEntry]
        funext μ x
        simp only [Config.gauge, Pi.inv_apply, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      · rw [← hc₂, ← hJ]
        exact PairFrame.pairEntry_ofEntry (C.spacing 0 : ℂ) ((S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated c₂ (w z).inner).gauge k⁻¹) k J ⟨0, 0, 0⟩ μ x
  choose Φ hΦ hΦ' using hex
  obtain ⟨v, hv⟩ : ∃ v : ℂ → S.A.TermPiecePoint, v = fun z ↦ { w z with frame₂ := fun D s₂ s₃ ↦ Φ z D ![0, s₂, s₃] } := ⟨_, rfl⟩
  have hF (z : ℂ) : (v z).F = (w z).F := by rw [hv]
  have hf (z : ℂ) : (v z).f = (w z).f := by rw [hv]
  have hi (z : ℂ) : (v z).inner = (w z).inner := by rw [hv]
  have h₃ (z : ℂ) (D : S.t.1.label.ChainDomains) : (v z).frame₃ D = (w z).frame₃ D := by rw [hv]
  have hs₂ (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : (pieceParameters D ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃]).s₂ = (pieceParameters D s).s₂ :=
    Finset.piecewise_idem_left (shrink 1 D.Y₃) (s 1) 0 0
  have hs₃ (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : (pieceParameters D ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃]).s₃ = (pieceParameters D s).s₃ :=
    Finset.piecewise_idem_left (shrink 1 D.Y) (s 2) 0 0
  have hsec (z : ℂ) (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : ((v z).pieceFrames D s).second = Φ z D ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃] := by rw [hv]; rfl
  have hA (z : ℂ) (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : ({ (v z).outerPieceArguments D s with form₁ := 0 } : S.t.1.label.ChainArguments N) = ({ (w z).outerPieceArguments D ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃] with form₁ := 0 } : S.t.1.label.ChainArguments N) :=
    outerPieceArguments_congr (u := w z) (u' := v z) (D := D) (s := ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃]) (s' := s) (hF z) (hf z) (h₃ z D) (hs₂ D s).symm (hs₃ D s).symm
  have hA' (z : ℂ) (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : ({ (v z).outerPieceArguments D s with form₁ := 0 } : S.t.1.label.ChainArguments N) = ({ (w z).outerPieceArguments D s with form₁ := 0 } : S.t.1.label.ChainArguments N) :=
    outerPieceArguments_congr (u := w z) (u' := v z) (D := D) (s := s) (s' := s) (hF z) (hf z) (h₃ z D) rfl rfl
  have hk (z : ℂ) (D : S.t.1.label.ChainDomains) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : (Λ D).secondGauge D z ((v z).outerPieceArguments D s) = (Λ D).secondGauge D z ((w z).outerPieceArguments D ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃]) :=
    (congrArg (fun A : S.t.1.label.ChainArguments N ↦ (Λ D).secondGauge D z A) (hA z D s) :)
  refine ⟨v, fun z ↦ by rw [hF, hw], fun z ↦ by rw [hf, hw], fun z ↦ by rw [hi, hw], fun z D _ ↦ by rw [h₃, hw], fun z D _ s ↦ ?_, fun z D _ s h ↦ ?_⟩
  · rw [hsec]
    exact (hΦ z D ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃]).congr (hf z) (hi z) (hA z D s) (hk z D s)
  · obtain ⟨F, h₁, h₂⟩ := h
    rw [hsec]
    exact (hΦ' z D ![0, (pieceParameters D s).s₂, (pieceParameters D s).s₃] ⟨F, h₁.congr (hf z).symm (hi z).symm (hA z D s).symm (hk z D s).symm, h₂.congr (hf z).symm fun s' ↦ (hA' z D s').symm⟩).congr (hf z) (hA' z D)

end OperationSetting

end CoreLean.WilsonLoop
